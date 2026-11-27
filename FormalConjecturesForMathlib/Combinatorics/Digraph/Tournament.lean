/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
Note that `f` is a general mapping and is not required to be injective.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/--
The number of homomorphisms from a digraph `D` to a digraph `D'`.
-/
noncomputable def homCount (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/--
The **homomorphism density** $t_D(D')$ of a digraph $D$ in a digraph $D'$.
It is defined as `#Hom(D, D') / |W|^{|V|}`.
-/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

/--
In a tournament on a nonempty finite vertex type, some vertex is beaten by at most half of the
other vertices: twice its in-degree plus one is at most the number of vertices.

Indeed the in-degree and the out-degree of a vertex add up to the number of other vertices, and
the in-degrees and the out-degrees have the same sum.
-/
theorem IsTournament.exists_two_mul_card_filter_adj_add_one_le [Nonempty V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) :
    ∃ v, 2 * (Finset.univ.filter (G.Adj · v)).card + 1 ≤ Fintype.card V := by
  classical
  by_contra hcon
  have hbig : ∀ v : V, Fintype.card V ≤ 2 * ∑ x : V, if G.Adj x v then 1 else 0 := by
    intro v
    by_contra h
    exact hcon ⟨v, by rw [Finset.card_filter]; omega⟩
  have hsum : ∀ v : V, (∑ x : V, if G.Adj x v then 1 else 0) +
      (∑ x : V, if G.Adj v x then 1 else 0) + 1 ≤ Fintype.card V := by
    intro v
    have h1 : (∑ x : V, if x = v then 1 else 0) = 1 := by simp
    calc _ = ∑ x : V, ((if G.Adj x v then 1 else 0) + (if G.Adj v x then 1 else 0) +
            (if x = v then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1]
      _ ≤ ∑ _x : V, 1 := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : x = v
          · simp [hx, hG.1 v]
          · have hiff := hG.2 x v hx
            by_cases hxv : G.Adj x v
            · simp [hxv, hiff.1 hxv, hx]
            · have hvx : G.Adj v x := by
                by_contra h
                exact hxv (hiff.2 h)
              simp [hxv, hvx, hx]
      _ = Fintype.card V := by simp
  have hswap : (∑ v : V, ∑ x : V, if G.Adj x v then 1 else 0) =
      ∑ v : V, ∑ x : V, if G.Adj v x then 1 else 0 := Finset.sum_comm
  have hlow := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hbig v)
  have hup := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hsum v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hlow hup
  rw [← hswap] at hup
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end Digraph
