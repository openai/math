module

public import OAI.LieTheory.Langlands.SubTor.RootDefs
public import OAI.NumberTheory.Langlands.CompactURep
public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Weights for finite-dimensional representations of compact groups

Definitions only; for theory see `Weights` (torus weight spaces) and `API`
(highest weights).
-/

@[expose] public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

section Space

variable (X : FRep ℂ G)

/-- Weight space for a torus. Like `rootSpace`, we index weights in `T.h`.
Nonzero weight spaces have weights in `T.X`. -/
def weightSpace (m : T.h) : Submodule ℂ X where
  carrier := {v | ∀ x : T.h, X.ρ (T.exp x).val v = Complex.exp (⟪m, x⟫ * I) • v}
  zero_mem' _ := by simp
  add_mem' hv hw x := by rw [map_add, hv x, hw x, smul_add]
  smul_mem' c _ hv x := by rw [map_smul, hv x, smul_comm]

lemma mem_weightSpace {m : T.h} {v : X} :
    v ∈ T.weightSpace X m ↔
      ∀ x : T.h, X.ρ (T.exp x).val v = Complex.exp (⟪m, x⟫ * I) • v :=
  Iff.rfl

end Space

/-- Multiset of weights (with multiplicity `finrank` of weight space). -/
def weights (x : URep.Class G) : Multiset T.h :=
  Classical.epsilon fun s ↦ ∀ m, s.count m = finrank ℂ (T.weightSpace x.rep m)

open scoped AddMonoidAlgebra

/-- Formal character, a sum of monomials for the weights with multiplicities. -/
def formalChar (x : URep.Class G) : ℤ[T.h] :=
  ((T.weights x).map fun m ↦ AddMonoidAlgebra.single m 1).sum

namespace Chamber

variable {T} (C : T.Chamber)

/-- A leading weight. -/
def IsHighest (x : URep.Class G) (m : T.h) : Prop :=
  m ∈ T.weights x ∧ ∀ n ∈ T.weights x, C.RootLE n m

/-- A leading weight with multiplicity one. -/
def IsTopWeight (x : URep.Class G) (m : T.h) : Prop :=
  (T.weights x).count m = 1 ∧ ∀ n ∈ T.weights x, C.RootLE n m

lemma IsHighest.unique {C : T.Chamber} {x : URep.Class G} {m n : T.h} (hm : C.IsHighest x m)
    (hn : C.IsHighest x n) : m = n := (hn.2 m hm.1).antisymm (hm.2 n hn.1)

lemma IsTopWeight.isHighest {C : T.Chamber} {x : URep.Class G} {m : T.h}
    (hm : C.IsTopWeight x m) : C.IsHighest x m :=
  ⟨Multiset.count_pos.mp (by rw [hm.1]; decide), hm.2⟩

/-- Highest weight of an irreducible. Defined for a maximal torus of a compact connected
Lie group. Unique leading weight, and it occurs with multiplicity one. -/
def highest (σ : UDual G) : T.h :=
  Classical.epsilon (C.IsHighest σ.val)

/-- Sign of a Weyl element, via inversion set. -/
def sign (w : T.W) : ℤ := (-1) ^ (C.invs w).card

/-- The Weyl denominator, including the `rho` shift. -/
def denominator : ℤ[T.h] :=
  AddMonoidAlgebra.single C.rho 1 *
    ∏ a ∈ C.pos, (1 - AddMonoidAlgebra.single (-a) 1)

/-- Alternating Weyl orbit sum. -/
def alternant (m : T.h) : ℤ[T.h] :=
  ∑ᶠ w : T.W, AddMonoidAlgebra.single (w.val m) (C.sign w)

/-- Evaluation of alternant at a Lie algebra element. -/
def alt (m x : T.h) : ℂ :=
  ∑ᶠ w : T.W, C.sign w * Complex.exp (⟪w.val m, x⟫ * I)

end Chamber

end OAI.LieTheory.Langlands.SubTor
