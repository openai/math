module

public import OAI.LieTheory.Langlands.SubTor.Torus
public import OAI.LinearAlgebra.Langlands.Complexif.Lie

/-!
# Roots — definitions

For theory see `RootAPI`. Main case: compact connected Lie group with maximal torus.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Complex (I)
open Classical

namespace OAI.LieTheory.Langlands.SubTor

open LinearAlgebra.Langlands NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

/-- Root space in the complexified Lie algebra. Index a real linear form
via the inner product; eigenvalues have a factor of `I`. -/
def rootSpace (a : T.h) : Submodule ℂ (Complexif (LieAlg G)) where
  carrier := {v | ∀ x : T.h,
    ⁅Complexif.incl x.val, v⁆ = (⟪a, x⟫ * I : ℂ) • v}
  zero_mem' _ := by simp
  add_mem' hv hw x := by rw [lie_add, hv x, hw x, smul_add]
  smul_mem' c _ hv x := by rw [lie_smul, hv x, smul_comm]

lemma mem_rootSpace {a : T.h} {v : Complexif (LieAlg G)} :
    v ∈ T.rootSpace a ↔
      ∀ x : T.h, ⁅Complexif.incl x.val, v⁆ = (⟪a, x⟫ * I : ℂ) • v :=
  Iff.rfl

/-- Roots. -/
def roots : Finset T.h :=
  Classical.epsilon fun s ↦ ∀ a, a ∈ s ↔ a ≠ 0 ∧ T.rootSpace a ≠ ⊥

/-- Lie algebra regular vector in `T.h`. -/
def Regular (v : T.h) : Prop :=
  ∀ a ∈ T.roots, ⟪a, v⟫ ≠ 0

/-- Coroot vector. -/
def coroot (a : T.h) : T.h := (2 / ⟪a, a⟫) • a

/-- Orthogonal reflection fixing the orthocomplement. -/
def refl (a : T.h) : T.h ≃ₗᵢ[ℝ] T.h :=
  (ℝ ∙ a)ᗮ.reflection

/-- A choice of positive chamber. -/
@[ext]
structure Chamber where
  pos : Finset T.h
  chamber : ∃ v, T.Regular v ∧ ∀ a, a ∈ pos ↔ a ∈ T.roots ∧ 0 < ⟪a, v⟫

namespace Chamber

variable {T} (C : T.Chamber)

/-- Closed dominant. -/
def Dominant (x : T.h) : Prop :=
  ∀ a ∈ C.pos, 0 ≤ ⟪a, x⟫

/-- Strictly dominant. -/
def Strict (x : T.h) : Prop :=
  ∀ a ∈ C.pos, 0 < ⟪a, x⟫

/-- Simple roots: indecomposable positive roots. -/
def simple : Finset T.h :=
  C.pos.filter fun a ↦ ¬∃ b ∈ C.pos, ∃ c ∈ C.pos, a = b + c

/-- Half-sum of positive roots. -/
def rho : T.h :=
  (2⁻¹ : ℝ) • ∑ a ∈ C.pos, a

/-- Inversions for inverse: positive roots sent negative by `w⁻¹`. -/
def invs (w : T.W) : Finset T.h :=
  C.pos.filter fun a ↦ -w.val.symm a ∈ C.pos

/-- Dominance downset order (integer coefficients). -/
def RootLE (x y : T.h) : Prop :=
  y - x ∈ AddSubmonoid.closure (C.pos : Set T.h)

/-- Dominance cone order via dual cone. -/
def ConeLE (x y : T.h) : Prop :=
  ∀ v, C.Dominant v → ⟪x, v⟫ ≤ ⟪y, v⟫

lemma dominant_zero : C.Dominant 0 := fun _ _ ↦ by rw [inner_zero_right]

lemma Dominant.add {C : T.Chamber} {x y} (hx : C.Dominant x) (hy : C.Dominant y) :
    C.Dominant (x + y) := fun a ha ↦ by
  rw [inner_add_right]
  exact add_nonneg (hx a ha) (hy a ha)

/-- Monoid of dominant weights. -/
def Xplus : AddSubmonoid T.X where
  carrier := {x | C.Dominant x.val}
  zero_mem' := C.dominant_zero
  add_mem' := Dominant.add

lemma mem_Xplus {x : T.X} : x ∈ C.Xplus ↔ C.Dominant x.val := Iff.rfl

/-- Weyl integration density (without the factor `1/|W|`). -/
def jacobian (t : T.S) : ℝ :=
  ∏ a ∈ C.pos, ‖1 - T.char a t‖ ^ 2

lemma jacobian_nonneg (t : T.S) : 0 ≤ C.jacobian t :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

lemma exists_strict : ∃ v, C.Strict v := by
  obtain ⟨v, _, hv⟩ := C.chamber
  exact ⟨v, fun a ha ↦ ((hv a).mp ha).2⟩

lemma pos_subset : C.pos ⊆ T.roots := by
  obtain ⟨_, _, hv⟩ := C.chamber
  exact fun a ha ↦ ((hv a).mp ha).1

lemma simple_subset : C.simple ⊆ C.pos := Finset.filter_subset _ _

lemma RootLE.refl (x : T.h) : C.RootLE x x := by
  unfold RootLE
  rw [sub_self]
  exact zero_mem _

variable {C} {x y : T.h}

lemma Strict.dominant (hx : C.Strict x) : C.Dominant x :=
  fun a ha ↦ (hx a ha).le

lemma RootLE.trans {z} (h : C.RootLE x y) (k : C.RootLE y z) : C.RootLE x z := by
  unfold RootLE at *
  rw [← sub_add_sub_cancel z y x]
  exact add_mem k h

lemma RootLE.coneLE (h : C.RootLE x y) : C.ConeLE x y := by
  intro v hv
  rw [← sub_nonneg, ← inner_sub_left]
  unfold RootLE at h
  generalize y - x = z at *
  induction h using AddSubmonoid.closure_induction with
  | mem a ha => exact hv a ha
  | zero => rw [inner_zero_left]
  | add _ _ _ _ ha hb =>
    rw [inner_add_left]
    exact add_nonneg ha hb

lemma RootLE.inner_lt {v} (h : C.RootLE x y) (hne : x ≠ y) (hv : C.Strict v) :
    ⟪x, v⟫ < ⟪y, v⟫ := by
  rw [← sub_pos, ← inner_sub_left]
  suffices y - x = 0 ∨ 0 < ⟪y - x, v⟫ from
    this.resolve_left (sub_ne_zero.mpr hne.symm)
  unfold RootLE at h
  generalize y - x = z at *
  induction h using AddSubmonoid.closure_induction with
  | mem a ha => exact .inr (hv a ha)
  | zero => exact .inl rfl
  | add _ _ _ _ ha hb =>
    rcases ha with rfl | ha
    · rwa [zero_add]
    rcases hb with rfl | hb
    · exact .inr (by rwa [add_zero])
    right
    rw [inner_add_left]
    exact add_pos ha hb

lemma RootLE.antisymm (h : C.RootLE x y) (k : C.RootLE y x) : x = y := by
  obtain ⟨v, hv⟩ := C.exists_strict
  by_contra hn
  exact (h.inner_lt hn hv).not_ge (k.coneLE v hv.dominant)

end Chamber

lemma refl_apply (a x : T.h) :
    T.refl a x = x - ⟪T.coroot a, x⟫ • a := by
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, coroot, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [RCLike.ofReal_real_eq_id, id_eq, two_smul, ← add_smul]
  congr 2
  ring

end OAI.LieTheory.Langlands.SubTor
