module

public import OAI.AlgebraicGeometry.Langlands.CFF.Cut
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Divisors in curve function fields -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (k F) in
abbrev Divisor := Place k F →₀ ℤ

/-- Degree (constant field algebraically closed). -/
def deg : Divisor k F →+ ℤ where
  toFun D := D.sum fun _ x ↦ x
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_zero' := by simp

@[simp] theorem deg_single (w : Place k F) (n : ℤ) : deg (Finsupp.single w n) = n :=
  Finsupp.sum_single_index (a := w) (b := n) (h := fun _ x ↦ x) rfl

theorem deg_nonneg {D : Divisor k F} (h : 0 ≤ D) : 0 ≤ deg D :=
  Finsupp.sum_nonneg (f := D) (h₁ := fun _ x ↦ x) (fun w _ ↦ h w)

theorem deg_mono : Monotone (deg (k := k) (F := F)) :=
  fun _ _ h ↦ sub_nonneg.mp (by rw [← map_sub]; exact deg_nonneg (sub_nonneg.mpr h))

theorem le_deg {D : Divisor k F} (h : 0 ≤ D) (w : Place k F) : D w ≤ deg D := by
  classical
  exact (deg_single w (D w)).symm.le.trans (deg_mono (fun v ↦ by
    obtain rfl | h' := eq_or_ne w v
    · simp
    · simpa [h'] using h v))

variable [Curve k F] [IsAlgClosed k]

omit [Curve k F] in
theorem const_of_regular {x : F} (h : ∀ w : Place k F, x ∈ w.ring) :
    ∃ a : k, algebraMap k F a = x := by
  by_contra! h'
  have ht := transcendental_of_not_const h'
  let R := (integralClosure k F).toSubring
  have hn : x ∉ R := fun hx ↦ ht ((show IsIntegral k x from hx).isAlgebraic)
  obtain ⟨V, hv, hx⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  let A : Subalgebra k F :=
    { V.toSubring with algebraMap_mem' := fun a ↦ hv ((integralClosure k F).algebraMap_mem a) }
  have ha : A ≠ ⊤ := by
    intro he
    exact hx (show x ∈ A by rw [he]; trivial)
  exact hx (h ⟨A, ha, V.mem_or_inv_mem'⟩)

variable (k) in
theorem finite_zeros (x : F) : {w : Place k F | 0 < w.ord x}.Finite := by
  by_cases h : ∃ a : k, algebraMap k F a = x
  · obtain ⟨_, rfl⟩ := h; simp
  push Not at h
  have ht := transcendental_of_not_const h
  let n := Module.finrank k⟮x⟯ F
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
  have hs' (w) (hw : w ∈ s) : 0 < w.ord x := hs hw
  have hle : s.card ≤ n := calc
    _ = ∑ _ ∈ s, 1 := by simp
    _ ≤ _ := le_trans (Finset.sum_le_sum fun w hw ↦ by have := hs' w hw; omega)
      (fiber_bound s ht hs')
  omega

variable (k) in
def principal (x : F) : Divisor k F :=
  Finsupp.ofSupportFinite (fun w ↦ w.ord x) (by
    refine ((finite_zeros k x).union (finite_zeros k x⁻¹)).subset ?_
    intro w (hw : w.ord x ≠ 0)
    simp; omega)

@[simp] theorem principal_apply (x : F) (w : Place k F) :
    principal k x w = w.ord x := rfl

@[simp] theorem principal_inv (x : F) : principal k x⁻¹ = -principal k x := by
  ext; simp

variable (k) in
/-- Effective pole divisor. -/
def poles (x : F) : Divisor k F := (-principal k x) ⊔ 0

@[simp] theorem poles_apply (x : F) (w : Place k F) :
    poles k x w = max (-w.ord x) 0 := rfl

theorem poles_nonneg (x : F) : 0 ≤ poles k x := le_sup_right

theorem principal_eq (x : F) :
    principal k x = poles k x⁻¹ - poles k x := by
  ext w; simp

theorem deg_poles_le {x : F} (hx : Transcendental k x) :
    deg (poles k x) ≤ Module.finrank k⟮x⟯ F := by
  have hi : Transcendental k x⁻¹ := by
    intro h; exact hx (by simpa using h.inv)
  have he : k⟮x⁻¹⟯ = k⟮x⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact inv_mem (mem_adjoin_simple_self k x)
    · simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self k x⁻¹)
  rw [← he]
  have hb := fiber_bound (poles k x).support hi (fun w hw ↦ by
    simp at hw ⊢; omega)
  convert (Int.ofNat_le.mpr hb) using 1
  change (poles k x).sum (fun _ x ↦ x) = _
  simp [Finsupp.sum]

end OAI.AlgebraicGeometry.Langlands.CFF
