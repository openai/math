module

public import OAI.NumberTheory.Langlands.LocalRealization
import OAI.NumberTheory.Langlands.CLaws
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Separation by shifts
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericSeed.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


theorem form_zero (L : LForm P) (M : LForm Q) (f : Mor P Q)
    (h : ∀ d : ℝ, 0 ≤ d → (L.shift d).Integral M f) :
    f = 0 := by
  have hf : L.Integral M f := by simpa using h 0 le_rfl
  let a := L.chart
  let b := M.chart
  suffices hf.lift a b = 0 by
    rw [hf.lift_eq] at this
    apply a.iso.hom_epic.cancel.mp
    rw [← this]; simp
  refine FB.ext fun d ↦ ?_
  let t := max d 0
  have ht : 0 ≤ t := le_max_right _ _
  have hi := (LForm.le_iff ..).mp (L.le_shift ht)
  have htau : tau t (win d L.model) = 0 := by
    unfold t
    rcases le_total d 0 with hd|hd
    · rw [max_eq_right hd, tau_nonpos le_rfl, ← tau_nonpos hd, tau_win]
    · rw [max_eq_left hd, tau_win]
  rw [hf.lift_congr a b (hi.seq (h t ht)) (by simp),
    hi.lift_seq a (a.shift t) b (h t ht), LForm.lift_le_shift a ht,
    AF.map_seq, FB.win_tau, htau, Mor.zero_seq, AF.map_zero]

variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]

theorem shrink_zero (x : CForm P) (y : CForm Q) (f : Mor P Q)
    (h : ∀ d : ℝ, 0 ≤ d → CForm.Integral (eshift x d) y f) :
    f = 0 := by
  let r := RealizationKit.get C
  obtain ⟨L,hL⟩ := r.realizes x
  obtain ⟨M,hM⟩ := r.realizes y
  apply (r.h.fg_scales r.k).faithful_one
  rw [AF.map_zero]
  refine form_zero L M _ fun d hd ↦ ?_
  change LForm.Integral (eshift L d) M _
  rw [← CForm.integral_mk, ← eshift_mk, hL, hM, ← AF.LocalExact.cform_shift,
    AF.LocalExact.cform_integral]
  exact h d hd

end OAI.Geometry.Langlands.Belt
