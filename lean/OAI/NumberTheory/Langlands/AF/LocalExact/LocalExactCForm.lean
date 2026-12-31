module

public import OAI.NumberTheory.Langlands.CForm.CIntegral
public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactForm

/-! # Length preserving local passage on completed forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF.LocalExact

open Geometry.Langlands
open scoped Ac
open Finish EBT CForm

universe u

variable [GenericSeed.{u}]
variable {C D : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {F : AF C D} (h : F.LocalExact) (k : F.Scales 1)
variable {A B : FB C}

variable {P Q : FG C}

def cform : CForm P → CForm (h.fg k P) := Finish.map (h.form k)

@[simp] theorem cform_mk (L : LForm P) :
    h.cform k (Finish.mk L) = Finish.mk (h.form k L) :=
  map_mk (h.form_isometry k).uniformContinuous _

@[fun_prop] theorem cform_continuous : Continuous (h.cform k (P := P)) :=
  continuous_map _

variable (x x' : CForm P) (y : CForm Q)

theorem cform_egap :
    egap (h.cform k x) (h.cform k x') = egap x x' := by
  refine ind₂ x x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_egap]

theorem cform_sup :
    h.cform k (x ⊔ x') = (h.cform k x) ⊔ (h.cform k x') := by
  refine ind₂ x x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_sup]

theorem cform_inf :
    h.cform k (x ⊓ x') = (h.cform k x) ⊓ (h.cform k x') := by
  refine ind₂ x x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_inf]

theorem cform_shift (t : ℝ) :
    h.cform k (eshift x t) = eshift (h.cform k x) t := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  simp [form_shift]

theorem cform_sum :
    reframe ((h.fg k).bipIso P Q) (h.cform k (sum x y)) = sum (h.cform k x) (h.cform k y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_sum]

theorem cform_push (f : Mor P Q) :
    h.cform k (push f x y) = push ((h.fg k).map f) (h.cform k x) (h.cform k y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_push]

theorem cform_pull (f : Mor P Q) :
    h.cform k (pull f x y) = pull ((h.fg k).map f) (h.cform k x) (h.cform k y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp [form_pull]

theorem cform_restrict {i : Mor P Q} (hi : i.Monic) :
    h.cform k (restrict hi y) = restrict ((h.fg_exact k).map_monic hi) (h.cform k y) := by
  refine ind y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  simp [form_restrict]

theorem cform_project {p : Mor P Q} (hp : p.Epic) :
    h.cform k (project hp x) = project ((h.fg_exact k).map_epic hp) (h.cform k x) := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  simp [form_project]

theorem cform_reframe (e : IsoA P Q) :
    h.cform k (reframe e x) = reframe ((h.fg k).iso e) (h.cform k x) := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  simp [form_reframe]

theorem cform_violation (f : Mor P Q) :
    violation ((h.fg k).map f) (h.cform k x) (h.cform k y) = violation f x y := by
  rw [violation, ← cform_push,cform_egap,violation]

theorem cform_integral (f : Mor P Q) :
    Integral (h.cform k x) (h.cform k y) ((h.fg k).map f) ↔ Integral x y f := by
  rw [Integral,cform_violation,Integral]

theorem cform_le : h.cform k x ≤ h.cform k x' ↔ x ≤ x' := by
  rw [← egap_zero,cform_egap,egap_zero]

theorem cform_isometry : Isometry (h.cform k (P := P)) := by
  intro x x'
  simp [edist_eq,cform_egap]

theorem cform_cost : cost (h.cform k x) (h.cform k x') = cost x x' := by
  simp [cost, ← cform_shift,cform_egap]

theorem cform_action : action (h.cform k x) (h.cform k x') = action x x' := by
  simp [action,cform_cost]

theorem cform_same : Same (h.cform k x) (h.cform k x') ↔ Same x x' := by
  simp only [← action_finite,cform_action]

section

variable {L : LForm P}

def cell (u : L.Cell) : (h.form k L).Cell :=
  ⟨h.cform k u.val,by rw [← cform_mk,cform_same]; exact u.same⟩

variable (u u' : L.Cell)

theorem cell_embed (a : L.Chart A) (T : BL A) :
    h.cell k (a.embed T) = (h.chart k a).embed (h.bl T) :=
  Cell.ext ((h.cform_mk k _).trans (congrArg Finish.mk (h.form_put k a T)))

theorem cell_isometry : Isometry (h.cell k (L := L)) := by
  refine Isometry.of_dist_eq fun u u' ↦ ?_
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _),
    ← Cell.action_val, ← Cell.action_val]
  exact h.cform_action k u.val u'.val

theorem cell_zero : h.cell k (L := L) 0 = 0 := Cell.ext (h.cform_mk k L)

theorem cell_gap : gap (h.cell k u) (h.cell k u') = gap u u' := by
  rw [Cell.gap_eq,Cell.gap_eq]
  exact congrArg _ (h.cform_egap k _ _)

theorem cell_shift (t : ℝ) :
    h.cell k (shift u t) = shift (h.cell k u) t :=
  Cell.ext (h.cform_shift k u.val t)

theorem cell_sup : h.cell k (u ⊔ u') = h.cell k u ⊔ h.cell k u' :=
  Cell.ext (h.cform_sup k u.val u'.val)

theorem cell_inf : h.cell k (u ⊓ u') = h.cell k u ⊓ h.cell k u' :=
  Cell.ext (h.cform_inf k u.val u'.val)

theorem cell_le : h.cell k u ≤ h.cell k u' ↔ u ≤ u' :=
  h.cform_le k u.val u'.val

end
end OAI.NumberTheory.Langlands.AF.LocalExact
