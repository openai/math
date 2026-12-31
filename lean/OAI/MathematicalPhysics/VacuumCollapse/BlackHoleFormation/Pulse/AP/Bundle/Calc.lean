module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Exterior calculus for 1-forms

Small API for `extD`; in particular `extD_pull`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : E}

@[simp] lemma cc_apply (A : E →L[ℝ] ℂ) (d : E) : cc A d = conj (A d) := rfl

lemma extD_congr {A B : E → E →L[ℝ] F} (h : A =ᶠ[𝓝 p] B) :
    extD A p = extD B p := by
  funext d e
  unfold extD
  rw [h.fderiv_eq]

lemma extD_const (a : E →L[ℝ] F) (p d e : E) : extD (fun _ => a) p d e = 0 := by
  simp [extD]

lemma extD_add {A B : E → E →L[ℝ] F}
    (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) (d e : E) :
    extD (fun q => A q + B q) p d e = extD A p d e + extD B p d e := by
  unfold extD
  rw [fderiv_fun_add ha hb]
  simp only [add_apply]
  abel

lemma extD_sub {A B : E → E →L[ℝ] F}
    (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) (d e : E) :
    extD (fun q => A q - B q) p d e = extD A p d e - extD B p d e := by
  unfold extD
  rw [fderiv_fun_sub ha hb]
  simp only [sub_apply]
  abel

lemma extD_smul {a : E → ℂ} {B : E → E →L[ℝ] ℂ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ B p) (d e : E) :
    extD (fun q => a q • B q) p d e =
      ww (fderiv ℝ a p) (B p) d e + a p * extD B p d e := by
  unfold extD ww
  rw [fderiv_fun_smul ha hb]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

lemma extD_comp {L : E → F →L[ℝ] G} {A : E → E →L[ℝ] F}
    (hl : DifferentiableAt ℝ L p) (ha : DifferentiableAt ℝ A p) (d e : E) :
    extD (fun q => (L q).comp (A q)) p d e =
      fderiv ℝ L p d (A p e) - fderiv ℝ L p e (A p d) + L p (extD A p d e) := by
  unfold extD
  rw [fderiv_clm_comp hl ha, map_sub]
  change L p (fderiv ℝ A p d e) + fderiv ℝ L p d (A p e) -
    (L p (fderiv ℝ A p e d) + fderiv ℝ L p e (A p d)) = _
  abel

lemma extD_post (L : F →L[ℝ] G) {A : E → E →L[ℝ] F}
    (ha : DifferentiableAt ℝ A p) (d e : E) :
    extD (fun q => L.comp (A q)) p d e = L (extD A p d e) := by
  rw [extD_comp (L := fun _ => L) (differentiableAt_const _) ha]
  simp

lemma extD_cc {A : E → E →L[ℝ] ℂ}
    (ha : DifferentiableAt ℝ A p) (d e : E) :
    extD (fun q => cc (A q)) p d e = conj (extD A p d e) :=
  extD_post Complex.conjCLE.toContinuousLinearMap ha d e

lemma extD_fderiv {f : E → F} (hf : ContDiffAt ℝ 2 f p) (d e : E) :
    extD (fderiv ℝ f) p d e = 0 :=
  sub_eq_zero.mpr (hf.isSymmSndFDerivAt (by simp) d e)

lemma extD_pull {f : E → F} {A : F → F →L[ℝ] G}
    (hf : ContDiffAt ℝ 2 f p) (ha : DifferentiableAt ℝ A (f p)) (d e : E) :
    extD (pull f A) p d e =
      extD A (f p) (fderiv ℝ f p d) (fderiv ℝ f p e) := by
  have h := hf.differentiableAt (by decide)
  refine (extD_comp (ha.comp p h)
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)) d e).trans ?_
  rw [extD_fderiv hf, map_zero, add_zero, fderiv_comp p ha h]
  rfl

lemma diff_cc {A : E → F →L[ℝ] ℂ} (ha : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (fun q => cc (A q)) p :=
  (differentiableAt_const Complex.conjCLE.toContinuousLinearMap).clm_comp ha

lemma contDiffAt_cc {n : ℕ∞ω} {A : E → F →L[ℝ] ℂ} (ha : ContDiffAt ℝ n A p) :
    ContDiffAt ℝ n (fun q => cc (A q)) p :=
  contDiffAt_const.clm_comp ha

lemma diff_pull {f : E → F} {A : F → F →L[ℝ] G}
    (hf : ContDiffAt ℝ 2 f p) (ha : DifferentiableAt ℝ A (f p)) :
    DifferentiableAt ℝ (pull f A) p :=
  (ha.comp p (hf.differentiableAt (by decide))).clm_comp
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))

lemma contDiffAt_pull {n : ℕ∞ω} {f : E → F} {A : F → F →L[ℝ] G}
    (hf : ContDiffAt ℝ (n + 1) f p) (ha : ContDiffAt ℝ n A (f p)) :
    ContDiffAt ℝ n (pull f A) p :=
  (ha.comp p (hf.of_le le_self_add)).clm_comp (hf.fderiv_right le_rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
