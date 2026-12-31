module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Residual

/-! # Covariance under real scalings -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace Stretch

variable (a b c : ℝ)

/-- Jacobian of affine scaling. -/
private def jac : Pt →L[ℝ] Pt :=
  fdCLM (fun p => ((a * p.v, b * p.w),p.u))
    (fun _ _ => Prod.ext (Prod.ext (mul_add ..) (mul_add ..)) rfl)
    (fun _ _ => Prod.ext (Prod.ext (mul_left_comm ..) (mul_left_comm ..)) rfl)

private def affine (p : Pt) : Pt := ((c + a * p.v, b * p.w),p.u)

private lemma deriv_affine (p : Pt) : HasFDerivAt (affine a b c) (jac a b) p := by
  rw [show affine a b c = (fun x => ((c,0),0) + jac a b x) from funext fun _ =>
    Prod.ext (Prod.ext rfl (zero_add _).symm) (zero_add _).symm]
  exact (jac a b).hasFDerivAt.const_add _

private lemma jac_v : jac a b dv = a • dv :=
  Prod.ext (Prod.ext rfl (show b * 0 = a * 0 by rw [mul_zero, mul_zero]))
    (smul_zero _).symm

private lemma jac_w : jac a b dw = b • dw :=
  Prod.ext (Prod.ext (show a * 0 = b * 0 by rw [mul_zero, mul_zero]) rfl)
    (smul_zero _).symm

private lemma jac_sky (u : Q) : jac a b (0,u) = (0,u) :=
  Prod.ext (Prod.ext (mul_zero _) (mul_zero _)) rfl

variable {p : Pt} {f : Pt → ℂ}

private lemma D_affine (e h : ℝ) (hf : DifferentiableAt ℝ f (affine a b c p)) (i) :
    D (h*e) (f ∘ affine a b c) p i =
      (quad a h h b i : ℂ) * D e f (affine a b c p) i := by
  unfold D
  simp only [(hf.hasFDerivAt.comp p (deriv_affine a b c p)).fderiv,
    ContinuousLinearMap.comp_apply, jac_v, jac_w, jac_sky, map_smul,
    Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  fin_cases i <;> rfl

public lemma D_time (r v₀ e : ℝ) (hf : DifferentiableAt ℝ f (time r v₀ p)) (i) :
    D (r*e) (f ∘ time r v₀) p i =
      (r : ℂ) ^ wt i * D e f (time r v₀ p) i := by
  have T : time r v₀ = affine (r^2) 1 v₀ := funext fun _ =>
    Prod.ext (Prod.ext rfl (one_mul _).symm) rfl
  rw [T] at hf
  rw [T, D_affine _ _ _ _ _ hf]
  congr 1
  fin_cases i <;> simp [wt]

public lemma D_zoom (r e : ℝ) (hf : DifferentiableAt ℝ f (p.zoom r)) (i) :
    D e (f ∘ Pt.zoom r) p i =
      (r : ℂ) ^ Zoom.wt i * D e f (p.zoom r) i := by
  have T : Pt.zoom r = affine r r⁻¹ 0 := funext fun _ =>
    Prod.ext (Prod.ext (zero_add _).symm rfl) rfl
  rw [T] at hf
  have h := D_affine r r⁻¹ 0 e 1 hf i
  rw [one_mul] at h
  rw [T, h]
  congr 1
  fin_cases i <;> simp [Zoom.wt]

end Stretch

/-! ## Equations -/

@[expose] public section

open Stretch (time)
open Filter

variable {r v₀ e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}

def Grade.stretchChange (e : ℝ) (hs : DifferentiableAt ℝ s (time r v₀ p))
    (hl : DifferentiableAt ℝ l (time r v₀ p)) :
    (Grade.stretch r).Change e (r*e) l (fun q => l (time r v₀ q))
      s (fun q => (s (time r v₀ q)).stretch r) (time r v₀ p) p where
  T := time r v₀
  S := State.stretch r
  center := rfl
  depth := .same ..
  scale := by
    change (Grade.stretch r).W 2 _ _
    refine ⟨?_, fun _ h => by omega⟩
    rw [Complex.ofReal_mul, mul_pow, mul_div_assoc, zpow_ofNat]
    rfl
  rel := Grade.stretch_rel r
  pull f hf i := by
    rw [Grade.stretch_idx]
    exact ⟨by rw [zpow_natCast]; exact Stretch.D_time r v₀ e hf i, fun _ h => by omega⟩
  ds := hs
  dl := hl
  state := EventuallyEq.refl _ _
  lapse := EventuallyEq.refl _ _

lemma FullAt.stretch (hf : FullAt e l s (time r v₀ p))
    (hs : DifferentiableAt ℝ s (time r v₀ p)) (hl : DifferentiableAt ℝ l (time r v₀ p)) :
    FullAt (r*e) (fun q => l (time r v₀ q)) (fun q => (s (time r v₀ q)).stretch r) p :=
  (Grade.stretchChange e hs hl).full hf

def Grade.zoomChange (e : ℝ) (hr : r ≠ 0)
    (hs : DifferentiableAt ℝ s (p.zoom r)) (hl : DifferentiableAt ℝ l (p.zoom r)) :
    (Grade.zoom r).Change e e l (fun q => l (q.zoom r))
      s (fun q => (s (q.zoom r)).zoom r) (p.zoom r) p where
  T := Pt.zoom r
  S := State.zoom r
  center := rfl
  depth := Grade.zoom_w hr p.w
  scale := .same ..
  rel := Grade.zoom_rel hr
  pull _ hf i := .of_eq (Complex.ofReal_ne_zero.mpr hr) (Stretch.D_zoom r e hf i)
  ds := hs
  dl := hl
  state := EventuallyEq.refl _ _
  lapse := EventuallyEq.refl _ _

lemma FullAt.zoom (hf : FullAt e l s (p.zoom r)) (hr : r ≠ 0)
    (hs : DifferentiableAt ℝ s (p.zoom r)) (hl : DifferentiableAt ℝ l (p.zoom r)) :
    FullAt e (fun q => l (q.zoom r)) (fun q => (s (q.zoom r)).zoom r) p :=
  (Grade.zoomChange e hr hs hl).full hf

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
