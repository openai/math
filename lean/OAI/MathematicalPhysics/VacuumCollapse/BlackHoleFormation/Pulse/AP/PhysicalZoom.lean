module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAlgebra

/-!
# Metric transformation under zoom and time translation

`Pt.zoom` changes the physical length unit. The conformal metric
just pulls back (`pullback_cg_zoom`); we use the AP scaling weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Kerr (polar x ang)
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {c : ℝ} {z : V 4}

lemma liftPt_zoom (hz : x z < 2) (hz' : c⁻¹ * x z < 2) :
    liftPt (Kerr.zoom c z) = (liftPt z).zoom c := by
  rw [liftPt, Kerr.zoom_time, Kerr.x_zoom hz hz', Kerr.ang_zoom hz hz']
  rfl

lemma liftPt_add_time (z : V 4) (t : ℝ) :
    liftPt (z + tx t 0) = (((liftPt z).v + t, (liftPt z).w), (liftPt z).u) := by
  rw [liftPt, x, ang, sp_add, sp_tx, add_zero]
  rfl

lemma cg_add_time (l : Pt → ℝ) (s : Pt → State) (z : V 4) (t : ℝ) :
    let shift (p : Pt) : Pt := ((p.v + t, p.w), p.u)
    cg l s (z + tx t 0) = cg (l ∘ shift) (s ∘ shift) z := by
  rw [cg, liftPt_add_time]
  rfl

variable [PhysicalAPI] {p : Pt}

lemma zoom_event (hu : p.u ≠ 0) (hw : p.w < 2) (c : ℝ) :
    Kerr.zoom c (event p) = event (p.zoom c) := by
  rw [Kerr.zoom, x_event hu hw, ang_event hu hw]
  rfl

lemma vrow_fderiv_zoom (hu : p.u ≠ 0) (hw : p.w < 2)
    (hw' : c⁻¹ * p.w < 2) (ξ : V 4) (i : Fin 4) :
    vrow (p.zoom c) (fderiv ℝ (Kerr.zoom c) (event p) ξ) i =
      (c : ℂ) ^ Zoom.wt i * vrow p ξ i := by
  have hz : x (event p) < 2 := by rwa [x_event hu hw]
  have hz' : c⁻¹ * x (event p) < 2 := by rwa [x_event hu hw]
  have hk : x (Kerr.zoom c (event p)) < 2 := by rwa [Kerr.x_zoom hz hz']
  have ho : ang (Kerr.zoom c (event p)) ⬝ᵥ fderiv ℝ ang (event p) ξ = 0 := by
    rw [Kerr.ang_zoom hz hz', Kerr.ang_dot_fderiv hz]
  rw [vrow_polar (p := p.zoom c) hu hw', vrow_polar hu hw]
  rw [← zoom_event hu hw, Kerr.fderiv_zoom hz hz', Kerr.fderiv_x_dpolar hk ho,
    Kerr.fderiv_ang_dpolar hk ho, Kerr.dpolar_time, show (p.zoom c).u = p.u from rfl]
  fin_cases i <;> simp [Zoom.wt]

lemma gval_fderiv_zoom (hc : c ≠ 0) (hu : p.u ≠ 0) (hw : p.w < 2)
    (hw' : c⁻¹ * p.w < 2) (l : ℝ) (s : State) (ξ η : V 4) :
    let df := fderiv ℝ (Kerr.zoom c) (event p)
    gval l s (p.zoom c) (df ξ) (df η) = gval l (s.zoom c) p ξ η := by
  intro df
  have hV (ξ) : (Grade.zoom c).Upper 0 (vrow (p.zoom c) (df ξ)) (vrow p ξ) := by
    have hn := Complex.ofReal_ne_zero.mpr hc
    intro i
    apply Grade.W.of_eq hn
    change _ = (c : ℂ) ^ (0 - Zoom.wt i) * _
    rw [vrow_fderiv_zoom hu hw hw', zero_sub, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hn)]
  have h := Grade.zoom_rel hc s
  have hw0 := Grade.zoom_w hc p.w
  have hz (ξ) : zval (s.zoom c) p ξ = zval s (p.zoom c) (df ξ) :=
    (Grade.weigh_pair (h.z hw0) (hV ξ)).eq_of_zero
  have hx (ξ) : xval (s.zoom c) p ξ = c * xval s (p.zoom c) (df ξ) := by
    have e : _ = (c : ℂ) ^ (1 : ℤ) * _ := (Grade.weigh_pair (h.x hw0) (hV ξ)).eq
    rw [xval, e, zpow_one, Complex.re_ofReal_mul]; rfl
  have hy (ξ) : yval l (df ξ) = c * yval l ξ := by
    have hwz : x (event p) < 2 := by rwa [x_event hu hw]
    have hwz' : c⁻¹ * x (event p) < 2 := by rwa [x_event hu hw]
    rw [yval, Kerr.fderiv_zoom hwz hwz', Kerr.dpolar_time, mul_left_comm]; rfl
  simp only [gval, hy, hx, hz]
  rw [mul_assoc, mul_left_comm c, mul_left_comm _ c (yval l η), mul_assoc]

lemma pull_gmat_zoom (hc : c ≠ 0) (hu : p.u ≠ 0) (hw : p.w < 2)
    (hw' : c⁻¹ * p.w < 2) (l : ℝ) (s : State) :
    pull (gmat l s (p.zoom c)) (jacmat (Kerr.zoom c) (event p)) =
      gmat l (s.zoom c) p := by
  apply bil_ext
  intro ξ η
  rw [bil_pull, jacmat_mulVec, jacmat_mulVec, bil_gmat, bil_gmat]
  exact gval_fderiv_zoom hc hu hw hw' ..

lemma pullback_cg_zoom (hc : c ≠ 0) (hz : x z < 2) (hz' : c⁻¹ * x z < 2)
    (l : Pt → ℝ) (s : Pt → State) :
    Coord.pullback (Kerr.zoom c) (cg l s) z =
      cg (l ∘ Pt.zoom c) (fun p => (s (p.zoom c)).zoom c) z := by
  rw [Coord.pullback, cg, liftPt_zoom hz hz']
  have h := pull_gmat_zoom hc (liftPt_ne hz) hz hz' (l ((liftPt z).zoom c)) (s ((liftPt z).zoom c))
  rw [event_liftPt hz] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
