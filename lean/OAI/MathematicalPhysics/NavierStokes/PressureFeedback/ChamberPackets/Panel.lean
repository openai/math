module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Propel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Zones

/-!
# Identities for the woven geometry

Compatibility of chart and flat matrices,
and time differentiation without an assumption of a
time derivative on the full extension space of flat matrices.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

open Function Filter Set
open scoped Topology ContDiff
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.Camera.ChartOk

variable {p : CostBounds} {c : Camera p} (h : c.ChartOk)
include h

theorem de_dh {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.e x * fderiv ℝ c.h (c.e x) = 1 := by
  have d := (fderiv_comp (c.e x) (h.e.differentiable (by simp) _) (h.h.differentiable (by simp) _))
  rw [h.left hx] at d
  exact d.symm.trans ((h.right_near hx).fderiv_eq.trans (fderiv_id ..))

theorem de_det {x} (hx : x ∈ c.C 1000) : (fderiv ℝ c.e x).det ≠ 0 := by
  have d := mat_det_mul (fderiv ℝ c.e x) (fderiv ℝ c.h (c.e x))
  rw [h.de_dh hx, mat_det_one] at d
  exact left_ne_zero_of_mul (d.symm.trans_ne one_ne_zero)

theorem dh_eq {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.h (c.e x) = (fderiv ℝ c.e x).inverse :=
  (left_inv_eq_right_inv (mat_inverse_mul (h.de_det hx)) (h.de_dh hx)).symm

theorem dh_de {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.h (c.e x) * fderiv ℝ c.e x = 1 := by
  rw [h.dh_eq hx, mat_inverse_mul (h.de_det hx)]

end PressureFeedback.ChamberPackets.Camera.ChartOk

namespace PressureFeedback.ChamberPackets.Staff

variable {p : CostBounds} {c : Camera p} {f : Staff}

namespace Panel

variable {v : StaffView} (h : f.Panel c v)
include h

theorem det_ne (t z) (hz : z.1 ∈ c.C 1000) : (v.F t z).det ≠ 0 :=
  ((by norm_num : (0 : ℝ) < 0.5).trans_le (h.trim.det _ _ hz)).ne'

theorem good_slope (b) : Good fun t => slice (v.Yt t) b :=
  h.good_t.comp (.of_contDiff (contDiff_id.prodMk contDiff_const))

theorem F_eq (hc : c.ChartOk) (t b) {x} (hx : x ∈ c.C 1000) :
    v.F t (x, b) = fderiv ℝ (slice (v.Y t) b) (c.e x) * fderiv ℝ c.e x :=
  (h.flat t b hx).fderiv_eq.symm.trans
    (fderiv_comp _ ((h.moves b).good.diff t _) (hc.e.differentiable (by simp) x))

theorem Ft_eq (hc : c.ChartOk) (t b) {x} (hx : x ∈ c.C 1000) :
    v.Ft t (x, b) = fderiv ℝ (slice (v.Yt t) b) (c.e x) * fderiv ℝ c.e x :=
  (h.flat_t t b hx).fderiv_eq.symm.trans
    (fderiv_comp _ ((h.good_slope b).diff t _) (hc.e.differentiable (by simp) x))

theorem deriv_jac (x b) {t} (ht : t ∈ f.period) :
    HasDerivWithinAt (fun s => fderiv ℝ (slice (v.Y s) b) x)
      (fderiv ℝ (slice (v.Yt t) b) x) f.period t :=
  time_deriv_fderiv
    ((h.moves b).good.cxOn fun x _ hs => (h.deriv (x, b) hs).continuousWithinAt)
    ((h.good_slope b).cxOn fun x =>
      (h.cont_t.comp (continuous_id.prodMk (continuous_const (y := (x, b))))).continuousOn)
    (by decide) ordConnected_Icc isOpen_univ
    (fun x _ _ hs => h.deriv (x, b) hs) (mem_univ x) ht

theorem deriv_F (hc : c.ChartOk) {z} (hz : z.1 ∈ c.C 1000)
    {t} (ht : t ∈ f.period) :
    HasDerivWithinAt (fun s => v.F s z) (v.Ft t z) f.period t := by
  obtain ⟨x, b⟩ := z
  simp only [h.F_eq hc _ _ hz, h.Ft_eq hc _ _ hz]
  exact (h.deriv_jac _ b ht).mul_const _

theorem frozen_F (hc : c.ChartOk) {z} (hz : z.1 ∈ c.C 1000) :
    f.Frozen (fun s => v.F s z) := by
  obtain ⟨x, b⟩ := z
  intro t
  simp only [h.F_eq hc _ _ hz, h.frozen t]

theorem frame_change (hc : c.ChartOk) (t) {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.e x * (v.F t (x, 0)).inverse = (v.F₀ t (c.e x)).inverse := by
  rw [h.F_eq hc _ _ hx, mat_inverse_mul_rev, ← mul_assoc, mat_mul_inverse (hc.de_det hx), one_mul]

end Panel

namespace Woven

variable (h : f.Woven c)
include h

theorem first_e {x} (hx : x ∈ c.C 1000) :
    f.F f.a (x, 0) = fderiv ℝ c.e x := by
  rw [h.panel.F_eq h.chart _ _ hx]
  change fderiv ℝ (f.Y₀ f.a) _ * _ = _
  rw [h.initial, fderiv_id]
  exact one_mul _

theorem launch_eq {x} (hx : x ∈ c.C 1000) :
    f.launch (c.e x) = adjug (fderiv ℝ c.h (c.e x)) (f.η (x, 0)) := by
  have hv : pullTwo c.e f.launch x = f.η (x, 0) := (h.pull hx).self_of_nhds
  rw [← hv, pullTwo, jacobian_eq_fderiv, ofRealMat_real, ← mul_apply_eq_comp, ← adjug_mul,
      h.chart.de_dh hx, adjug_one]
  rfl

end Woven

/-- Wall launch is horizontal through the flat-label chart. -/
theorem Propels.horizontal (h : f.Propels c) (x) : fderiv ℝ c.h x (f.launch x) 2 = 0 := by
  by_cases e : f.launch x = 0
  · rw [e, map_zero]
    rfl
  obtain ⟨y, hy, rfl⟩ := h.woven.support e
  have hy' : y ∈ c.C 1000 :=
    h.ok.cabins_inside (i := 0) (by norm_num) (by norm_num) hy
  obtain ⟨_, ha⟩ := h.axes
  rw [h.woven.launch_eq hy', ← mul_apply_eq_comp, mul_adjug]
  simp [ha.horizontal]

end PressureFeedback.ChamberPackets.Staff

namespace PressureFeedback.ChamberPackets

/-- FTC with the clipping convention for frozen fields. -/
theorem Good.prim_eq_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : ℝ → E → F} (hv : Good v)
    {a b} (hab : a ≤ b) (hd : HasDtR u v (Icc a b))
    (hf : ∀ t, u (ChamberPackets.clip a b t) = u t) (t) :
    ChamberPackets.prim a b v t = u t - u a := by
  funext x
  have hc := clip_mem hab t
  simpa only [hf] using! ((hd x).mono (Icc_subset_Icc_right hc.2)).integral_eq_sub hc.1
    (hv.intervalIntegrable x _ _)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
