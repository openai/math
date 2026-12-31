module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.ReadingAfterChangeOfCellSize
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Calibration
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketDipoleEstimates
import OAI.Analysis.NormEstimates.Triangle
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.PowerBoundWithLocalErrors
import OAI.Analysis.VectorCalculus.Adjugate

/-!
# Calibration on the magnetic packets

Sup and dipole readings, even after terminal heat (its width
tends to zero only logarithmically). One or two operations.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Bridge.Mag

open Filter Terminal
open scoped FastNormed FastVector Finance

public structure Valid (c : Caps) : Prop extends Register.Good c.reg c.N where
  translate {p : Look} {f} :
    ‖p.offset‖ ≤ 1 →
    IsPacket (tray c) f →
    SupLe (f - (1 : ℂ) • target c p) (c.N ^ (-7 : ℝ)) →
    Close (unitVec p.turn) p.offset f (cost c.N)
  rotated {j f g} :
    IsPacket (tray c) f →
    SupLe (f - (1 : ℂ) • target c ⟨0, 0⟩) (c.N ^ (-7 : ℝ)) →
    IsPacket (tray c) g →
    SupLe (g - c.reg.read f • target c ⟨0, j⟩) (c.N ^ (-7 : ℝ)) →
    Close (unitVec j) 0 g (cost c.N)

private theorem pose (j : Fin 3) :
    spin (cycle j) template = shape (unitVec j) := by
  let O := cycle j
  let A := (O : Mat 3 3)
  rw [← shape_unit, show unitVec j = ofRealMat ℂ A (unitVec 0) from by
    rw [← ofRealVec_unitVec 0, ofRealMat_ofRealVec,
      show A (unitVec 0) = unitVec j from cycle_axis j, ofRealVec_unitVec]]
  funext x
  have e : A (grad (gaussianKernel (1 : ℝ)) (O.symm x)) = grad (gaussianKernel (1 : ℝ)) x := by
    rw [grad_gauss_one, grad_gauss_one, map_smul, map_smul,
      show A (O.symm x) = x from O.apply_symm_apply x,
        gaussianKernel_real, gaussianKernel_real, O.symm.norm_map]
  conv_rhs => rw [shape, ← e, ← ofRealMat_ofRealVec, ← cof_cross, cof_isometry O (cycle_det j)]
  rfl

section
variable {c : Caps} [c.Funds] {k : ℝ} [Wash.Big k]

private abbrev Tally (c : Caps) (k : ℝ) :=
  1000 ≤ k ∧ k = Real.log c.N ^ (0.1 : ℝ) ∧ 0 < Real.log c.N ∧ Real.log c.N ≤ c.N ∧ readCost ≤ k

/-- After terminal heat (time k^-10), we are still close to the
nominal shape. Use the kernel truncation comparison with parameter k. -/
private theorem blur (m : Calibration c) (b : Tally c k) (p : Look) :
    SupLe (target c p - shift p.offset (shape (unitVec p.turn))) (k ^ (-8 : ℝ)) := by
  let u := p.map c.reg.profile
  have f := (p.packet m.reg.toIsPacket).cont
  -- The profile actually has jets bounded by a constant.
  have j : Jets 2 32 u := p.jets (by
    rw [← sub_add_cancel c.reg.profile template]
    exact ((m.reg.jet_close.order (by decide)).add
      (fun x _ => jetAt_template 2 x)).weaken (by pay [b]))
  let r := Real.sqrt (Real.log c.N)⁻¹
  have hr2 : r ^ 2 = (Real.log c.N)⁻¹ := Real.sq_sqrt (by pay [b])
  have hr : 0 < r := Real.sqrt_pos.mpr (by pay [b])
  have h := Wash.kernel k
  have hn := Wash.negligible_small k
  have pos := Cycle.negligible_pos (N := k)
  intro x
  have cut := h.trunc zero_lt_one hr f (fun y => (j y trivial).norm_le) x
  simp only [one_mul, one_smul, hr2] at cut
  have er := h.filt_error (y := x) (r := r) (by pay [hn, pos, hr2, hr, b]) f
    (fun y _ => (j y trivial).mono le_rfl one_le_two le_rfl)
  have basis : SupLe (c.reg.profile - template) (c.N ^ (-10 : ℝ)) := m.reg.profile_close
  rw [← pose]
  exact err_chain (err_link cut er) (basis.spin_dist (cycle p.turn) (x - p.offset))
    (by pay [b, hn, pos, hr2, hr])

/-- Error propagation through a look with gain close to one. -/
private theorem step (m : Calibration c) (b : Tally c k) {p : Look} {a : ℂ} {e : ℝ} {f : VF}
    (hp : ‖p.offset‖ ≤ 1) (pack : IsPacket (tray c) f)
    (sup : SupLe (f - a • target c p) (c.N ^ (-7 : ℝ)))
    (ha : ‖a - 1‖ ≤ e) (lo : k ^ (-7 : ℝ) ≤ e) (hi : e ≤ k ^ (-3 : ℝ)) :
    Close (unitVec p.turn) p.offset f (k ^ 2 * e) := by
  let d : C3 := unitVec p.turn
  have hd : ‖d‖ = 1 := norm_unitVec _
  have dom : ‖a‖ ≤ 2 := by
    refine norm_via 1 ?_
    rw [norm_one]
    pay [ha, hi, b]
  have dip : ‖dipole f - d‖ ≤ k * e := by
    have axis : ‖ofRealVec ℂ (basis c p.turn) - d‖ ≤ c.N ^ (-8 : ℝ) := by
      rw [show d = ofRealVec ℂ (unitVec p.turn) from (ofRealVec_unitVec _).symm,
        ← map_sub, norm_ofRealVec]
      exact m.axis_close _
    have er := m.measure hp pack sup
    rw [← sub_add_sub_cancel (dipole f) (a • d) d,
      ← sub_add_sub_cancel (dipole f) (a • ofRealVec ℂ (basis c p.turn)), ← smul_sub,
      show a • d - d = (a - 1) • d by rw [sub_smul, one_smul]]
    pay [axis, hd, er, dom, ha, b, lo]
  have diff : SupLe (f - shift p.offset (shape d)) (k * e) := by
    have extra : SupLe (a • target c p - target c p) (‖a - 1‖ * 10) := by
      simpa only [sub_smul, one_smul] using (m.light p).smul (a - 1)
    exact ((sup.trans extra).trans (blur m b p)).mono (by pay [b, ha, lo])
  refine ⟨?_, diff.mono (by pay [b, lo]), dip.trans (by pay [b, lo]), ?_, ?_⟩
  · refine (fill diff (fun _ => shape_sup d _)).mono ?_
    rw [hd]
    linarith only [show k * e ≤ 1 by pay [b, hi, lo]]
  · have ct : Continuous (shift p.offset (shape d)) := (shape_cont d).comp (by fun_prop)
    refine (readChi_err (B := k * e) pack.cont ct (diff.mono (by pay [b, lo]))).trans ?_
    pay [b, lo, ten_le_readCost]
  · exact (response_bound _ d).trans (by pay [b, lo, dip, ten_le_readCost])

/-- The rotated case uses the reading of the first heated copy as
gain for the second one. -/
private theorem finish (m : Calibration c) (b : Tally c k) : Valid c := by
  have start {p : Look} {f} (hp : ‖p.offset‖ ≤ 1) (pack : IsPacket (tray c) f)
      (sup : SupLe (f - (1 : ℂ) • target c p) (c.N ^ (-7 : ℝ))) :=
    step m b hp pack sup (by rw [sub_self, norm_zero]; pay [b]) le_rfl (by pay [b])
  refine ⟨m.reg, ?_, ?_⟩
  · exact fun hp pack sup => (start hp pack sup).mono (by unfold cost; pay [b])
  · intro j f g pf sf pg sg
    have h := start (by simp) pf sf
    have r : ‖readChi f - readChi (shift 0 (shape (unitVec 0)))‖ ≤ _ := h.read
    rw [shape_unit, show shift 0 template = template from funext fun x => by simp [shift],
      readChi_template] at r
    have last := step m b (by simp) pg sg
      (err_chain (m.reg.read_close pf.cont h.bound) r (by pay [b])) (by pay [b]) le_rfl
    exact last.mono (by unfold cost; pay [b])

end

public theorem valid
    [Wash.API] : ForCaps Valid := by
  intro _ c h
  have t := Real.tendsto_log_atTop.comp h.grows_N.tendsto
  have u := (tendsto_rpow_atTop (by norm_num : 0 < (0.1 : ℝ))).comp t
  filter_upwards [calibration h, h.funds, u.eventually Wash.big_eventually,
    u.eventually (eventually_ge_atTop 1000), t.eventually (eventually_gt_atTop 0),
    u.eventually (eventually_ge_atTop readCost)] with i m _ big large pos fee
  exact finish m ⟨large, rfl, pos, Real.log_le_self (by pay), fee⟩

end VorticityPreparation.LocalizedVorticity.Bridge.Mag

end

end OAI.MathematicalPhysics.NavierStokes
