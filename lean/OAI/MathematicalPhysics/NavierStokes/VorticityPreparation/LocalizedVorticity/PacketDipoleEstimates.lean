module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
public import OAI.Analysis.VectorCalculus.Dipole
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.PowerBoundWithLocalErrors
import OAI.Analysis.VectorCalculus.Pullback

/-! # Packet dipole estimates

Elementary bounds and covariance under rigid motions.
Asymptotic dipole of the write profile. Stability under heat
(use the truncated kernel to avoid weighted tail estimates).
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity
open _root_.MeasureTheory Metric Filter
open scoped FastNormed FastVector

@[expose] public section
section

variable (O : R3 ≃ₗᵢ[ℝ] R3)

def spin (f : VF) : VF :=
  fun x => ofRealMat ℂ (O : Mat 3 3) (f (O.symm x))

variable {f g : VF} {A : ℝ}

theorem ofRealMat_norm_le (x : C3) :
    ‖ofRealMat ℂ (O : Mat 3 3) x‖ ≤ ‖x‖ := by
  refine ((ofRealMat ℂ (O : Mat 3 3)).le_opNorm x).trans ?_
  have h : ‖(O : Mat 3 3)‖ = 1 := O.norm_toContinuousLinearMap
  rw [norm_ofRealMat, h, one_mul]

theorem SupLe.spin (hf : SupLe f A) : SupLe (spin O f) A :=
  fun _ => (ofRealMat_norm_le O _).trans (hf _)

theorem spin_sub : spin O (f - g) = spin O f - spin O g :=
  funext fun _ => map_sub ..

theorem SupLe.spin_dist (hf : SupLe (f - g) A) :
    SupLe (LocalizedVorticity.spin O f - LocalizedVorticity.spin O g) A := by
  rw [← spin_sub]
  exact hf.spin O

variable {O}

theorem spin_eq (hd : (O : Mat 3 3).det = 1) :
    spin O f = pullTwo O.symm f := by
  let B := (O.symm : Mat 3 3)
  let A := (O : Mat 3 3)
  have hinv : A * B = 1 :=
    ContinuousLinearMap.ext O.apply_symm_apply
  have det : B.det = 1 := by
    rw [← one_mul B.det, ← hd, ← mat_det_mul, hinv, mat_det_one, hd]
  have h : adjug B = A :=
    (left_inv_eq_right_inv hinv (by rw [mul_adjug, det, one_smul])).symm
  funext x
  rw [pullTwo, jacobian_eq_fderiv]
  change _ = ofRealMat ℂ (adjug (fderiv ℝ B x)) _
  rw [B.fderiv, h]
  rfl

theorem dipole_spin (hf : IsPacket A f) (hd : (O : Mat 3 3).det = 1) :
    dipole (spin O f) = ofRealMat ℂ (O : Mat 3 3) (dipole f) :=
  dipole_rotate hf.cont hf.compact O hd

theorem IsPacket.spin (hf : IsPacket A f) (hd : (O : Mat 3 3).det = 1) :
    IsPacket A (spin O f) where
  smooth := ((ofRealMat ℂ (O : Mat 3 3)).restrictScalars ℝ).contDiff.comp
    (hf.smooth.comp (by fun_prop))
  div := by
    rw [spin_eq hd]
    funext x
    rw [coordDivergence_pullTwo (by fun_prop) (hf.diff _), hf.div]
    simp
  supp {x} hx := by rw [LocalizedVorticity.spin, hf.supp (by rwa [O.symm.norm_map]), map_zero]

end

theorem IsPacket.dipole_shift {A f} (h : IsPacket A f) (z : R3) :
    dipole (LocalizedVorticity.shift z f) = dipole f :=
  dipole_translate (h.smooth.of_le (by decide)) h.compact h.div z

theorem IsPacket.dipole_real {f A} (pack : IsPacket A f)
    (h : ∀ x, conjVec (f x) = f x) :
    ofRealVec ℂ (reVec ℂ (dipole f)) = dipole f := by
  have fix : conjVec (dipole f) = dipole f := by
    unfold dipole
    rw [show (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℝ) by simp, Complex.coe_smul, map_smul,
      ← conjVec.integral_comp_comm (integrable_dipole pack.cont pack.compact)]
    simp_rw [conjVec_cross, conjVec_ofRealVec, h]
  ext i : 1
  exact Complex.conj_eq_iff_re.mp (congrArg (fun v : C3 => v i) fix)

theorem IsPacket.norm_dipole_diff {f g : VF} {R A : ℝ}
    (hf : IsPacket R f) (hg : IsPacket R g) (hr : 0 ≤ R) (hb : SupLe (f - g) A) :
    ‖dipole f - dipole g‖ ≤ 10 * R ^ 4 * A := by
  rw [← dipole_sub hf.cont hf.compact hg.cont hg.compact]
  exact norm_dipole_le hr hb (fun _ hx => (hf.sub hg).supp hx)

end

/-- Dipole of truncated filter. -/
private theorem IsPacket.dipole_filter {f : VF} {R r N : ℝ}
    (hp : IsPacket R f) (k : Cycle.KernelOK N) (hr : r ∈ Set.Ioc 0 1) :
    IsPacket (R + Cycle.radius N) (Cycle.filterK N r f) ∧
    dipole (Cycle.filterK N r f) = (∫ x, Cycle.K N x) • dipole f := by
  constructor
  · refine ⟨k.sol_filt hp.toSol r, fun x hx => ?_⟩
    rw [← norm_le_zero_iff]
    refine k.filt_le hr.1.le (fun y hy => ?_)
    rw [hp.supp, norm_zero]
    have : ‖x - y‖ ≤ Cycle.radius N := by
      rw [norm_sub_rev]
      pay [hy, k.radius_big, hr.1, hr.2]
    tiny_linarith only [this, hx, norm_le_norm_sub_add x y]
  · let B : R3 →L[ℝ] C3 →L[ℝ] C3 :=
      ((crossCLM ℂ).bilinearRestrictScalars ℝ).comp (ofRealVec ℂ)
    have i := k.integral_filt B.flip hp.cont hp.compact (g := fun x => x) continuous_id hr.1
    change _ = ∫ x, B x (Cycle.filterK N r f x) at i
    simp only [k.filt_id, map_smul, integral_smul] at i
    change (2 : ℂ)⁻¹ • (∫ x, B x (Cycle.filterK N r f x)) = _
    rw [← i, smul_comm]
    rfl

namespace Wash
variable (N : ℝ) [Big N]

private theorem at_T :
    ‖dipole (T N) - unitVec 0‖ ≤ N ^ (-900 : ℝ) := by
  let k := kernel N
  rw [T_curl, dipole_curl, integral_smul_const]
  · conv_lhs => arg 1; rhs; rw [← one_smul ℝ (unitVec 0 : C3)]
    rw [← sub_smul, norm_smul, norm_unitVec, mul_one, norm_sub_rev]
    exact k.mass.trans ((half_le_self Cycle.negligible_pos.le).trans (negligible_small N))
  · exact ((Cycle.K_smooth N).of_le (by decide)).smul contDiff_const
  · exact k.compact.smul_right

private theorem moment_profile (r : Register) (h : r.Good N) :
    ‖dipole r.profile - unitVec 0‖ ≤ N ^ (-9 : ℝ) := by
  have p := h.toIsPacket
  have q := isPacket_T N
  refine err_via (dipole (T N)) ?_
  have hb (x) : ‖(r.profile - T N) x‖ ≤ N ^ (-10 : ℝ) + N ^ (-900 : ℝ) := by
    rw [Pi.sub_apply]
    refine err_link (h.profile_close x) ?_
    rw [norm_sub_rev]
    exact T_close N _
  have err := p.norm_dipole_diff (q.mono (by pay [big N])) (by pay [big N]) hb
  pay [err, at_T N, big N]

end Wash

open LocalizedVorticity.Cycle

namespace DipoleAPI

public theorem profile : ∀ᶠ N in atTop, ∀ r : Register, r.Good N →
    ‖dipole r.profile - unitVec 0‖ ≤ N ^ (-9 : ℝ) := by
  filter_upwards [Wash.big_eventually] with N _
  exact Wash.moment_profile N

/-- Stability of dipole under a unit-or-shorter-time nominal heat. -/
public theorem diffuse : ∀ᶠ E : ℝ in atTop, ∀ {f g A B} {t : ℝ},
    IsPacket (E ^ (0.5 : ℝ)) f → IsPacket (E ^ (0.5 : ℝ)) g →
    t ∈ Set.Ioc 0 1 → SupLe f A → SupLe (g - heat t f) B →
    ‖dipole g - dipole f‖ ≤ E ^ 3 * B + Real.exp (-(E ^ (0.2 : ℝ))) * A := by
  have hn := tendsto_rpow_atTop (show 0 < (10 : ℝ) by norm_num)
  filter_upwards [hn.eventually eventually_kernel,
    eventually_ge_atTop ((2 : ℝ) ^ (100000 : ℝ))] with E k hE f g A B t hp hq ht hf hb
  let N := E ^ (10 : ℝ)
  let R := E ^ (0.5 : ℝ)
  have hn' : N = E ^ (10 : ℝ) := rfl
  have hr' : R = E ^ (0.5 : ℝ) := rfl
  have hne : negligible N ≤ Real.exp (-(E ^ (0.2 : ℝ))) * E ^ (-10 : ℝ) := by
    rw [Real.rpow_def_of_pos (by pay [hE]) (-10 : ℝ), ← Real.exp_add,
      negligible, Real.exp_le_exp, mul_neg, ← neg_add, neg_le_neg_iff]
    pay [hE, hn', Real.log_le_rpow_div (x := E) (by pay [hE]) (show 0 < (0.1 : ℝ) by pay)]
  let r := Real.sqrt t
  have rp : 0 < r := Real.sqrt_pos.mpr ht.1
  have rsq : r ^ 2 = t := Real.sq_sqrt ht.1.le
  let V := filterK N r f
  obtain ⟨pv, d⟩ := hp.dipole_filter k (r := r) ⟨rp, by pay [rp, rsq, ht.2]⟩
  have close x : ‖(g - V) x‖ ≤ B + negligible N / 2 * A := by
    refine err_link (hb x) ?_
    simpa only [one_mul, one_smul, rsq] using k.trunc zero_lt_one rp hp.cont hf x
  have ed : ‖dipole V - dipole f‖ ≤ negligible N / 2 * (10 * R ^ 4 * A) := by
    unfold V
    rw [d, norm_sub_rev]
    conv_lhs => arg 1; lhs; rw [← one_smul ℝ (dipole f)]
    rw [← sub_smul, norm_smul]
    exact mul_le_mul k.mass (norm_dipole_le (by pay [hr', hE]) hf (fun _ hx => hp.supp hx))
      (norm_nonneg _) (by unfold negligible; positivity)
  refine err_via (dipole V) ?_
  have eg := (hq.mono (show R ≤ 2 * R by pay [hr', hE])).norm_dipole_diff
    (pv.mono (by unfold radius; pay [hr', hn', hE])) (by pay [hr', hE]) close
  pay [ed, eg, hf.nonneg, hb.nonneg, hn', hr', hne, hE,
    Real.exp_pos (-(E ^ (0.2 : ℝ))), negligible_pos (N := N)]

end DipoleAPI
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
