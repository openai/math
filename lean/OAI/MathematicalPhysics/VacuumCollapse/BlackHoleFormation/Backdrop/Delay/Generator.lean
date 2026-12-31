module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Clocks, generators and path tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Delay clocks and envelopes
-/

section
/-- Integral of the error envelope. -/
def J (d : Backdrop) (t : ℝ) := ∫ s in (0 : ℝ)..t, d.m.env s

variable {s t C : ℝ} {d : Backdrop}

lemma J_zero (d : Backdrop) : J d 0 = 0 := intervalIntegral.integral_same

lemma zero_K (d : Backdrop) : d.K 0 = 0 := intervalIntegral.integral_same

private lemma cd_mk {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, hg.congr (fun t => (hd t).deriv.symm)⟩

lemma mvt {f g : ℝ → ℝ} (hst : s ≤ t) (hd : ∀ u ∈ Icc s t, HasDerivAt f (g u) u) :
    ∃ u ∈ Icc s t, f t - f s = g u * (t-s) := by
  rcases hst.eq_or_lt with rfl|hst
  · exact ⟨s, ⟨le_rfl, le_rfl⟩, by rarith⟩
  obtain ⟨u, hm, he⟩ := exists_hasDerivAt_eq_slope f g hst
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u ⟨hu.1.le, hu.2.le⟩)
  exact ⟨u, ⟨hm.1.le, hm.2.le⟩, (div_eq_iff (sub_pos.mpr hst).ne').mp he.symm⟩

namespace Setup

variable (hd : Setup d C)
include hd

lemma κ_cont : Continuous (κ d) := continuous_iff_continuousAt.mpr fun t =>
  (Model.contDiffAt_kappa (hd.path t)).continuousAt.comp hd.settles.smooth.continuous.continuousAt

lemma dK (t : ℝ) : HasDerivAt d.K (κ d t) t :=
  (hd.κ_cont.integral_hasStrictDerivAt ..).hasDerivAt

lemma cd_K : ContDiff ℝ 1 d.K := cd_mk hd.dK hd.κ_cont

lemma dJ (t : ℝ) : HasDerivAt (J d) (d.m.env t) t :=
  (hd.settles.env_cont.integral_hasStrictDerivAt ..).hasDerivAt

lemma cd_J : ContDiff ℝ 1 (J d) := cd_mk hd.dJ hd.settles.env_cont

lemma J0 (ht : 0 ≤ t) : 0 ≤ J d t :=
  intervalIntegral.integral_nonneg ht (fun u _ => hd.env0 u)

lemma J_le (ht : 0 ≤ t) : J d t ≤ d.ε := hd.settles.env_integral _ ht

lemma J1 (ht : 0 ≤ t) : J d t ≤ 1 := (hd.J_le ht).trans hd.eps_one

lemma increment (hst : s ≤ t) : d.K t - d.K s ∈ Icc ((t-s)/8) (t-s) := by
  obtain ⟨u, _, e⟩ := mvt hst (fun u _ => hd.dK u)
  exact ⟨by rarith [e, (hd.κ_bounds u).1 * hst, hst],
    by rarith [e, (hd.κ_bounds u).2 * hst, hst]⟩

lemma mono : Monotone d.K := by
  intro s t hst
  rarith [(hd.increment hst).1, hst]

end Setup

lemma late_est : ∀ᶠ L : ℝ in atTop, ∀ {d C}, Setup d C →
    ∀ {s t}, 0 ≤ s → s ≤ t →
      |d.K t - d.K s - Model.kappa d.m.final * (t-s)| ≤ L * (t-s) * decay s := by
  have cd : ContDiffOn ℝ ∞ Model.kappa (Metric.closedBall 0 (2/1000)) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    exact (Model.contDiffAt_kappa (by rarith [hp])).contDiffWithinAt
  obtain ⟨B, hB⟩ := cd.exists_lipschitzOnWith (by decide) (convex_closedBall ..)
    (isCompact_closedBall ..)
  filter_upwards [eventually_ge_atTop B.val] with L hL
  intro d C hd s t hs hst
  obtain ⟨u, hu, e⟩ := mvt hst (fun u _ => hd.dK u)
  rw [e, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst), mul_right_comm L]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
  rw [← Real.dist_eq]
  have mem {p} (hp : ‖p - d.p‖ ≤ d.ε) : p ∈ Metric.closedBall 0 (2/1000) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hd.near hp
  refine (hB.dist_le_mul _ (mem (hd.settles.near u)) _ (mem hd.settles.final_near)).trans ?_
  refine mul_le_mul hL ?_ dist_nonneg (B.coe_nonneg.trans hL)
  rw [dist_eq_norm]
  exact (hd.settles.limit u (hs.trans hu.1)).trans
    ((mul_le_of_le_one_left (decay_nonneg u) hd.eps_one).trans (decay_anti hs hu.1))

end

/-!
## Moving frame following the horizon generators
-/

section

lemma zero_D (d : Backdrop) (n : V 3) : d.D 0 n = n :=
  SphereField.φ_zero ..

namespace Setup

variable {d : Backdrop} {C t : ℝ} {n : V 3} (hd : Setup d C)
include hd

private lemma good : SphereField.Good d.turns 1 (Ici 0) where
  one_le := le_rfl
  le_infty := by decide
  interval := isPreconnected_Ici
  zero_mem := self_mem_Ici
  cd {t n} ht hn := by
    let z := d.h.pt t n
    have htube := hd.tubept ht hn
    have h : ContDiffAt ℝ 1 (d.h.turn d.g) z :=
      ((contDiffAt_ang (k := 2) (xlt (hd.pt ht hn))).fderiv_right (by decide)).clm_apply
        (hd.horizon.light_cd htube)
    exact h.comp (t, n) (Height.pt_cd (hd.h_cd ht _))
  tangent {t n} ht hn := by
    have h : ang (d.h.pt t n) ⬝ᵥ d.turns (t, n) = 0 :=
      ang_dot_fderiv (xlt (hd.pt ht hn)) _
    rwa [hd.angpt ht hn] at h

lemma Drad (ht : 0 ≤ t) (hn : rad n = 1) : rad (d.D t n) = 1 :=
  hd.good.rad_φ ht hn

lemma dD (ht : 0 ≤ t) (hn : rad n = 1) :
    HasDerivAt (fun u => d.D u n) (d.turns (t, d.D t n)) t :=
  hd.good.hasDerivAt_φ ht hn

lemma cd_D (ht : 0 ≤ t) (hn : rad n = 1) :
    ContDiffAt ℝ 1 (fun u => d.D u n) t :=
  (hd.good.cd_φ ht hn).comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma bij (ht : 0 ≤ t) : BijOn (d.D t) {n | rad n = 1} {n | rad n = 1} :=
  hd.good.bijOn_flow self_mem_Ici ht

lemma generator_mem (ht : 0 ≤ t) (hn : rad n = 1) : d.generator n t ∈ screen :=
  hd.pt ht (hd.Drad ht hn)

lemma generator_gap (ht : 0 ≤ t) (hn : rad n = 1) : d.h.gap (d.generator n t) = 0 :=
  hd.gappt ht (hd.Drad ht hn)

lemma generator_ang (ht : 0 ≤ t) (hn : rad n = 1) : ang (d.generator n t) = d.D t n :=
  hd.angpt ht (hd.Drad ht hn)

lemma generator_deriv (ht : 0 ≤ t) (hn : rad n = 1) :
    HasDerivAt (d.generator n) (d.h.light d.g (d.generator n t)) t := by
  let z := d.generator n t
  let v := d.h.light d.g z
  have hz := xlt (hd.generator_mem ht hn)
  have tube : z ∈ Height.tube := hd.tubept ht (hd.Drad ht hn)
  have t' : v 0 = 1 := hd.horizon.light_time tube
  have n' : fderiv ℝ ang z v = d.turns (t, d.D t n) := rfl
  have g' : fderiv ℝ d.h.gap z v = 0 := by
    have h := hd.horizon.gap_rate tube
    rw [hd.generator_gap ht hn, mul_zero, sub_zero, abs_zero, mul_zero] at h
    exact abs_nonpos_iff.mp h
  have dh := (hd.h_cd ht (d.D t n)).differentiableAt one_ne_zero
  rw [Height.gap_d hz, n', t', hd.generator_ang ht hn] at g'
  · change HasDerivAt _ v t
    rw [← dpolar_repr hz v, t', n', ← sub_eq_zero.mp g']
    exact hasDerivAt_polar (hasDerivAt_id t)
      (dh.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hd.dD ht hn)))
      (hd.dD ht hn) (hd.h_lt ht _) (hd.Drad ht hn)
  · rw [hd.generator_ang ht hn]
    exact dh

lemma light_causal {z : V 4} (hz : z ∈ screen) (tube : z ∈ Height.tube) :
    d.cyl.lor.causal z (d.h.light d.g z) := by
  apply (hd.sliced hz).causal_iff.mpr
  rw [d.cyl_g_eq (tube_pos tube), hd.horizon.light_time tube]
  exact ⟨(hd.horizon.light_null tube).le, zero_le_one⟩

lemma causalOn [Lor.PathTheory] (hn : rad n = 1) :
    d.cyl.lor.CausalOn (d.generator n) (Ici 0) := by
  refine .of_deriv (fun t ht => (hd.generator_deriv ht hn).differentiableAt) ?_
  intro t ht
  rw [(hd.generator_deriv ht hn).deriv]
  exact hd.light_causal (hd.generator_mem ht hn) (hd.tubept ht (hd.Drad ht hn))

end Setup
end

/-!
## Cancellation of the rotational drift
-/

section

variable {d : Backdrop} {t C : ℝ} {n m : V 3}

private lemma envelope {f g f' g' : ℝ → ℝ}
    (df : ∀ u, 0 ≤ u → HasDerivAt f (f' u) u)
    (dg : ∀ u, 0 ≤ u → HasDerivAt g (g' u) u)
    (le : ∀ u, 0 ≤ u → |f' u| ≤ g' u) (ht : 0 ≤ t) :
    |f t - f 0| ≤ g t - g 0 := by
  rw [abs_le]
  constructor
  · obtain ⟨u, hu, e⟩ := mvt ht (fun u hu => (df u hu.1).add (dg u hu.1))
    simp only [Pi.add_apply] at e
    rarith [e, (abs_le.mp (le u hu.1)).1 * ht]
  · obtain ⟨u, hu, e⟩ := mvt ht (fun u hu => (df u hu.1).sub (dg u hu.1))
    simp only [Pi.sub_apply] at e
    rarith [e, (abs_le.mp (le u hu.1)).2 * ht]

private lemma turns_eq (d : Backdrop) (t : ℝ) (n : V 3) :
    d.turns (t, n) = d.h.wobble d.g d.m t n + Model.omega (d.m.path t) ⨯₃ n :=
  (sub_add_cancel ..).symm

namespace Setup
open SmoothBranching.Extensions

variable (hd : Setup d C)
include hd

/-- One-sided Lipschitz estimate with integrable rate. -/
lemma drift (ht : 0 ≤ t) (hn : rad n = 1) (hm : rad m = 1) :
    (n-m) ⬝ᵥ (d.turns (t, n) - d.turns (t, m)) ≤
      2*C * d.m.env t * rad (n-m)^2 := by
  rw [turns_eq, turns_eq d t m, add_sub_add_comm, ← map_sub, dotProduct_add, dot_cross_self, add_zero]
  refine ((le_abs_self _).trans (abs_dotProduct_le ..)).trans ?_
  have lip := hd.horizon.wobble_lip (early ht) hn hm
  have twice := rad_le_twice (d.h.wobble d.g d.m t n - d.h.wobble d.g d.m t m)
  have r := rad_nonneg (n-m)
  rarith [twice * r, lip * r, (norm_le_rad (n-m)) * hd.Cpos * hd.env0 t * r]

open Kerr.Model (spin rad_spin_le)

private lemma drift_spin (ht : 0 ≤ t) (hn : rad n = 1) :
    |spin (deriv d.m.path t) ⬝ᵥ n + spin (d.m.path t) ⬝ᵥ d.turns (t, n)|
      ≤ (2+C) * d.m.env t := by
  rw [turns_eq, Model.omega, map_smul, LinearMap.smul_apply, dotProduct_add, dotProduct_smul,
    dot_self_cross, smul_zero, add_zero, add_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_dotProduct_le ..).trans ?_)
    ((abs_dotProduct_le ..).trans ?_))
  · rw [hn, mul_one]
    rarith [rad_spin_le (deriv d.m.path t), hd.settles.rate t]
  · have r : rad (spin (d.m.path t)) ≤ 1/2 := by rarith [rad_spin_le (d.m.path t), hd.path t]
    refine (mul_le_mul_of_nonneg_right r (rad_nonneg _)).trans ?_
    rarith [rad_le_twice (d.h.wobble d.g d.m t n), hd.horizon.wobble_le (early ht) hn]

private lemma replace_spin (t : ℝ) (hn : rad n = 1) :
    |spin (d.m.path t) ⬝ᵥ n - spin d.p ⬝ᵥ n| ≤ 2 * d.ε := by
  rw [← sub_dotProduct, Model.spin, Model.spin, ← sp_sub]
  refine (abs_dotProduct_le ..).trans ?_
  rw [hn, mul_one]
  exact (rad_spin_le _).trans (mul_le_mul_of_nonneg_left (hd.settles.near t) zero_le_two)

lemma latitude {L : ℝ} (hL : 6+C ≤ L) (ht : 0 ≤ t) (hn : rad n = 1) :
    |spin d.p ⬝ᵥ (d.D t n - n)| ≤ L * d.ε := by
  have da (s : ℝ) : HasDerivAt (fun s => spin (d.m.path s)) (spin (deriv d.m.path s)) s :=
    (hd.settles.smooth.differentiable one_ne_zero s).hasDerivAt.sp
  have h := envelope (fun s hs => (da s).dotProduct (hd.dD hs hn))
    (fun s _ => (hd.dJ s).const_mul (2+C))
    (fun s hs => hd.drift_spin hs (hd.Drad hs hn)) ht
  rw [zero_D, J_zero, mul_zero, sub_zero] at h
  rw [dotProduct_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL hd.pos.le)
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    rarith [abs_le.mp (hd.replace_spin t (hd.Drad ht hn)), abs_le.mp h,
      abs_le.mp (hd.replace_spin 0 hn), hd.J_le ht, hd.Cpos * hd.J_le ht]

end Setup
end

/-!
## Scalar time tests along causal paths
-/

section

open Real (exp)

variable {d : Backdrop} {z v : V 4} {F : V 4 → ℝ}

lemma Step.tan (s : Step d z v) : HasTan z v (· 0) 1 := by
  rw [← s.unit]
  exact (HasTan.id ..).eval 0

lemma Step.comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} (s : Step d z v) (hf : HasDerivAt f f' (z 0)) :
    HasTan z v (fun z => f (z 0)) f' :=
  s.tan.comp ⟨hf.differentiableAt, hf.deriv⟩

lemma weighted {W : V 4 → ℝ} {F' W' : ℝ}
    (hW : HasTan z v W W') (hF : HasTan z v F F') :
    HasTan z v (fun z => exp (W z) * F z) (exp (W z) * (W' * F z + F')) := by
  rw [mul_add, ← mul_assoc]
  exact hW.exp.mul hF

variable {P Q : V 4} {S : Set (V 4)}

lemma restrict {T : Set (V 4)} (h : d.cyl.lor.Causal S P Q)
    (hT : ∀ z, d.cyl.lor.Causal S P z → d.cyl.lor.Causal S z Q → z ∈ T) :
    d.cyl.lor.Causal T P Q := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := h
  exact ⟨p, hp, (fun t ht => hT _
    (hp.causal_of_le m ht.1 (Icc_subset_Icc le_rfl ht.2))
    (hp.causal_of_le m ht.2 (Icc_subset_Icc ht.1 le_rfl))), rfl, rfl⟩

namespace Setup
variable {C : ℝ} (hd : Setup d C)
include hd

private lemma test (hz : z ∈ screen) (cf : ContDiffAt ℝ 1 F z)
    (hf : ∀ {v}, Step d z v → 0 ≤ fderiv ℝ F z v) :
    d.cyl.lor.WTimeAt F z := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr cf, fun v hv => ?_⟩
  rw [jac_mulVec (flat 4) line]
  change 0 ≤ fderiv ℝ F z v
  obtain rfl|hne := eq_or_ne v 0
  · rw [map_zero]
  have pos := (hd.sliced hz).causal_pos hv hne
  have step : Step d z ((v 0)⁻¹ • v) :=
    ⟨hz, Cone.causal.smul hv (inv_pos.mpr pos).le, inv_mul_cancel₀ pos.ne'⟩
  have h := hf step
  rw [map_smul, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr pos)

lemma time_le (h : d.cyl.Causal P Q) : P 0 ≤ Q 0 :=
  Lor.Causal.test_le (M := flat 4) (f := (· 0)) h fun _ hz =>
    hd.test hz (contDiffAt_apply ..) (fun s => zero_le_one.trans s.tan.eq.ge)

/-- Scalar comparison with integrating factor depending on time. -/
lemma gronwall {w w' : ℝ → ℝ}
    (h : d.cyl.lor.Causal S P Q) (hs : S ⊆ screen)
    (cw : ContDiff ℝ 1 w) (dw : ∀ t, HasDerivAt w (w' t) t)
    (cf : ∀ z ∈ S, ContDiffAt ℝ 1 F z)
    (hf : ∀ z ∈ S, ∀ {v}, Step d z v → fderiv ℝ F z v ≤ w' (z 0) * F z) :
    F Q ≤ exp (w (Q 0) - w (P 0)) * F P := by
  have ht : -(exp (-w (P 0)) * F P) ≤ -(exp (-w (Q 0)) * F Q) := by
    apply Lor.Causal.test_le (M := flat 4) (f := fun z => -(exp (-w (z 0)) * F z)) h
    intro z hz
    refine hd.test (hs hz)
      (((cw.contDiffAt.comp z (contDiffAt_apply ..)).neg.exp.mul (cf z hz)).neg) ?_
    intro v s
    rw [(weighted (s.comp (dw _)).neg
      (HasTan.of_diff ((cf z hz).differentiableAt one_ne_zero))).neg.eq]
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by rarith [hf z hz s])
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-w (Q 0)))
  rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_add_cancel_left]
  exact neg_le_neg_iff.mp ht

end Setup
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
