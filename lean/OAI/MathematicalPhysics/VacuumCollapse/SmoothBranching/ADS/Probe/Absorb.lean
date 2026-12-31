module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Cycle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.ProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Raw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Gauge absorption

Let h be a high free wave. For a low wave the resonant source paired
against another high wave includes the effect of a low-low backreaction p
on h. Given an affine-periodic gauge, *subtract its strain* from p in
that interaction term. This changes the resonance by an exact energy
factor via a Ward identity — the cost of the jump in the gauge.

Here we prove this exact identity. We also give some wall estimates
for the wave and interaction legs. See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open RSec Ward Cal Filter Ext Matrix Set
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Jet bounds for normal legs -/

lemma finite_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

section
variable [Collar.Theory] {x : V 4}

private lemma order_jet {f : V 4 → ℂ} (hx : defZ x = 0) {k : ℕ}
    (hf : FG.Order (k+1) f x) : jnorm k f x ≤ 0 := by
  induction k generalizing f with
  | zero => rw [jnorm_zero, hf.eq_zero hx (by decide), norm_zero]
  | succ k ih =>
    refine (jnorm_succ_le_of_pd fun i =>
      ((hf.diff i).nice.smoothNear.contDiffAt.of_le (finite_le _))).trans (max_le ?_ ?_)
    · rw [hf.eq_zero hx (by omega), norm_zero]
    · exact Finset.sum_nonpos fun i _ => ih (hf.diff i)

private lemma order_leg {h} (hh : Ward.Normal h) (hx : x ∈ tube) : FG.OrderM 3 h x := by
  have q : FG.Here (x 0) (sp x) (FG.Quiet h) :=
    .of_forall fun t w hw => hh.quiet (t, ⟨w,hw⟩)
  rw [← tx_sp x]
  exact q.order_quiet (show niceM h (tx (x 0) (sp x)) from (tx_sp x).symm ▸ hh.nice x hx)

lemma wall_zero {h} (hh : Ward.Normal h) (hx : defZ x = 0) : jnorm 2 h x ≤ 0 := by
  have hx' := defZ_nonneg.mp hx.ge
  have a : ContDiffAt ℝ ((2:ℕ):ℕ∞ω) (fun y i j => h y i j) x :=
    (hh.smooth x hx').of_le (finite_le _)
  exact (jnorm_pi_le_iff a le_rfl).mpr fun i =>
    (jnorm_pi_le_iff (contDiffAt_pi.mp a i) le_rfl).mpr fun j =>
      order_jet hx (order_leg hh hx' i j)
end

private lemma polar (v : V 3) : ∃ w, rad w = 1 ∧ rad v • w = v := by
  by_cases hv : v = 0
  · refine ⟨Pi.single 0 1, rad_eq_one.mpr (by simp), by simp [hv]⟩
  · have hv' := rad_pos_iff.mpr hv
    refine ⟨(rad v)⁻¹ • v, ?_, smul_inv_smul₀ hv'.ne' v⟩
    rw [rad_smul, abs_of_pos (inv_pos.mpr hv'), inv_mul_cancel₀ hv'.ne']

private lemma near_wall {x} (hx : x ∈ tube) : ∃ y, defZ y = 0 ∧ ‖x - y‖ ≤ defZ x := by
  obtain ⟨w,hw,h⟩ := polar (sp x)
  have hr := mem_disk.mp (mem_tube.mp hx)
  refine ⟨tx (x 0) w, defZ_zero.mpr (by rwa [sp_tx]), ?_⟩
  nth_rw 1 [← tx_sp x]
  rw [← tx_sub, sub_self, norm_tx, norm_zero, max_eq_right (norm_nonneg _), norm_sub_rev]
  refine (norm_le_rad _).trans ?_
  rw [show w - sp x = (1 - rad (sp x)) • w by rw [sub_smul, one_smul, h],
    rad_smul, abs_of_nonneg (sub_nonneg.mpr hr), hw, mul_one,
    defZ, sph.factor, ← rad_sq, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (rad_nonneg (sp x)) (sq_nonneg (1 - rad (sp x)))]

lemma cv_tube : Convex ℝ tube :=
  convex_disk.linear_preimage (spCLM 3).toLinearMap

lemma z_le_one (x) : defZ x ≤ 1 := by
  rw [defZ, sph.factor, ← rad_sq, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (rad (sp x))]

lemma leg_wall [Collar.Theory] {h} (hh : Ward.Normal h) {x} (hx : x ∈ tube) {i k : ℕ}
    (hi : i ≤ k) (hk : k ≤ 3) :
    jnorm i h x ≤ TNorm k h * defZ x ^ (k-i) := by
  obtain ⟨y,hy,hxy⟩ := near_wall hx
  let s := tube ∩ Metric.closedBall y (defZ x)
  have cs : Convex ℝ s := cv_tube.inter (convex_closedBall ..)
  have hz := defZ_nonneg.mpr hx
  have ys : y ∈ s := ⟨defZ_nonneg.mp hy.ge, Metric.mem_closedBall_self hz⟩
  suffices ∀ p ∈ s, jnorm i h p ≤ TNorm k h * defZ x ^ (k-i) from
    this x ⟨hx, (dist_eq_norm x y).trans_le hxy⟩
  induction hi using Nat.decreasingInduction with
  | self => simpa using fun p (hp : p ∈ s) => hh.toTLocal.jnorm_le_TNorm k p hp.1
  | @of_succ i hi ih =>
    refine fun p hp => jnorm_le_iff.mpr fun j hj => ?_
    have hd (p) (hp : p ∈ s) : DifferentiableAt ℝ (iteratedFDeriv ℝ j h) p :=
      (hh.smooth p hp.1).differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))
    have he := cs.norm_image_sub_le_of_norm_fderiv_le hd
      (fun p hp => norm_fderiv_iteratedFDeriv.trans_le
        (jnorm_le_iff.mp (ih p hp) _ (Nat.succ_le_succ hj))) ys hp
    have e0 := jnorm_le_iff.mp (wall_zero hh hy) j (by omega)
    rw [norm_le_zero_iff.mp e0, sub_zero, ← dist_eq_norm] at he
    rw [show k - i = k - (i+1) + 1 by omega, pow_succ, ← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hp.2
      (mul_nonneg (TNorm_nonneg ..) (pow_nonneg hz _)))

/-! ## Infinitesimal motion -/

namespace Gauge

variable (g : Gauge)

def liftX (x : V 4) (i : Fin 4) : ℂ := g.X x i

def liftLoss (x : V 4) : ℂ := g.loss x

def push (h : TDisk) : TDisk := WAction.wLie .ric g.liftX g.liftLoss h

namespace Good

variable {g} (hg : g.Good)
include hg

private lemma snX (x) : SmoothNear g.X x := .of_contDiff hg.cd_X

private lemma niceX (x) : niceV g.liftX x :=
  fun i => nice_map (E := ℂ) (SmoothNear.pi.mp (hg.snX x) i)

private lemma niceL (x) : nice g.liftLoss x :=
  nice_map (E := ℂ) (SmoothNear.of_contDiff hg.cd_loss)

lemma push_sym {h x} (hh : WAction.SymAt h x) : WAction.SymAt (g.push h) x :=
  hh.wLie .ric (hg.niceX _) (hg.niceL _)

open Ext.EE.Spot

private lemma dvX (x i j) : dv g.liftX x i j = (pd i g.X x j : ℂ) := by
  rw [pd, (hg.snX x).fderiv_pi]
  exact D_map (E := ℂ) (SmoothNear.pi.mp (hg.snX x) j) i

private lemma push_apply (h : TDisk) (x i j) :
    g.push h x i j =
      (∑ k, (g.X x k : ℂ) * dm h x k i j) +
      (∑ k, (pd i g.X x k : ℂ) * h x k j) +
      (∑ k, (pd j g.X x k : ℂ) * h x i k) -
      2 * (g.loss x : ℂ) * h x i j := by
  simp only [push, WAction.wLie, lieCov, EE.lieCov, Matrix.sub_apply, Matrix.of_apply,
    Finset.sum_add_distrib, hg.dvX]
  rfl

omit hg in
private lemma base (x i j) : baseB x i j = (bg x i j : ℂ) := rfl

lemma push_base (x) : g.push baseB x = (g.strain x).map Complex.ofReal := by
  ext i j
  have hb : SmoothNear bg x := .of_contDiff (contDiff_bg ∞)
  have dm' (k) : dm baseB x k i j = ((D k (fun x => bg x i j) x : ℝ) : ℂ) :=
    D_map (f := fun y => bg y i j) (x := x) (E := ℂ) (SmoothNear.matrix.mp hb i j) k
  have hs : (bg x).IsSymm := Matrix.isSymm_diagonal _
  simp only [hg.push_apply, dm', base, hg.pd_X, strain, map_apply, Matrix.sub_apply,
    Matrix.add_apply, transpose_apply, Matrix.mul_apply, Matrix.smul_apply, ← g.drift_bg,
    hb.fderiv_matrix, fderiv_eq_sum_D (fun x => bg x i j), smul_eq_mul]
  push_cast
  simp only [hs.apply j, mul_comm]

omit hg in
private lemma absorb (x) : g.liftX x ⬝ᵥ WAction.dz ℂ defZ x = defZ x • g.liftLoss x := by
  have hd (k) : WAction.dz ℂ defZ x k = ((D k defZ x : ℝ) : ℂ) :=
    D_map (E := ℂ) (SmoothNear.of_contDiff cd_z) k
  have e := congrArg Complex.ofReal (g.drift x)
  rw [fderiv_eq_sum_D] at e
  simp only [smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul] at e
  simp only [dotProduct, hd, liftX, liftLoss, e, Complex.real_smul]

section
variable {h} (hh : Ward.Normal h) {x : V 4} (hx : x ∈ tube)
include hh

lemma push_wall [Collar.Theory] (hz : defZ x = 0) : g.push h x = 0 := by
  have ho := order_leg hh (defZ_nonneg.mp hz.ge)
  ext i j
  have he (k) : dm h x k i j = 0 :=
    ((ho i j).diff k).eq_zero hz (by decide)
  simp [hg.push_apply, he, ho.eq_zero hz (by decide)]

private abbrev epoch : V 4 := tx (2*π) 0

omit hg in
private lemma period : EqOn (fun y => h (y + epoch)) h tube := by
  simpa only [shiftT_eq] using hh.per

omit hg in
include hx in
private lemma period_d (k i j) : dm h (x + epoch) k i j = dm h x k i j := by
  let f (y) := h y i j
  have he : EqOn (fun y => f (y + epoch)) f tube :=
    fun _ hy => congrArg (fun a => a i j) (period hh hy)
  have hd (y) (hy : y ∈ tube) : DifferentiableAt ℝ f y :=
    ((hh.nice y hy) i j).smoothNear.differentiableAt
  have hx' : x + epoch ∈ tube := by simpa only [mem_tube, sp_add, epoch, sp_tx, add_zero] using hx
  have hd' : DifferentiableAt ℝ (fun y => f (y + epoch)) x :=
    (hd _ hx').comp x (differentiableAt_id.add_const _)
  have hu := tube_uniqueDiffOn x hx
  change D k f _ = D k f x
  rw [D_real, D_real, ← fderiv_comp_add_right, ← fderivWithin_eq_fderiv hu hd',
    fderivWithin_congr he (he hx), fderivWithin_eq_fderiv hu (hd x hx)]

lemma period_push : EqOn (shiftT (2*π) (g.push h)) (g.push h + (g.jump : ℂ) • dt h) tube := by
  rw [shiftT_eq]
  intro x hx
  ext i j
  have ep : h (x + tx (2*π) 0) = h x := period hh hx
  have ed (k) : dm h (x + tx (2*π) 0) k i j = dm h x k i j :=
    period_d hh hx k i j
  have dt' : dt h x i j = dm h x 0 i j := rfl
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, hg.push_apply,
    ep, ed, hg.shift_X, hg.shift_loss, hg.shift_pd_X, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib, dt']
  simp [tau, Pi.single_apply, apply_ite Complex.ofReal]
  abel

end

omit hg in
lemma leg_sym {h} (hh : Ward.Normal h) {x} (hx : x ∈ tube) : WAction.SymAt h x :=
  ⟨hh.nice _ hx, hh.symm_near _ hx⟩

omit hg in
lemma volB_eq : volB = FG.baseVol ℂ := by
  funext x
  rw [FG.baseVol, map_pow]; rfl

omit hg in
private lemma free_push {h} (hh : OpenLeg h) {x} (hx : 0 < defZ x) :
    WAction.wLie .den g.liftX g.liftLoss (L h) x = 0 := by
  have he : L h =ᶠ[𝓝 x] 0 :=
    (cd_z.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => hh.free _ hy
  have hd (k i j) : dm (L h) x k i j = 0 := by
    have e : (fun y => L h y i j) =ᶠ[𝓝 x] 0 := he.mono fun y hy => by simp [hy]
    rw [dm, of_apply, D_real, e.fderiv_eq, fderiv_zero]; rfl
  simp only [WAction.wLie, lieDen, EE.lieDen, hh.free x hx]
  ext; simp [hd]

variable [Collar.Theory]

lemma nice_push_base (x) : niceM (g.push baseB) x :=
  (hg.push_sym (WAction.SymAt.of_metric FG.metric_base)).nice

variable [FG.Theory] [WAction.Theory]

lemma cancel {h} (hh : OpenLeg h) {x} (hx : 0 < defZ x) :
    Ward.M (g.push baseB) h x = -(L (g.push h) x) := by
  have hv : IsVolumeAt baseB volB x := by rw [volB_eq]; exact FG.Theory.volume_base x
  have hz : nice defZ x := SmoothNear.of_contDiff cd_z
  have hi : WAction.Interior defZ baseB x :=
    WAction.Theory.interior (Fintype.card_fin _) hz FG.metric_base hx.ne'
  have hm := hi.motion hv (hg.niceX _) (hg.niceL _) (.of_forall absorb)
  have hs := leg_sym hh.toNormal (defZ_nonneg.mp hx.le)
  exact eq_neg_of_add_eq_zero_left ((hm.lie_dT .den hs).symm.trans (free_push hh hx))

end Good
end Gauge

/-! ## Flux cancellation -/

open MeasureTheory

lemma slab_meas : MeasurableSet Dia.slab :=
  (measurableSet_Ioc.preimage (continuous_apply _).measurable).inter
    (isOpen_lt continuous_const cd_z.continuous).measurableSet

lemma slab_box : Dia.slab ⊆ box :=
  fun _ hx => ⟨defZ_nonneg.mp hx.2.le, hx.1.1.le, hx.1.2⟩

section

variable [Collar.Theory] [FG.Theory] [WAction.Theory] {g : Gauge} (hg : g.Good)

include hg

private lemma absorb_obs {p b} (hp : Ward.Normal p) (hb : OpenLeg b) (h q) {x}
    (hx : x ∈ Dia.slab) :
    obstruction h h b (p - g.push baseB) q q x =
    obstruction h h b p q q x + L (g.push b) x := by
  have he : Ward.M (p - g.push baseB) b x = Ward.M p b x - Ward.M (g.push baseB) b x :=
    (WAction.d2S_slot1 Collar.z volB baseB x b).sub (hp.nice x (slab_box hx).1) (hg.nice_push_base x)
  simp only [obstruction, Pi.add_apply, he, hg.cancel hb hx.2]
  abel

lemma absorb_flux [SecNorm] {μ} (hf : ProbeFlux μ) {x y y' a b c p q}
    (ha : Note x a) (hb : Note y b) (hc : Note y' c) :
    let h := a + dag a
    PairLeg h h p → PairLeg h b q →
    tally h h b (dag c) (p - g.push baseB) q q =
      8 * μ * actualB y x y' x + g.jump * μ * ip2 y' (Grav.energy y) := by
  intro h hp hq
  obtain ⟨hi, he⟩ := hf.tally_low ha hb hc hp hq
  have hb' := hb.toOpenLeg.toNormal
  have hs (x) (hx : x ∈ tube) := hg.push_sym (Gauge.Good.leg_sym hb' hx)
  obtain ⟨hj, hj'⟩ := hf.probe_time hb hc (fun x hx => (hs x hx).nice)
      (fun x hx => (hs x hx).symm) (hg.period_push hb') (fun _ => hg.push_wall hb')
  rw [← he, ← hj', tally, tally, ← integral_add hi hj]
  refine setIntegral_congr_fun slab_meas fun x hx => ?_
  rw [vote, absorb_obs hg hp.toNormal hb.toOpenLeg _ _ hx, EE.pair_add, smul_add]
  rfl

end

/-! ## Operator costs

The compact action uses two derivatives, with a factor of depth per
derivative. Here are the corresponding weighted-jet bounds for its
mixed variations. We also need a sharper variant using that two
derivatives in the second input can see only order zero in the first.
-/

def tip (h : TDisk) (x : V 4) : ℝ := max ‖h x‖ (defZ x * jnorm 1 h x)

def fee (h : TDisk) (x : V 4) : ℝ := max (tip h x) (defZ x ^ 2 * jnorm 2 h x)

section
variable {h : TDisk} {x : V 4}

lemma le_tip : ‖h x‖ ≤ tip h x := le_max_left ..
lemma le_fee : ‖h x‖ ≤ fee h x := le_tip.trans (le_max_left ..)
lemma tip_nonneg : 0 ≤ tip h x := (norm_nonneg _).trans le_tip
lemma fee_nonneg : 0 ≤ fee h x := (norm_nonneg _).trans le_fee

lemma fee_jnorm (hx : x ∈ tube) : fee h x ≤ jnorm 2 h x := by
  have h1 := mul_le_of_le_one_left (jnorm_nonneg 1 h x) (z_le_one x)
  have hz := pow_le_one₀ (defZ_nonneg.mpr hx) (z_le_one x) (n := 2)
  exact max_le (max_le (norm_le_jnorm ..) (h1.trans (jnorm_mono (by decide))))
    (mul_le_of_le_one_left (jnorm_nonneg ..) hz)

lemma fee_congr {f} (e : h =ᶠ[𝓝 x] f) : fee h x = fee f x := by
  simp only [fee, tip, e.self_of_nhds, jnorm_congr e]

variable [Collar.Theory] {k : ℕ} (hh : Ward.Normal h) (hx : x ∈ tube)
include hh hx

private lemma leg_weight (hk : k ≤ 3) (i) (hi : i ≤ k) :
    defZ x ^ i * jnorm i h x ≤ defZ x ^ k * TNorm k h := by
  refine (mul_le_mul_of_nonneg_left (leg_wall hh hx hi hk)
    (pow_nonneg (defZ_nonneg.mpr hx) i)).trans ?_
  rw [mul_comm (TNorm k h), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

lemma tip_wall (hk : k ≤ 3) (hk' : 1 ≤ k) :
    tip h x ≤ defZ x ^ k * TNorm k h :=
  max_le (by simpa only [pow_zero, one_mul, jnorm_zero] using leg_weight hh hx hk 0 (by omega))
    (by simpa only [pow_one] using leg_weight hh hx hk 1 hk')

lemma fee_wall (hk : k ≤ 3) (hk' : 2 ≤ k) :
    fee h x ≤ defZ x ^ k * TNorm k h :=
  max_le (tip_wall hh hx hk (by omega)) (leg_weight hh hx hk _ hk')

end

section
open Ext.EE.Spot WAction

variable {x : V 4} {h : TDisk}

private lemma dcost (hh : niceM h x) (a b) {n : ℕ} :
    jnorm n (fun y => h y a b) x ≤ jnorm n h x := by
  have ha : ContDiffAt ℝ n (fun y i j => h y i j) x :=
    (SmoothNear.matrix.mpr hh).contDiffAt.of_le (finite_le _)
  exact (jnorm_pi_le_iff (contDiffAt_pi.mp ha a) (jnorm_nonneg ..)).mp
    ((jnorm_pi_le_iff ha (jnorm_nonneg ..)).mp le_rfl a) b

private lemma Dcost {f : V 4 → ℂ} (hf : nice f x) (n : ℕ) (i) :
    jnorm n (D i f) x ≤ jnorm (n+1) f x :=
  jnorm_pd (hf.smoothNear.contDiffAt.of_le (by simp)) i

private lemma Dcost0 {f : V 4 → ℂ} (hf : nice f x) (i) :
    ‖D i f x‖ ≤ jnorm 1 f x := by simpa only [jnorm_zero] using Dcost hf 0 i

private lemma dfee (hh : niceM h x) (hz : 0 ≤ defZ x) (i) :
    ‖(defZ x : ℂ) • dm h x i‖ ≤ tip h x := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hz]
  refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ hz)
  exact (Matrix.norm_le_iff (jnorm_nonneg ..)).mpr fun a b =>
    (Dcost0 (hh a b) i).trans (dcost hh a b)

private lemma ddfee (hh : niceM h x) (hz : 0 ≤ defZ x) (i j) :
    ‖(defZ x : ℂ)^2 • ddm h x i j‖ ≤ fee h x := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz]
  refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (Matrix.norm_le_iff (jnorm_nonneg ..)).mpr fun a b =>
    (Dcost0 ((hh a b).diff j) i).trans ((Dcost (hh a b) 1 j).trans (dcost hh a b))

private structure ZPay (x : V 4) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  d (i) : ‖dz ℂ defZ x i‖ ≤ B
  dd (i j) : ‖ddz ℂ defZ x i j‖ ≤ B

private lemma zpay : ∃ B, ∀ x ∈ box, ZPay x B := by
  let f (x) := (dz ℂ defZ x, ddz ℂ defZ x)
  have hc : ContinuousOn f box := by
    intro x _
    have h : nice defZ x := SmoothNear.of_contDiff cd_z
    exact ((SmoothNear.pi.mpr (nice_dz (E := ℂ) h)).continuousAt.prodMk
      (SmoothNear.matrix.mpr (nice_ddz (E := ℂ) h)).continuousAt).continuousWithinAt
  obtain ⟨B,h⟩ := compact_box.exists_bound_of_continuousOn hc
  refine ⟨B, fun x hx => ?_⟩
  have hb := h x hx
  have hp := (norm_nonneg _).trans hb
  rw [Prod.norm_def, max_le_iff] at hb
  exact ⟨hp, (pi_norm_le_iff_of_nonneg hp).mp hb.1, (Matrix.norm_le_iff hp).mp hb.2⟩

private lemma sm (c : ℂ) (v : CM 4) {a b : ℝ} (hc : ‖c‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖c • v‖ ≤ a * b :=
  (norm_smul ..).trans_le (mul_le_mul hc hv (norm_nonneg _) ((norm_nonneg _).trans hc))

variable {B : ℝ}

private lemma tip_jet (hh : niceM h x) (hz : 0 ≤ defZ x) (hb : ZPay x B) :
    ‖(wjet defZ h x).2.1‖ ≤ (1 + 2 * B) * tip h x := by
  have hp := hb.nonneg
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) tip_nonneg)).mpr fun i => ?_
  simp only [wjet, Raw.weight, jet]
  rw [mul_smul, add_mul, one_mul, mul_assoc]
  exact norm_sub_le_of_le (dfee hh hz i) (sm _ _ (by norm_num) (sm _ _ (hb.d _) le_tip))

private def jetCost (B : ℝ) : ℝ := 1 + 2 * (B+B+B) + 6 * B * B

private lemma body_jet (hh : niceM h x) (hz : 0 ≤ defZ x) (hb : ZPay x B) :
    ‖(wjet defZ h x).2.2‖ ≤ jetCost B * fee h x := by
  have hp := hb.nonneg
  have p : 0 ≤ jetCost B * fee h x := mul_nonneg (by unfold jetCost; positivity) fee_nonneg
  have hw (i) := (dfee hh hz i).trans (show tip h x ≤ fee h x from le_max_left ..)
  have hm : ‖(defZ x : ℂ) • h x‖ ≤ fee h x := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (z_le_one x)).trans le_fee
  refine (pi_norm_le_iff_of_nonneg p).mpr fun i => (pi_norm_le_iff_of_nonneg p).mpr fun j => ?_
  simp only [wjet, Raw.weight, jet, jetCost, add_mul, mul_assoc, one_mul, mul_smul]
  refine norm_add_le_of_le (norm_sub_le_of_le (ddfee hh hz i j) (sm _ _ (by norm_num) ?_))
    (sm _ _ (by norm_num) (sm _ _ (hb.d _) (sm _ _ (hb.d _) le_fee)))
  rw [smul_add, smul_add]
  refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_ <;> rw [smul_comm]
  · exact sm _ _ (hb.dd _ _) hm
  · exact sm _ _ (hb.d _) (hw _)
  · exact sm _ _ (hb.d _) (hw _)

private abbrev Weft := Raw.MJ (Fin 4) ℂ

private def clip (u : Weft) : Weft := (u.1, u.2.1, 0)
private def head (u : Weft) : Weft := (u.1, 0, 0)

private lemma jet_cost : ∃ C, ∀ x ∈ box, ∀ h : TDisk, niceM h x →
    ‖wjet defZ h x‖ ≤ C * fee h x ∧ ‖clip (wjet defZ h x)‖ ≤ C * tip h x := by
  obtain ⟨B,hB⟩ := zpay
  refine ⟨jetCost B, fun x hx h hh => ?_⟩
  have hb := hB x hx
  have hz := defZ_nonneg.mpr hx.1
  have hb₀ := hb.nonneg
  have hm : 1 ≤ 1 + 2 * B := le_add_of_nonneg_right (by positivity)
  have hm' : 1 + 2 * B ≤ jetCost B := by unfold jetCost; nlinarith only [hb₀]
  have hp : 0 ≤ jetCost B := zero_le_one.trans (hm.trans hm')
  have h1 : ‖(wjet defZ h x).1‖ ≤ jetCost B * tip h x :=
    le_tip.trans (le_mul_of_one_le_left tip_nonneg (hm.trans hm'))
  have h2 := (tip_jet hh hz hb).trans (mul_le_mul_of_nonneg_right hm' tip_nonneg)
  have h3 : jetCost B * tip h x ≤ jetCost B * fee h x :=
    mul_le_mul_of_nonneg_left (le_max_left ..) hp
  constructor
  · exact max_le (h1.trans h3) (max_le (h2.trans h3) (body_jet hh hz hb))
  · rw [clip, Prod.norm_mk, Prod.norm_mk, norm_zero]
    exact max_le h1 (max_le h2 (mul_nonneg hp tip_nonneg))

end

open Ultra

/-! ### On ultrapowers

We seek pointwise bounds up to ordinary constants; using ultrapowers
lets us use such estimates even at points approaching the wall at an
uncontrolled rate. -/

section
variable {E : Type} [NormedAddCommGroup E] {C : Hy ℝ} {x y : Hy E}

lemma norm_cost (h : Ev (‖x‖ ≤ C)) : ‖x‖ ≲ C :=
  .of_le (.of_forall (norm_nonneg _)) h

lemma add_cost (h : ‖x‖ ≲ C) (g : ‖y‖ ≲ C) : ‖x + y‖ ≲ C :=
  (norm_cost (.of_forall (norm_add_le ..))).trans (h.add g)

lemma sub_cost (h : ‖x‖ ≲ C) (g : ‖y‖ ≲ C) : ‖x - y‖ ≲ C :=
  (norm_cost (.of_forall (norm_sub_le ..))).trans (h.add g)

variable [NormedSpace ℂ E]

private lemma factor (v : E) : ∃ u, (‖v‖ : ℂ) • u = v ∧ u ∈ Metric.closedBall 0 1 := by
  refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_⟩
  by_cases h : v = 0
  · simp [h]
  · have hv := (norm_pos_iff.mpr h).ne'
    rw [smul_inv_smul₀ (by exact_mod_cast hv), Metric.mem_closedBall, dist_zero_right, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv]
    exact ⟨rfl, le_rfl⟩

end

section
open WAction

private lemma jet_cost_u {x : Hy (V 4)} (hx : Ev (x ∈ box)) {h : Hy TDisk}
    (hh : Ev (niceM h x)) :
    ‖wjet defZ h x‖ ≲ fee h x ∧ ‖clip (wjet defZ h x)‖ ≲ tip h x := by
  obtain ⟨C,hC⟩ := jet_cost
  have e := (hx.and hh).mono fun ⟨hx,hh⟩ => hC _ hx _ hh
  exact ⟨(norm_cost e.left).trans (.const_mul C .rfl), (norm_cost e.right).trans (.const_mul C .rfl)⟩

private lemma mix (s : Raw.State (Fin 4) ℂ) (u v : Weft) :
    Raw.d2T .den s u v = Raw.d2T .den s (head u) v + Raw.d2T .den s (u - head u) (clip v) := by
  have h := Raw.d2T_overweight .den s (h := u - head u) (k := v - clip v)
    (sub_self _) (sub_self _) (sub_self _)
  rw [(Raw.d2T_linear2 .den s (u - head u)).map_sub, sub_eq_zero, (Raw.d2T_linear1 .den s v).map_sub] at h
  exact (eq_add_of_sub_eq' h)

private abbrev floorData := data defZ volB baseB

variable [Collar.Theory] [FG.Theory]

private lemma cont_floor : Continuous floorData := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hv : nice volB x := by rw [Gauge.Good.volB_eq]; exact (FG.Theory.volume_base x).nice
  have hg : EE.Spot.IsMetricAt baseB x := FG.metric_base
  have h : Raw.NiceState floorData x :=
    nice_data (SmoothNear.of_contDiff cd_z) hv hg.nice hg.det_ne
  have cp {E F : Type} [TopologicalSpace E] [TopologicalSpace F] (f : V 4 → E × F) :
      ContinuousAt f x ↔ ContinuousAt (fun y => (f y).1) x ∧ ContinuousAt (fun y => (f y).2) x :=
    ⟨fun h => ⟨h.fst,h.snd⟩, fun h => h.1.prodMk_nhds h.2⟩
  have cm {f : V 4 → CM 4} (hf : niceM f x) : ContinuousAt f x :=
    (SmoothNear.matrix.mpr hf).continuousAt
  simp only [cp, continuousAt_pi]
  exact ⟨⟨cm h.1.1, fun a => cm (h.1.2 a), fun a b => cm (h.1.3 a b)⟩,
    cm h.2, SmoothNear.continuousAt h.3⟩

private lemma raw2 {x : Hy (V 4)} (hx : Ev (x ∈ box)) (u v : Hy Weft) :
    ‖Raw.d2T .den (floorData x) u v‖ ≲ ‖u‖ * ‖v‖ := by
  have hs := isCompact_closedBall (0 : Weft) 1
  have hc : Continuous (fun p : V 4 × Weft × Weft => Raw.d2T .den (floorData p.1) p.2.1 p.2.2) :=
    Raw.continuous_d2T .den (cont_floor.comp continuous_fst) continuous_snd.fst continuous_snd.snd
  obtain ⟨C,h⟩ := (compact_box.prod (hs.prod hs)).exists_bound_of_continuousOn hc.continuousOn
  refine (norm_cost ?_).trans (.const_mul C .rfl)
  filter_upwards [hx] with i hx
  obtain ⟨a,e,ha⟩ := factor u
  obtain ⟨b,d,hb⟩ := factor v
  conv_lhs => rw [← e, ← d, (Raw.d2T_linear1 ..).map_smul, (Raw.d2T_linear2 ..).map_smul]
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [mul_comm C, mul_assoc]
  gcongr
  exact h (x,a,b) ⟨hx,ha,hb⟩

private lemma raw3 {x : Hy (V 4)} (hx : Ev (x ∈ box)) (u v w : Hy Weft) :
    ‖Raw.d3T .den (floorData x) u v w‖ ≲ ‖u‖ * (‖v‖ * ‖w‖) := by
  have hs := isCompact_closedBall (0 : Weft) 1
  have hc : Continuous (fun p : V 4 × Weft × Weft × Weft =>
      Raw.d3T .den (floorData p.1) p.2.1 p.2.2.1 p.2.2.2) :=
    Raw.continuous_d3T .den (cont_floor.comp continuous_fst)
      continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
  obtain ⟨C,h⟩ := (compact_box.prod (hs.prod (hs.prod hs))).exists_bound_of_continuousOn hc.continuousOn
  refine (norm_cost ?_).trans (.const_mul C .rfl)
  filter_upwards [hx] with i hx
  obtain ⟨a,e,ha⟩ := factor u
  obtain ⟨b,d,hb⟩ := factor v
  obtain ⟨c,f,g⟩ := factor w
  conv_lhs =>
    rw [← e, ← d, ← f, (Raw.d3T_linear1 ..).map_smul, (Raw.d3T_linear2 ..).map_smul,
      (Raw.d3T_linear3 ..).map_smul]
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [mul_comm C, mul_assoc, mul_assoc]
  gcongr
  exact h (x,a,b,c) ⟨hx,ha,hb,g⟩

variable {x : Hy (V 4)} (hx : Ev (x ∈ box)) {h k l : Hy TDisk}
  (hh : Ev (niceM h x)) (hk : Ev (niceM k x))
include hx hh hk

lemma m_cost : ‖Ward.M h k x‖ ≲ fee h x * fee k x :=
  (raw2 hx _ _).trans ((jet_cost_u hx hh).1.mul (jet_cost_u hx hk).1)

lemma n_cost (hl : Ev (niceM l x)) :
    ‖Ward.N h k l x‖ ≲ fee h x * (fee k x * fee l x) :=
  (raw3 hx _ _ _).trans
    ((jet_cost_u hx hh).1.mul ((jet_cost_u hx hk).1.mul (jet_cost_u hx hl).1))

lemma m_split {C : Hy ℝ} (h2 : ‖h x‖ * fee k x ≲ C) (h1 : fee h x * tip k x ≲ C) :
    ‖Ward.M h k x‖ ≲ C := by
  have a : ‖head (wjet defZ h x)‖ ≲ ‖h x‖ := norm_cost (.of_forall (by
    intro
    simp only [head, Prod.norm_mk, norm_zero, max_self, max_le_iff]
    exact ⟨le_rfl,norm_nonneg _⟩))
  have b := sub_cost (jet_cost_u hx hh).1 (a.trans (norm_cost (.of_forall le_fee)))
  have H := add_cost ((raw2 hx _ _).trans ((a.mul (jet_cost_u hx hk).1).trans h2))
    ((raw2 hx _ _).trans ((b.mul (jet_cost_u hx hk).2).trans h1))
  exact H.congr (.of_forall (congrArg norm (mix ..).symm)) (.of_forall rfl)

end

lemma pair_cost (u v : Hy (CM 4)) :
    ‖EE.pair u v‖ ≲ ‖u‖ * ‖v‖ := by
  refine (norm_cost ?_).trans (.const_mul 16 .rfl)
  apply Ev.of_forall
  intro
  calc
    ‖EE.pair u v‖ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ‖u‖ * ‖v‖ :=
      norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
        norm_mul_le_of_le ((Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl i j)
          ((Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl i j)
    _ = _ := by simp; ring

/-! ## Residual near the probe ray -/

local notation "JB" => JetAt Budget.base

lemma standardize {α : Type*} (p : Hy (α → Prop)) (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲ g x) :
    ∃ C : ℝ, 0 ≤ C ∧ Ev (∀ x, p x → f x ≤ C * |g x|) := by
  let q : Hy (ℕ → α → Prop) := fun n x => p x → f x ≤ n * |g x|
  have hm : Ev (∀ x, Monotone fun n => q n x) := .of_forall fun x _ _ hi hq hp =>
    (hq hp).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (abs_nonneg _))
  have hb (x : Hy α) : ∃ n : ℕ, Ev (q n x) := by
    by_cases hx : Ev (p x)
    · obtain ⟨C,-,e⟩ := h x hx
      obtain ⟨n,hn⟩ := exists_nat_ge C
      exact ⟨n, e.mono fun e _ => (le_abs_self _).trans
        (e.trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _)))⟩
    · exact ⟨0, ev_imp.mpr fun h => (hx h).elim⟩
  obtain ⟨n,hn⟩ := uniformize q hm hb
  exact ⟨n, Nat.cast_nonneg _, hn⟩

private lemma cv_box : Convex ℝ box :=
  cv_tube.inter ((convex_Icc ..).linear_preimage (LinearMap.proj 0))

private lemma vary {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → F)}
    {C : Hy ℝ} (hf : ∀ x : Hy (V 4), Ev (x ∈ box) → JB 2 C f x)
    {x y : Hy (V 4)} (hx : Ev (x ∈ box)) (hy : Ev (y ∈ box)) :
    ‖f x - f y‖ ≲ C * ‖x-y‖ := by
  obtain ⟨K,-,h⟩ := standardize (· ∈ box) (jnorm 2 f) (fun _ => C)
    (fun x hx => Budget.bound_base.mp (hf x hx).bound)
  have hd : Ev (∀ p ∈ box, DifferentiableAt ℝ f p) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      (hf p hp).cd.mono fun h => h.differentiableAt (by decide)
  apply Bound.of_at K
  filter_upwards [h,hd,hx,hy] with i h hd hx hy
  rw [abs_norm, abs_mul, abs_norm, ← mul_assoc]
  exact cv_box.norm_image_sub_le_of_norm_fderiv_le hd
    (fun p hp => (norm_le_jnorm 1 _ _).trans (jnorm_fderiv_le.trans (h p hp))) hy hx

def matCL {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    Matrix (Fin 4) (Fin 4) E →L[ℝ] Matrix (Fin 4) (Fin 4) F where
  toFun m := m.map L
  map_add' _ _ := Matrix.ext fun _ _ => map_add L _ _
  map_smul' _ _ := Matrix.ext fun _ _ => map_smul L _ _
  cont := continuous_matrix fun i j => L.continuous.comp (Continuous.matrix_elem continuous_id i j)

def castM : Mat 4 4 →L[ℝ] CM 4 := matCL Complex.ofRealCLM
def realM : CM 4 →L[ℝ] Mat 4 4 := matCL Complex.reCLM
def barM : CM 4 →L[ℝ] CM 4 := matCL Complex.conjCLE.toContinuousLinearMap

lemma recast {p} (he : dag p = p) (x) : castM (ReT p x) = p x := by
  ext i j : 1
  change ((p x i j).re : ℂ) = p x i j
  have hs : star (p x i j) = p x i j := congrArg (fun q => q x i j) he
  exact Complex.conj_eq_iff_re.mp hs

lemma readable {p} (hp : Ward.Normal p) : Readable (ReT p) where
  cd _ hx := realM.contDiff.comp_contDiffAt _ (hp.smooth _ hx)
  symm _ hx := Matrix.IsSymm.ext fun i j => congrArg Complex.re ((hp.symm _ hx).apply i j)
  per _ hx := congrArg realM (by simpa only [shiftT_eq] using hp.per hx)

open Delay (RaysAPI Valid)

def ride (Z : Delay.Tw) (v : ℝ) (p : TDisk) : Gauge :=
  tour Z (v ^ 10) (ReT p)

/-- Low-low metric after subtracting an affine-periodic gauge strain. -/
def residual (Z : Delay.Tw) (v : ℝ) (p : TDisk) : TDisk :=
  p - (ride Z v p).push baseB

lemma ride_good [RaysAPI] {Z v p} (hZ : Valid Z) (hp : Ward.Normal p) :
    (ride Z v p).Good :=
  tour_good hZ (readable hp)

section
variable [RaysAPI] {Z : Delay.Tw} {v : ℝ} {p : TDisk}
    (hZ : Valid Z) (hp : Ward.Normal p)
include hZ hp

private lemma residual_eq (x) :
    residual Z v p x = p x - castM ((tour Z (v^10) (ReT p)).strain x) := by
  rw [residual, Pi.sub_apply, (ride_good hZ hp).push_base]
  rfl

lemma residual_nice [Collar.Theory] {x} (hx : x ∈ tube) :
    niceM (residual Z v p) x :=
  (hp.nice x hx).sub ((ride_good hZ hp).nice_push_base x)

lemma residual_center (he : dag p = p) (t) :
    residual Z v p (center Z t) = (1 - gate Z (v^10) t) • p (center Z t) := by
  rw [residual_eq hZ hp, strain_hit hZ (readable hp), map_smul, recast he, sub_smul, one_smul]

lemma residual_off {x} (hd : v^10 * depth Z (x 0) < 2) : residual Z v p =ᶠ[𝓝 x] p := by
  filter_upwards [strain_off (P := ReT p) hZ hd] with y hy
  rw [residual_eq hZ hp, hy, Pi.zero_apply, map_zero, sub_zero]

end

section
variable {h : Hy TDisk} {x : Hy (V 4)}

lemma leg_jet (hh : Ev (Ward.Normal h)) (hx : Ev (x ∈ box)) (i k : ℕ) (hi : i ≤ k) :
    JB i (TNorm k h) h x :=
  JetAt.of_bound .rfl ((hh.and hx).mono fun ⟨hh,hx⟩ =>
    ⟨(hh.smooth _ hx.1).of_le (finite_le _),
      (jnorm_mono hi).trans (hh.toTLocal.jnorm_le_TNorm k x hx.1)⟩)

lemma fee_rough (hx : Ev (x ∈ box)) : fee h x ≲ jnorm 2 h x :=
  .of_le (.of_forall fee_nonneg) (hx.mono fun hx => fee_jnorm hx.1)

lemma fee_value : ‖h x‖ ≲ fee h x := norm_cost (.of_forall le_fee)

variable [Collar.Theory]

lemma leg_fee (hh : Ev (Ward.Normal h)) (hx : Ev (x ∈ box)) {k : ℕ} (hk : k ≤ 3) (hk' : 2 ≤ k) :
    fee h x ≲ defZ x ^ k * TNorm k h :=
  .of_le (.of_forall fee_nonneg)
    ((hh.and hx).mono fun ⟨hh,hx⟩ => fee_wall hh hx.1 hk hk')

lemma leg_tip (hh : Ev (Ward.Normal h)) (hx : Ev (x ∈ box)) :
    tip h x ≲ defZ x * TNorm 1 h :=
  .of_le (.of_forall tip_nonneg)
    ((hh.and hx).mono fun ⟨hh,hx⟩ => by
      simpa only [pow_one] using tip_wall hh hx.1 (by decide) (le_refl 1))

end

/-- Width containing essentially all of a high packet; v will be
a small power (one thousandth) of the frequency parameter. -/
def narrow (Z : Delay.Tw) (v : ℝ) (x : V 4) : Prop :=
  ‖x - center Z (x 0)‖ ≤ (v^499)⁻¹

structure Rider (Z : Delay.Tw) (v : Hy ℝ) (p : Hy TDisk) : Prop where
  valid : Valid Z
  large : 1 ≺ v
  normal : Ev (Ward.Normal p)
  real : Ev (dag p = p)
  cost : TNorm 3 p ≲ v

namespace Rider
open scoped Ultra.Auction

variable [RaysAPI] {Z : Delay.Tw} {v : Hy ℝ} {p : Hy TDisk} {x : Hy (V 4)}
  (h : Rider Z v p)
include h

lemma good : Ev (ride Z v p).Good := h.normal.mono (ride_good h.valid)

lemma nice [Collar.Theory] (hx : Ev (x ∈ box)) :
    Ev (niceM (residual Z v p) x) :=
  (h.normal.and hx).mono fun ⟨hp,hx⟩ => residual_nice h.valid hp hx.1

private lemma jet (hx : Ev (x ∈ box)) :
    JB 2 (v^71) (residual Z v p) x := by
  have hc := hx.mono fun hx => center_box Z hx.2
  have a : JB 3 v (ReT p) (center Z (x 0)) :=
    ((leg_jet h.normal hc 3 3 le_rfl).mono (Budget.bound_base.mpr h.cost)).map realM
  have hv : 1 ≲ v^10 := by aprice [h.large]
  have b := ((tour_jet h.valid hv hx a).map castM).mono
    (Budget.bound_base.mpr (show (v^10)^7 * v ≲ v^71 by aprice []))
  have ij : TNorm 3 p ≲ v^71 := by aprice [h.cost, h.large]
  refine (((leg_jet h.normal hx 2 3 (by decide)).mono (Budget.bound_base.mpr ij)).sub b).congr ?_
  exact h.normal.mono fun hp => .of_forall (residual_eq h.valid hp)

lemma crude (hx : Ev (x ∈ box)) : fee (residual Z v p) x ≲ v^71 :=
  (fee_rough hx).trans (Budget.bound_base.mp (h.jet hx).bound)

omit [RaysAPI] h in
private lemma depth_move (hx : Ev (x ∈ box)) (hn : Ev (narrow Z v x)) :
    defZ x - depth Z (x 0) ≲ (v^499)⁻¹ := by
  have b := vary (fun x hx => box_jet hx cd_z 2) hx (hx.mono fun hx => center_box Z hx.2)
  have a : ‖x - center Z (x 0)‖ ≲ (v^499)⁻¹ := norm_cost hn
  unfold depth
  aprice [a,b]

variable [Collar.Theory]

omit [RaysAPI] [Collar.Theory] h in
private lemma depth_small {t : Hy ℝ} {a : ℝ} (hd : Ev (v^10 * depth Z t ≤ a))
    (hv : 1 ≺ v) : depth Z t ≲ (v^10)⁻¹ := by
  have hd₀ : Ev (0 ≤ v^10 * depth Z t) :=
    .of_forall (by intro; rw [depth_eq]; positivity)
  have hc := Bound.of_le hd₀ hd
  aprice [hc, hv]

private lemma central {t : Hy ℝ} (ht : Ev (t ∈ window)) :
    ‖residual Z v p (center Z t)‖ ≲ (v^29)⁻¹ := by
  rcases ev_or.mp (Ev.of_forall (le_or_gt (v^10 * depth Z t) 3)) with hd|hd
  · have hc : ‖p (center Z t)‖ ≲ depth Z t ^ 3 * TNorm 3 p :=
      fee_value.trans (leg_fee h.normal (ht.mono (center_box Z)) (le_refl 3) (by decide))
    have hb : ‖p (center Z t)‖ ≲ (v^29)⁻¹ := by aprice [hc, h.cost, depth_small hd h.large]
    refine (norm_cost ?_).trans hb
    filter_upwards [h.normal,h.real] with i hp he
    rw [residual_center h.valid hp he, norm_smul, gate,
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))
  · refine (norm_cost ?_).trans .zero
    filter_upwards [h.normal,h.real,hd] with i hp he hd
    rw [residual_center h.valid hp he, gate, Real.smoothTransition.one_of_one_le
        (by linarith only [hd]), sub_self, zero_smul, norm_zero]

private lemma central_move (hx : Ev (x ∈ box)) (hn : Ev (narrow Z v x)) :
    ‖residual Z v p x‖ ≲ (v^29)⁻¹ := by
  have hc := hx.mono fun hx => center_box Z hx.2
  have a : ‖x - center Z (x 0)‖ ≲ (v^499)⁻¹ := norm_cost hn
  have b := vary (fun _ hy => h.jet hy) hx hc
  exact (add_cost (b.trans (by aprice [a,h.large])) (h.central hx.right)).congr
    (.of_forall (congrArg norm (sub_add_cancel ..))) (.of_forall rfl)

/-- The essential residual estimates on a shrinking tube.

Crude bound on J₂: v^71, from the construction of the gauge, as
we cut off near depth v⁻¹⁰. Where the cutoff is off in a neighborhood
(first case), the residual is just the original wall-normalized leg.
Else the depth is ≳ v⁻¹⁰. The residual value right at the ray is
small by wall decay near the switch, and zero at greater depth;
off the ray, use mean value (tube width v⁻⁴⁹⁹). -/
lemma sharp (hx : Ev (x ∈ box)) (hn : Ev (narrow Z v x)) :
    ‖residual Z v p x‖ ≲ defZ x ^ 2 * (v^9)⁻¹ ∧
    fee (residual Z v p) x ≲ defZ x ^ 3 * v^101 := by
  have m := depth_move hx hn
  rcases ev_or.mp (Ev.of_forall (lt_or_ge (v^10 * depth Z (x 0)) 2)) with hd|hd
  · have hm := depth_small (hd.mono fun hd => hd.le) h.large
    have sm : defZ x ≲ (v^10)⁻¹ :=
      ((m.trans (by aprice [h.large])).add hm).congr
        (.of_forall (sub_add_cancel ..)) (.of_forall rfl)
    have a := (leg_fee h.normal hx (le_refl 3) (by decide)).trans (.mul .rfl h.cost)
    have b : fee (residual Z v p) x ≲ defZ x ^ 3 * v :=
      a.congr ((h.normal.and hd).mono fun ⟨hp,hd⟩ =>
        (fee_congr (residual_off h.valid hp hd)).symm) (.of_forall rfl)
    exact ⟨(fee_value.trans b).trans (by aprice [sm]), b.trans (by aprice [h.large])⟩
  · have k : (v^10)⁻¹ ≲ depth Z (x 0) := by aprice [hd]
    have mz : (v^10)⁻¹ ≲ defZ x := by
      by_contra e
      have a : defZ x ≺ (v^10)⁻¹ := e
      have b : defZ x - depth Z (x 0) ≺ (v^10)⁻¹ := m.trans_strict (by aprice [h.large])
      exact (a.sub b) (k.congr (.of_forall rfl) (.of_forall (sub_sub_cancel ..).symm))
    exact ⟨(h.central_move hx hn).trans (by aprice [mz,h.large]),
      (h.crude hx).trans (by aprice [mz,h.large])⟩

end Rider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe
