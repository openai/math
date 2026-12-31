module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig.FLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.FLumen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWGeoPrismLoopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Beat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Bright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Throttle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Late luminosity

Find the late curvature signal in a laboratory time window. Use the
prism fitting there, reading a sleeve view. Block oscillator estimates
give a strong concentration (`reflected_flash`), and we have to transfer to
nonlinear Weyl of the actual yard in reversal time. Metric comparison
is by two applications of `Warp.compare`, one to pass prism lens gauge
and one to pass from the regular pump to the yard background. In
between we take the time reflection and the diagonal. See also
`FLaunch` for this type of metric comparison at launch.

Also collect the pricing facts for the rate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Fig

open Filter Cal Ext.EE Ultra Wave Wave.WStable Canvas
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ## The prism expansion -/

local notation "B" => Budget.base

section
open SmoothBranching.Extensions
variable [GeoCurveTheory]

private theorem cd_shift : ContDiff ℝ ∞ (fun z : ℝ × V 3 × V 4 =>
    Collar.shift z.1 z.2.1 z.2.2) := by
  have cb : ContDiff ℝ ∞ bg :=
    contDiff_iff_contDiffAt.mpr fun x => (GeoCurveTheory.bg_metric x).contDiffAt
  have ct : ContDiff ℝ ∞ (fun z : ℝ × V 3 × V 4 =>
      Collar.tilt z.1 z.2.1 (sp z.2.2)) := by
    refine contDiff_matrix.mpr fun i j => ?_
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Collar.tilt, Collar.block_zero, Collar.block_succ,
        Collar.put_zero, Collar.put_succ, Pi.neg_apply, Collar.spin]
    · exact contDiff_const.add contDiff_fst
    · exact contDiff_const
    · unfold sp
      split_ifs <;> fun_prop
    · exact contDiff_const
  exact (ct.matrix_transpose.matrix_mul (cb.comp contDiff_snd.snd)).matrix_mul ct

omit [GeoCurveTheory] in
private theorem zero_shift (y) : Collar.shift (0 : ℝ) 0 y = bg y := by
  have e (x) : Collar.tilt (0 : ℝ) 0 x = 1 := by
    refine Matrix.ext fun i j => ?_
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Collar.tilt, Collar.block_succ, Collar.put_succ, Matrix.one_apply, Collar.spin]
    exact Ne.symm (Fin.succ_ne_zero _)
  rw [Collar.shift, e, Matrix.transpose_one, one_mul, mul_one]
  rfl

private theorem shift_jet {c u : Hy ℝ} {v : Hy (V 3)}
    (hc : c ≲ 1) (hu : Size c u) (hv : Size c v)
    {x : Hy (V 4)} (hx : Ev (x ∈ tube)) :
    JetAt B 3 c (Collar.shift u v - bg) x := by
  obtain ⟨_,hz⟩ := translate hx
  have pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {w : Hy E} (hw : Size c w) :
      PairAt B 3 c (fun _ => w) (fun _ => 0) x x := by
    apply PairAt.of_right (JetAt.const (.const _)) (Budget.bound_base.mpr hc)
    simp only [sub_zero]
    exact JetAt.const (Budget.bound_base.mpr hw)
  have j : JetAt B 3 1 (fun y => tx (-x 0) 0 + y) x :=
    (JetAt.of_near contDiffAt_id hz).comp_add_left _
  have k := ((pair hu).prodMk ((pair hv).prodMk (.refl j))).map_smooth
    (cd_shift.of_le (by decide))
  refine k.sub_jet.congr (.of_forall (Eventually.of_forall fun y => ?_))
  simp only [Pi.sub_apply, add_comm (tx _ _) y]
  rw [tilt_periodic, tilt_periodic, zero_shift]

end

variable [Request] [Design] [Scene] [SecMetric] [OptNorm]

local notation "r" => M ^ (0.44 : ℝ)
local notation "L" => M ^ (-0.001 : ℝ)

variable {p : Hy Prism} (hp : Ev p.Ready)
include hp

private theorem tiny_prism : p.a * L ≲ r := by
  have t : glow * L ≲ r := by
    unfold glow
    price [OptNorm.pos]
  exact (Bound.of_ev_eq (hp.mono fun h => congrArg (· * L) h.a)).trans t

private theorem smaller_prism : p.a^2 * L ≲ r*r := by
  have t : glow^2 * L ≲ r*r := by
    unfold glow
    price [OptNorm.pos]
  exact (Bound.of_ev_eq (hp.mono fun h => congrArg (fun x => x^2 * L) h.a)).trans t

private theorem kick : p.kick * L ≲ r*r := by
  have t : glow^2 * (2*qOpt) / π * L ≲ r*r := by
    unfold glow
    price [OptNorm.pos]
  exact (Bound.of_ev_eq (hp.mono fun h => congrArg (fun x => x^2 * (2*qOpt) / π * L) h.a)).trans t

private theorem prism_warp (x : Hy (V 4)) : Warp r p.lens p.gain⁻¹ x where
  tiny := tiny
  nz := .of_forall (Real.rpow_pos_of_pos M_pos _).ne'
  diffeo := hp.mono fun h => .of_forall fun _ => h.smoothLens.contDiffAt
  gain := hp.mono fun h => .of_forall fun _ => h.smoothGain.contDiffAt.inv (h.posGain _).ne'
  jac := JetAt.of_bound (Budget.bound_base.mpr (tiny_prism hp)) (hp.mono fun h =>
    ⟨(h.smoothLens.sub contDiff_id).contDiffAt.of_le (by decide),
      (jnorm_mono (by decide : 3 ≤ 21)).trans (h.smallLens x)⟩)
  scale := by
    have j : PairAt B 2 r p.gain (fun _ => 1) x x :=
      .of_right (JetAt.const (.const _)) (Budget.bound_base.mpr tiny.bound)
        (JetAt.of_bound (Budget.bound_base.mpr (tiny_prism hp)) (hp.mono fun h =>
          ⟨(h.smoothGain.sub contDiff_const).contDiffAt.of_le (by decide),
            (jnorm_mono (by decide : 2 ≤ 21)).trans (h.smallGain x)⟩))
    have n := Size.near (Budget.bound_base.mp j.val) (.const 1) tiny
    have k := (j.comp_left (.of_near (contDiffAt_id.inv one_ne_zero) n (.const 1) j.val)).sub_jet
    refine k.congr (.of_forall (Eventually.of_forall fun y => ?_))
    change (p.gain y)⁻¹ - 1 = _ - (1:ℝ)⁻¹
    rw [inv_one]
    rfl

variable [GeoCurveTheory] [LoopTheory]

private theorem dress {x : Hy (V 4)} (hx : Ev (x ∈ tube)) :
    Ev (niceM p.dress x) ∧ JetAt B 3 r (p.dress-bg) x ∧
    JetAt B 2 (r*r) (p.dress-bg-glow • p.k1) x := by
  constructor
  · filter_upwards [hp,hx] with i h x'
    have c : ContDiff ℝ ∞ p.base :=
      cd_shift.comp (f := fun y => (p.kick * p.d0,p.kick • p.ω,y))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have m := p.models h.state
    have b : niceM p.base x := niceM_real.mpr (.of_forall fun _ => c.contDiffAt)
    exact (b.add (nice_smul p.a (m.fst.smooth _ x'))).add (nice_smul (p.a^2) (m.snd.smooth _ x'))
  have q {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Hy E}
      (h : Ev (‖w‖ ≤ L)) : Size (r*r) (p.kick • w) := by
    refine Bound.trans (.of_abs_le (h.mono fun hw => ?_)) (kick hp)
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) (abs_nonneg _)
  have b := shift_jet (by price []) (q (w := p.d0) (hp.mono fun h => h.d0))
    (q (w := p.ω) (hp.mono fun h => h.omega)) hx
  change JetAt B 3 (r*r) (p.base-bg) x at b
  have j : JetAt B 3 L p.k1 x :=
    .of_bound (.refl _) ((hp.and hx).mono fun ⟨h,hx⟩ =>
      ⟨(niceM_real.mp ((p.models h.state).fst.smooth x hx)).self_of_nhds.of_le (by decide),
        (jnorm_mono (by decide : 3 ≤ 20)).trans
          (h.bound1 x (DiskChart.tube_iff.mp hx))⟩)
  have k : JetAt B 3 L p.k2 x :=
    .of_bound (.refl _) ((hp.and hx).mono fun ⟨h,hx⟩ =>
      ⟨(niceM_real.mp ((p.models h.state).snd.smooth x hx)).self_of_nhds.of_le (by decide),
        (jnorm_mono (by decide : 3 ≤ 20)).trans
          (h.bound2 x (DiskChart.tube_iff.mp hx))⟩)
  have d : JetAt B 3 (r*r) (p.dress-bg-p.a • p.k1) x := by
    refine (b.add ((k.const_smul (.refl (p.a^2))).mono
      (Budget.bound_base.mpr (smaller_prism hp)))).congr ?_
    refine .of_forall (Eventually.of_forall fun y => ?_)
    simp only [Prism.dress, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    abel
  constructor
  · refine ((d.mono (Budget.bound_base.mpr (by price []))).add ((j.const_smul (.refl p.a)).mono
      (Budget.bound_base.mpr (tiny_prism hp)))).congr ?_
    exact .of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  · refine (d.of_le (.of_forall (show 2 ≤ 3 by decide))).congr ?_
    exact hp.mono fun h => by rw [h.a]

omit hp
variable [Theory] [ConformalAPI] [Puffer] [PufferOK]

private theorem prism {t : Hy ℝ} (hf : Ev (p.Fits Puffer.g t)) {x : Hy (V 4)}
    (hx : Ev (Prism.Open t x)) (ha : Ev (Puffer.active x)) :
    Ev (Spot.IsMetricAt Puffer.g x) ∧
      Size (r*r) (Coord.weyl Puffer.g x - glow • Spot.linWeyl bg p.k1 x) := by
  have ht := hx.mono fun h => DiskChart.tube_iff.mpr h.2
  have g := puff_nice x
  have j := (puff_jet ha).of_le (.of_forall (show 2 ≤ 3 by decide))
  refine ⟨?_, ?_⟩
  · filter_upwards [g, (approx ht tiny j g).1, PufferOK.gloss] with i n d l
    exact ⟨n, .of_forall l.symm, d⟩
  have hp := hf.mono fun h => h.toReady
  have w := prism_warp hp x
  have hl : Ev (p.lens x ∈ tube) :=
    (hp.and hx).mono fun ⟨h,hx⟩ => DiskChart.tube_iff.mpr (by
      rw [h.ratio]
      exact mul_nonneg (h.posGain x).le hx.2)
  obtain ⟨d,e,k⟩ := dress hp ht
  have a := approx_line ht tiny (e.of_le (.of_forall (show 2 ≤ 3 by decide))) d
    ((hp.and ht).mono fun ⟨h,z⟩ => (p.models h.state).fst.smooth x z) k
  refine ((w.compare ht j g (fun y hy => ?_) d ?_).add a).change
    (.of_forall (sub_add_sub_cancel _ _ _))
  · exact (dress hp (((hl.and ht).and hy).mono fun ⟨⟨h,l⟩,y⟩ =>
      DiskChart.convex_tube.segment_subset h l y)).2.1
  · refine JetAt.of_bound («B» := M ^ (1.4 : ℝ)) (Budget.bound_base.mpr (by price [])) ?_
    filter_upwards [g, w.nice (dress hp hl).1, hf,hx] with i g d h z
    refine ⟨(niceM_real.mp (g.sub d)).self_of_nhds.of_le (by decide), ?_⟩
    have eq : wear p.lens p.gain⁻¹ p.dress = p.image := by
      ext
      simp only [wear, Pi.inv_apply, Prism.image, Prism.act, inv_pow]
    rw [eq]
    exact (jnorm_mono (by decide : 2 ≤ 20)).trans (h.approx _ z)

end Fig
end

section
open scoped DiagGate

open Ultra Wave

/-! ## Extraction -/

/-- Cube signal, still in the past gauge before comparison with
the yard gauge. Holds near any window of interest. -/
class LateFig [Request] [Design] [Scene] [Puffer] : Prop where
  cube : Ev (∀ t : ℝ, |t| ≤ 3/m → ∃ p : V 4, ∃ i j k l : Fin 4,
    ∀ x ∈ Metric.closedBall p ((d ^ Bb) ^ (1.2 : ℝ)),
      sp x ⬝ᵥ sp x ≤ 1 / 4 ∧ |x 0 - t| ≤ 20 ∧
      2 * (Real.sqrt M * (d ^ Bb) ^ (-2.3 : ℝ)) ≤ Coord.weyl Yard.past x i j k l)

namespace Fig

open Filter Cal Ext.EE Wave.WStable Canvas
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

private theorem skew (g : Rep) x i j k l :
    Coord.weyl g x i j l k = -Coord.weyl g x i j k l := by
  have u (a) : Coord.riemannUp g x a j l k = -Coord.riemannUp g x a j k l := by
    unfold Coord.riemannUp
    simp only [neg_add_rev, neg_sub, ← Finset.sum_neg_distrib]
    exact add_comm _ _
  simp only [Coord.weyl, Pi.sub_apply, Coord.riemann, u, mul_neg, Finset.sum_neg_distrib,
    kulkarni]
  ring

/-- Time reflection sign for a component. -/
private def pm (i j k l : Fin 4) : ℝ :=
  eta 4 i i * eta 4 j j * eta 4 k k * eta 4 l l

private theorem pm_ne (i j k l) : pm i j k l ≠ 0 := by
  have h (a : Fin 4) : eta 4 a a ≠ 0 := by by_cases e : a = 0 <;> simp [eta,e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h i) (h j)) (h k)) (h l)

private theorem past_flip [Theory] {g : Rep} {x}
    (hg : Spot.IsMetricAt g (timeFlip x)) (i j k l) :
    Coord.weyl (Canvas.rev g) x i j k l =
      pm i j k l * Coord.weyl g (timeFlip x) i j k l := by
  have e : Canvas.rev g = Coord.pullback timeFlip g := by
    funext y
    rw [Coord.pullback, DiskChart.jacmat_timeFlip]
    rfl
  have hn : (jacmat timeFlip x).det ≠ 0 := by
    simp [DiskChart.jacmat_timeFlip, eta]
  rw [e, (coord_pull (.of_forall fun _ => DiskChart.side_timeFlip.smooth.contDiffAt) hn hg).2,
    DiskChart.jacmat_timeFlip, pullFour]
  simp [eta, Matrix.diagonal_apply, pm, mul_ite, ite_mul, Finset.sum_ite_irrel]

private theorem ball {p x : V 4} {r} (hr : 0 ≤ r) (hx : x ∈ Metric.closedBall (timeFlip p) r) :
    timeFlip x ∈ Metric.closedBall p r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr] at *
  intro i
  cases i using Fin.cases
  · rw [timeFlip_coord, ← dist_neg_neg, neg_neg, ← timeFlip_coord p]
    exact hx 0
  case succ i =>
    have h : dist (sp x i) (sp (timeFlip p) i) ≤ r := hx i.succ
    change dist (sp (timeFlip x) i) (sp p i) ≤ r
    simpa using h

variable [Request] [Design] [Block]

local notation "r" => M ^ (0.44 : ℝ)
local notation "need" => (2 * (√M * (d ^ Bb) ^ (-2.3 : ℝ)))

-- Slack at the focus. The observed signal is of order at least
-- glow times the strong threshold, even before slot slack.

private theorem detected [OptNorm] {a z : Hy ℝ} {b : ℝ}
    (ha : Ev (d ^ (-2.44 * Bb) ≤ a))
    (hb : 0 < b) (hz : Near (𝓝 b) ((glow*a)⁻¹ * z)) : Ev (need ≤ z) := by
  have e : Ev (need ≤ glow * d ^ (-2.44 * Bb) * (b / 2)) := by
    unfold glow
    price [OptNorm.pos, hb]
  filter_upwards [ha,e,hz.mem (lt_mem_nhds (half_lt_self hb))] with i h t l
  have gp : 0 < glow := Real.sqrt_pos.mpr (div_pos M_pos (mul_pos (by norm_num) OptNorm.pos))
  exact t.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h gp.le)
    (half_pos hb).le).trans
    ((lt_inv_mul_iff₀ (mul_pos gp ((Real.rpow_pos_of_pos d_pos _).trans_le h))).mp l).le)

private theorem persist [OptNorm] {a : Hy ℝ} (ha : Ev (d ^ (-2.44 * Bb) ≤ a))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W F : Hy E} {R : E}
    (h : Size (r*r) (W - glow • F)) (l : Near (𝓝 R) (a⁻¹ • F)) :
    Near (𝓝 R) ((glow*a)⁻¹ • W) := by
  have gp : Ev (0 < glow) := .of_forall
    (Real.sqrt_pos.mpr (div_pos M_pos (mul_pos (by norm_num) OptNorm.pos)))
  refine Size.near ?_ l (show (glow*d ^ (-2.44 * Bb))⁻¹ * (r*r) ≺ 1 by
    unfold glow
    price [OptNorm.pos])
  have c : |(glow*a)⁻¹| ≲ (glow*d ^ (-2.44 * Bb))⁻¹ := .of_abs_le (by
    filter_upwards [ha, gp] with i h g
    have d := Real.rpow_pos_of_pos d_pos (-2.44*Bb)
    rw [abs_abs, abs_of_pos (inv_pos.mpr (mul_pos g (d.trans_le h)))]
    exact (inv_anti₀ (mul_pos g d) (mul_le_mul_of_nonneg_left h g.le)).trans (le_abs_self _))
  refine Bound.trans (.of_ev_eq (gp.mono fun g => ?_)) (c.mul h)
  rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ g.ne', ← mul_inv_rev]

open ZoomCalc
local notation "radius" => ((d ^ Bb) ^ (1.2 : ℝ))

variable [OptNorm] [SecMetric] [Puffer] [PufferOK]
variable [LoopTheory] [Hyp.API] [GeoCurveTheory] [Theory] [ConformalAPI]

private theorem read_flash {t : Hy ℝ} (ht : Ev (|t| ≤ 3/m))
    {p : Hy Prism} (hp : Ev (p.Fits Puffer.g (-t))) {q a C} (hf : Flash (-t) p.wave q a C) :
    Ev (∃ q : V 4, ∃ i j k l : Fin 4,
      ∀ x ∈ Metric.closedBall q radius,
        sp x ⬝ᵥ sp x ≤ 1 / 4 ∧ |x 0 - t| ≤ 20 ∧
        need ≤ Coord.weyl Yard.past x i j k l) := by
  have ha : Ev (d ^ (-2.44 * Bb) ≤ a) := by
    simpa only [stepR_eq, Block.zoom_eps] using hf.strong_signal
  obtain ⟨R,n,u⟩ := hf.lin (hp.mono fun h => p.models h.state)
  -- Choose a signed component with positive limit.
  obtain ⟨i,j,k,l,ne⟩ : ∃ i j k l, pm i j k l * R i j k l ≠ 0 := by
    by_contra! e
    exact n (by funext i j k l; exact (mul_eq_zero.mp (e i j k l)).resolve_left (pm_ne i j k l))
  obtain ⟨b,k',l',pos,sign⟩ : ∃ b k' l',
      0 < b * (pm i j k l * R i j k l) ∧
      ∀ g x, b * Coord.weyl g x i j k l = Coord.weyl g x i j k' l' := by
    rcases ne.lt_or_gt with h|h
    · exact ⟨-1,l,k,by simpa,fun _ _ => by rw [neg_one_mul, ← skew]⟩
    · exact ⟨1,k,l,by simpa,fun _ _ => one_mul _⟩
  suffices h : Ev (∀ x ∈ Metric.closedBall (timeFlip q) radius,
        sp x ⬝ᵥ sp x ≤ 1 / 4 ∧ |x 0 - t| ≤ 20 ∧
        need ≤ Coord.weyl Yard.past x i j k' l') from
    h.mono fun h => ⟨_,_,_,_,_,h⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have y : Ev (timeFlip x ∈ Metric.closedBall q (stepR (1.2 * Bb))) := hx.mono fun h => by
    rw [stepR_eq, Block.zoom_eps, mul_comm, Real.rpow_mul d_pos.le]
    exact ball (Real.rpow_nonneg (Real.rpow_nonneg d_pos.le _) _) h
  have sx := (hf.disk y).1
  have u0 : Ev (sp x ⬝ᵥ sp x ≤ 1 / 4) := by
    change Near _ (sp (timeFlip x)) at sx
    simp only [sp_timeFlip] at sx
    exact (sx.map (continuous_id.dotProduct continuous_id).continuousAt).mem
      (ge_mem_nhds (by simp))
  have ht' : Ev (|x 0 - t| ≤ 20) := by
    have sm : Ev (radius ≤ 10) := by price []
    filter_upwards [hf.time,hx,sm] with a h x' s
    have d : dist (x 0) (-q 0) ≤ 10 := by
      rw [← timeFlip_coord]
      exact (dist_le_pi_dist _ _ 0).trans ((Metric.mem_closedBall.mp x').trans s)
    rw [Real.dist_eq, abs_le] at d
    rw [abs_le] at h ⊢
    constructor <;> linarith only [d,h]
  have z : Ev (0 ≤ defZ (timeFlip x)) := (near_defZ sx).mem (le_mem_nhds zero_lt_one)
  have ho : Ev (Prism.Open (-t) (timeFlip x)) :=
    ((ht'.and z).and (show Ev (20 ≤ d ^ (-3:ℝ)) by price [])).mono fun ⟨⟨h,z⟩,u⟩ =>
      ⟨by rw [timeFlip_coord, neg_sub_neg, abs_sub_comm]; exact h.trans u, z⟩
  have act : Ev (Puffer.active (timeFlip x)) := by
    filter_upwards [ht, ht', z, show Ev (20 ≤ 1 / m) by price []] with a h l z s
    refine ⟨?_, (neg_nonpos.mpr (pow_nonneg d_pos.le _)).trans z⟩
    rw [timeFlip_coord, abs_neg]
    calc _
      _ ≤ |x 0 - t| + |t| := by simpa using abs_add_le (x 0 - t) t
      _ ≤ _ := (add_le_add (l.trans s) h).trans (by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) m_pos.le)
  -- The nonlinear error is negligible even after rescaling.
  obtain ⟨hg,e⟩ := prism hp ho act
  refine u0.and (ht'.and (detected ha pos ?_))
  have cont : Continuous (fun v : T4 4 => b * (pm i j k l * v i j k l)) := by fun_prop
  refine ((persist ha e (u _ y)).map cont.continuousAt).congr ?_
  filter_upwards [hg] with a h
  rw [← sign, Yard.past, past_flip h]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable [Loom] [Loft] [Vapor] [Cleared] [Screen.Tidy] [Signal]
variable [Footing] [LumenTheory] [LaunchLift] [KmanTheory]
variable [TT.Theory] [TT.KTheory] [Pack.RawTheory] [Pack.RotateTheory] [Pack.BridgeTheory]

/-- Regular station extraction in every window, on a block. -/
theorem late : LateFig where
  cube := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have m' : Moderate (m⁻¹) := (moderate_stepR (-(s 800 : ℝ))).of_bound
      (.of_ev_eq (.of_forall (by
        intro
        rw [stepR_eq, Block.zoom_eps, Real.rpow_neg d_pos.le]
        rfl)))
    have mt : Moderate (-t) :=
      ((Moderate.const 3).mul m').of_bound (.of_abs_le (ht.mono fun h => by
        rw [abs_neg, ← div_eq_mul_inv]; exact h.trans (le_abs_self _)))
    obtain ⟨p,h,hp⟩ := LaunchLift.shots.center mt.reads (ht.mono fun h => by
      rw [abs_neg]
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le))
    obtain ⟨_,_,f⟩ := LaunchLift.runs.free
    obtain ⟨_, _, _, fl⟩ := reflected_flash (-t) (LumenTheory.lumen _) h.wave
      (f.wave_pos _).softZ (Footing.deep _) (hp.mono fun h => h.state)
    exact read_flash ht hp fl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Fig.late
end Fig

@[diag_gate]
theorem LateFig.gate [Request] [Design] [Blocks] [∀ [Track], Puffer] [∀ [Track], LateFig] :
    DiagGate (fun [Diag] => @LateFig _ _ _ Puffer.diag) :=
  (DiagGate.transfer LateFig.cube).mono fun h =>
    letI := Puffer.diag
    ⟨h⟩

end

/-! ## Rate pricing -/

section
open Wave Screen

theorem gauge_ok [Request] [Design] [Block] [Loom] [Loft] [Vapor]
    [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]
    [Cleared] [GaugeUp] [Throttle] [ClearedSuccess] : GaugeUp.OK :=
  let p := ClearedSuccess.profile
  Throttle.ok p.ridge.primary ((p.divide.reg.nonneg 0).lt_of_ne' p.ridge.primary.ne_zero)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.gauge_ok
end

namespace Fig

open Ultra Wave Wave.WStable Years
open scoped Real

variable [Request] [Design] [Scene]
variable [Book] [GaugeUp] [GaugeUp.OK] [Pace] [Beat]

private theorem rate :
    Ev ((M * (d ^ Bb) ^ (-0.7 : ℝ)) ≤ sigma ∧ sigma ≤ (M * (d ^ Bb) ^ (-1.3 : ℝ))) := by
  have f : 0 < book.factor :=
    div_pos (by price []) (Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty)
  have t : 0 < target := by norm_num [target]
  suffices h : Ev ((M * (d ^ Bb) ^ (-0.7 : ℝ)) ≤ pulse ∧ pulse ≤ (M * (d ^ Bb) ^ (-1.3 : ℝ))) from
    (Beat.eq.and h).mono fun ⟨e,h⟩ => e.symm ▸ h
  unfold pulse breath
  price [GaugeUp.OK.bounds, f, t, Real.pi_pos]

private theorem window : Ev (|fullT - 50| ≤ 3 / m) := by
  unfold fullT
  price [rate]

variable [Sparse] [Puffer] [LateFig] [PufferOK] [Yard] [YardOK] [YardGate]
variable [GeoCurveTheory] [Ext.EE.Theory] [ConformalAPI]

/-! ## Conclusion -/

/-- The clock-near-cut cube, post diagonal and post gauge. -/
theorem bright : Bright where
  rate := rate
  bright := by
    have e : Ev (∀ x : V 4, |x 0| ≤ Yard.reach → 0 ≤ defZ x →
        ‖Coord.weyl Yard.g x - Coord.weyl Yard.past x‖ ≤ M ^ (0.8 : ℝ)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun z => yard_cost h z
    have s : Ev (M ^ (0.8 : ℝ) ≤ √M * (d^Bb) ^ (-2.3 : ℝ)) := by price []
    have a : Ev (20 ≤ 2 / m) := by price []
    filter_upwards [LateFig.cube,window,e,s,a] with n h w err s a
    obtain ⟨p,i,j,k,l,q⟩ := h _ w
    refine ⟨p,i,j,k,l,fun x hx => ?_⟩
    obtain ⟨b,t,r⟩ := q _ hx
    have ht : |x 0| ≤ Yard.reach := calc
      _ ≤ |x 0 - (fullT - 50)| + |fullT - 50| := by
        simpa using abs_add_le (x 0 - (fullT - 50)) (fullT - 50)
      _ ≤ _ := (add_le_add (t.trans a) w).trans (by rw [← add_div]; norm_num [Yard.reach])
    have hz := DiskChart.tube_iff.mp (show x ∈ tube from b.trans (by norm_num))
    have k' : |Coord.weyl Yard.g x i j k l - Coord.weyl Yard.past x i j k l| ≤
        √M * (d ^ Bb) ^ (-2.3 : ℝ) := by
      let W := Coord.weyl Yard.g x - Coord.weyl Yard.past x
      exact (norm_le_pi_norm (W i j k) l).trans ((norm_le_pi_norm (W i j) k).trans
        ((norm_le_pi_norm (W i) j).trans ((norm_le_pi_norm W i).trans ((err x ht hz).trans s))))
    rw [abs_le] at t k'
    exact ⟨b, ⟨by linarith only [t], by linarith only [t]⟩,
      by linarith only [r,k'.1]⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Fig.bright

end Fig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
