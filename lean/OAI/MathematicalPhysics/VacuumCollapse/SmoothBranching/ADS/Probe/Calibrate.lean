module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Absorb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealAPI

/-!
# Calibration on high-low packets

We prove a resonance estimate based on gauge absorption, and
apply it to metric representatives of probe packets.
See ADS.

Milestones:

* `Dance.tally_error`: error estimate from assuming localization.
* `Dance.compare`: quartic value via delay, up to lower order.
* `Mesh.limit`: apply to packets; polarize and normalize.
* `make`: `Tree.IsCalibrated` for the actual quartic form and
  optical constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open RSec Ward Cal Filter Set Ultra WGeo
open Delay (ray Valid rtEnergy expect RaysAPI)
open scoped Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

open Ext Matrix MeasureTheory

/-! ## The narrow tube -/

lemma narrow_iff (Z v x) :
    narrow Z v x ↔ ‖sp x - sp (center Z (x 0))‖ ≤ (v^499)⁻¹ := by
  have h := (congrArg norm (tx_sp (x - center Z (x 0)))).symm
  rw [norm_tx, Pi.sub_apply, center_time, sub_self, norm_zero, max_eq_right (norm_nonneg _),
    sp_sub] at h
  rw [narrow, h]

lemma vol_tx :
    MeasurePreserving (fun p : ℝ × V 3 => tx p.1 p.2) volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 0).symm _
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at h
  refine (show (fun p : ℝ × V 3 => tx p.1 p.2) = Fin.insertNthEquiv (fun _ => ℝ) 0 from ?_) ▸ ?_
  swap; exact h
  funext p
  exact (Fin.insertNth_zero (α := fun _ => ℝ) p.1 p.2).symm

def cone (Z : Delay.Tw) (v : ℝ) : Set (V 4) :=
  Dia.slab ∩ {x | narrow Z v x}

section
variable [RaysAPI] {Z : Delay.Tw} (hZ : Valid Z) {v : ℝ}
include hZ

lemma cone_meas : MeasurableSet (cone Z v) :=
  slab_meas.inter (isClosed_le (continuous_id.sub
    ((center_cont hZ).comp (continuous_apply _))).norm continuous_const).measurableSet

lemma cone_vol (hv : 1 ≤ v) :
    volume.real (cone Z v) ≤ (2 * (v^499)⁻¹)^3 * volume.real window := by
  let r := (v^499)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hv) _)
  let S := (fun p : ℝ × V 3 => tx p.1 p.2) ⁻¹' (cone Z v)
  have hs : MeasurableSet S := vol_tx.measurable (cone_meas hZ)
  have hm {t : ℝ} {x} (h : x ∈ Prod.mk t ⁻¹' S) :
      t ∈ window ∧ x ∈ Metric.closedBall (sp (center Z t)) r := by
    have hn := (narrow_iff ..).mp h.2
    simpa only [Metric.mem_closedBall, dist_eq_norm, tx_zero, sp_tx] using
      And.intro (slab_box h.1).2 hn
  let C := ENNReal.ofReal (2*r) ^ 3
  have he : volume (cone Z v) ≤ C * volume window := by
    rw [← vol_tx.measure_preimage (cone_meas hZ).nullMeasurableSet]
    change volume.prod volume S ≤ _
    rw [Measure.prod_apply hs,
      ← setLIntegral_const, ← lintegral_indicator (show MeasurableSet window from measurableSet_Icc)]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ window
    · rw [indicator_of_mem ht]
      refine (measure_mono (fun _ hx => (hm hx).2)).trans ?_
      rw [volume_pi_closedBall _ hr]
      simp [Real.volume_closedBall, C]
    · rw [indicator_of_notMem ht]
      exact (measure_mono (t := ∅) (fun _ hx => (ht (hm hx).1).elim)).trans measure_empty.le
  have hf : C * volume window ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      isCompact_Icc.measure_lt_top.ne
  refine (ENNReal.toReal_mono hf he).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  exact le_rfl

lemma integral_split {f : V 4 → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : 1 ≤ v)
    (hin : ∀ x ∈ cone Z v, ‖f x‖ ≤ A)
    (hout : ∀ x ∈ Dia.slab \ cone Z v, ‖f x‖ ≤ B) :
    ‖∫ x in Dia.slab, f x‖ ≤ B * volume.real Dia.slab +
      A * ((2 * (v^499)⁻¹)^3 * volume.real window) := by
  have hs : volume Dia.slab < ⊤ := (measure_mono slab_box).trans_lt compact_box.measure_lt_top
  have e : cone Z v ⊆ Dia.slab := inter_subset_left
  by_cases hi : IntegrableOn f Dia.slab
  · rw [← sub_add_cancel (∫ x in Dia.slab, f x) (∫ x in cone Z v, f x),
      ← setIntegral_sdiff (cone_meas hZ) hi e]
    refine norm_add_le_of_le
      ((norm_setIntegral_le_of_norm_le_const ?_ hout).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hs.ne) hB))
      ((norm_setIntegral_le_of_norm_le_const ?_ hin).trans
        (mul_le_mul_of_nonneg_left (cone_vol hZ hv) hA))
    · exact (measure_mono sdiff_subset).trans_lt hs
    · exact (measure_mono e).trans_lt hs
  · have hv₀ := zero_le_one.trans hv
    rw [integral_undef hi, norm_zero]
    positivity

end

/-- Sharp density bound required on the narrow tube: v^2491.
This is fine since its volume is O(v^(-1497)). -/
lemma resonance_bound [RaysAPI] {Z} (hZ : Valid Z) {v : Hy ℝ} (hv : Ev (1 ≤ v))
    (f : Hy (V 4 → ℂ))
    (hin : ∀ x : Hy (V 4), Ev (x ∈ Dia.slab) → Ev (narrow Z v x) → ‖f x‖ ≲ v^2491)
    (hout : ∀ x : Hy (V 4), Ev (x ∈ Dia.slab) → Ev (¬narrow Z v x) → ‖f x‖ ≲ 1) :
    ‖∫ x in Dia.slab, f x‖ ≲ v^1000 := by
  obtain ⟨A, hA, H⟩ := standardize (· ∈ cone Z v) (fun x => ‖f x‖) (fun _ => v^2491)
    (fun x hx => hin x hx.left hx.right)
  obtain ⟨B, hB, K⟩ := standardize (· ∈ Dia.slab \ cone Z v) (fun x => ‖f x‖) (fun _ => 1)
    (fun x hx => hout x hx.left (hx.mono fun ⟨h, g⟩ e => g ⟨h, e⟩))
  have e := ((hv.and H).and K).mono fun ⟨⟨hv, h⟩, k⟩ =>
      integral_split hZ (mul_nonneg hA (abs_nonneg _)) (mul_nonneg hB (abs_nonneg _)) hv h k
  refine (norm_cost e).trans (.add ?_ ?_)
  · aprice [hv]
  · aprice [hv]

/-! ## Estimating the resonance integral -/

/--
Legs with localization estimates for a high-low test.

* Low wave `h`, high waves `b`, `c`. Low-low solution `p`, low-high `q`.
* `v` is the 1/1000 power of the high frequency. `W` is a crude
  upper budget allowed for the legs.

* `low`: low wave is negligible near the folded Z-ray.
* `high`: high wave is negligible outside that region.
* `size`, `once`, `twice`: high wave profile: amplitude gain of v^250;
  each derivative costs v^1000.
-/
structure Dance (Z : Delay.Tw) (v W : Hy ℝ) (h b c p q : Hy TDisk) : Prop extends Rider Z v p where
  pos : Ev (1 ≤ v)
  budget : v^71 ≲ W
  hn : Ev (Ward.Normal h)
  bn : Ev (Ward.Normal b)
  cn : Ev (Ward.Normal c)
  qn : Ev (Ward.Normal q)
  hw : TNorm 3 h ≲ W
  bw : TNorm 3 b ≲ W
  cw : TNorm 3 c ≲ W
  qw : TNorm 3 q ≲ W
  low (x : Hy (V 4)) : Ev (x ∈ box) → Ev (narrow Z v x) → jnorm 2 h x ≲ (W^6)⁻¹
  high (x : Hy (V 4)) : Ev (x ∈ box) → Ev (¬narrow Z v x) → jnorm 2 c x ≲ (W^6)⁻¹
  size : TNorm 0 c ≲ v^250
  once : TNorm 1 b ≲ v^1250
  twice : TNorm 2 b ≲ v^2250

section
variable {u : Hy TDisk} {x : Hy (V 4)} (hx : Ev (x ∈ box))

lemma dag_minus : ‖dag u x‖ ≲ ‖u x‖ :=
  (norm_cost (.of_forall (barM.le_opNorm _))).trans (.const_mul ‖barM‖ .rfl)

lemma vote_bound (g : Hy TDisk) :
    ‖vote (dag u) g x‖ ≲ (defZ x ^ 4)⁻¹ * (‖u x‖ * ‖g x‖) := by
  have h := (pair_cost (dag u x) (g x)).trans (.mul dag_minus .rfl)
  have he : ‖vote (dag u) g x‖ ≲ |(defZ x ^ 4)⁻¹| * ‖EE.pair (dag u x) (g x)‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_smul ..).le)
  exact he.trans (.mul (by aprice []) h)

lemma vote_add {g f : Hy TDisk} {A : Hy ℝ}
    (hg : ‖vote (dag u) g x‖ ≲ A) (hf : ‖vote (dag u) f x‖ ≲ A) :
    ‖vote (dag u) (g + f) x‖ ≲ A := by
  simp only [vote, Pi.add_apply, EE.pair_add, smul_add]
  exact add_cost hg hf

include hx

lemma fresh (h : Ev (Ward.Normal u)) : Ev (niceM u x) :=
  (h.and hx).mono fun ⟨h, hx⟩ => h.nice x hx.1

lemma third [Collar.Theory] (h : Ev (Ward.Normal u))
    {W : Hy ℝ} (hw : TNorm 3 u ≲ W) :
    fee u x ≲ defZ x ^ 3 * W :=
  (leg_fee h hx le_rfl (by decide)).trans (.mul .rfl hw)

lemma shallow : defZ x ≲ 1 :=
  .of_le (hx.mono fun hx => defZ_nonneg.mpr hx.1) (.of_forall (z_le_one _))

lemma zeroth (h : Ev (Ward.Normal u)) :
    ‖u x‖ ≲ TNorm 0 u := norm_cost ((h.and hx).mono fun ⟨h, hx⟩ =>
  (norm_le_jnorm 0 _ _).trans (h.toTLocal.jnorm_le_TNorm 0 x hx.1))

end

namespace Dance

variable {Z : Delay.Tw} {v W : Hy ℝ} {h b c p q : Hy TDisk}
  (d : Dance Z v W h b c p q)
include d

lemma wealth : 1 ≲ W := by aprice [d.large, d.budget]

section
variable [Collar.Theory] {x : Hy (V 4)} (hx : Ev (x ∈ box))
include hx

omit [Collar.Theory] in
lemma tiny (hn : Ev (¬narrow Z v x)) :
    ‖c x‖ ≲ (W^6)⁻¹ :=
  fee_value.trans ((fee_rough hx).trans (d.high x hx hn))

lemma c3 : ‖c x‖ ≲ defZ x ^ 3 * W :=
  fee_value.trans (third hx d.cn d.cw)

lemma cross : ‖c x‖ * fee h x ≲ defZ x ^ 3 / W^5 := by
  by_cases hn : Ev (narrow Z v x)
  · have a : fee h x ≲ (W^6)⁻¹ := (fee_rough hx).trans (d.low x hx hn)
    aprice [a, d.c3 hx]
  · aprice [d.tiny hx (ev_not.mpr hn), third hx d.hn d.hw]

variable [FG.Theory]

lemma contact : ‖vote (dag c) (N h h b) x‖ ≲ 1 := by
  refine (vote_bound _).trans ?_
  aprice [n_cost hx (fresh hx d.hn) (fresh hx d.hn) (fresh hx d.bn),
    third hx d.hn d.hw, third hx d.bn d.bw, d.cross hx, shallow hx, d.wealth]

lemma exchange : ‖vote (dag c) (Ward.M q h) x‖ ≲ 1 := by
  refine (vote_bound _).trans ?_
  aprice [m_cost hx (fresh hx d.qn) (fresh hx d.hn),
    third hx d.qn d.qw, d.cross hx, shallow hx, d.wealth]

variable [RaysAPI]

lemma outside (hn : Ev (¬narrow Z v x)) :
    ‖vote (dag c) (Ward.M (residual Z v p) b) x‖ ≲ 1 := by
  -- Pay wall cost using half a c; other half pays all powers of W.
  refine (vote_bound _).trans ?_
  aprice [m_cost hx (d.nice hx) (fresh hx d.bn), d.c3 hx, d.tiny hx hn,
    third hx d.bn d.bw, d.crude hx, d.budget, d.wealth, shallow hx]

lemma inside (hn : Ev (narrow Z v x)) :
    ‖vote (dag c) (Ward.M (residual Z v p) b) x‖ ≲ v^2491 := by
  have m : ‖Ward.M (residual Z v p) b x‖ ≲ defZ x ^ 4 * v^2241 := by
    obtain ⟨h0, h1⟩ := d.sharp hx hn
    refine m_split hx (d.nice hx) (fresh hx d.bn) ?_ ?_
    · aprice [h0, leg_fee d.bn hx (by decide) (le_refl 2), d.twice]
    · aprice [h1, leg_tip d.bn hx, d.once, d.large]
  refine (vote_bound _).trans ?_
  aprice [m, zeroth hx d.cn, d.size]

end

/-- The cubic integral after gauge absorption is lower order. -/
lemma tally_error [RaysAPI] [Collar.Theory] [FG.Theory] :
    ‖tally h h b (dag c) (residual Z v p) q q‖ ≲ v^1000 := by
  refine resonance_bound d.valid d.pos _ ?_ ?_
  · intro x hs hn
    have hx := hs.mono (fun hs => slab_box hs)
    have a : 1 ≲ v^2491 := by aprice [d.large]
    have e := (d.exchange hx).trans a
    exact vote_add (vote_add (vote_add ((d.contact hx).trans a) (d.inside hx hn)) e) e
  · intro x hs hn
    have hx := hs.mono (fun hs => slab_box hs)
    exact vote_add (vote_add (vote_add (d.contact hx) (d.outside hx hn))
      (d.exchange hx)) (d.exchange hx)

end Dance

/-! ## Identifying the gauge jump

Jump is (up to an error from the cutoff near bounces)
`-1/2` times the integral of the null-null component of p.
This is the main term of the delay. The low leg itself is so
small near the ray that it does not affect the delay calculation.

Here errors bounded by ordinary constants suffice.
-/

lemma std_one {α : Type*} (p : Hy (α → Prop)) (f : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲ 1) :
    ∃ C : ℝ, Ev (∀ x, p x → f x ≤ C) := by
  obtain ⟨C, -, e⟩ := standardize p f (fun _ => 1) h
  exact ⟨C, e.mono fun e x hx => by simpa using e x hx⟩

abbrev halfLow (p : TDisk) := (2:ℝ)⁻¹ • ReT p

lemma half_value (p : TDisk) (x) :
    halfLow p x = (2:ℝ)⁻¹ • realM (p x) := rfl

lemma cutoff [RaysAPI] {Z v p} (hZ : Valid Z) (hp : Ward.Normal p) (he : dag p = p) (t) :
    (ride Z v p).rate t + sound Z (halfLow p) t =
      sound Z (halfLow (residual Z v p)) t := by
  simp only [ride, tour, sound, half_value, residual_center hZ hp he, map_smul,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  change -_ * ((vel Z t ⬝ᵥ realM _ *ᵥ vel Z t)/2) + _ = _
  ring

lemma sound_half [RaysAPI] {Z} (hZ : Valid Z) {u : Hy TDisk} {t : Hy ℝ}
    (ht : Ev (t ∈ window)) (hu : ‖u (center Z t)‖ ≲ 1) :
    ‖sound Z (halfLow u) t‖ ≲ 1 := by
  have h : ‖halfLow u (center Z t)‖ ≲ 1 := by
    simp only [half_value, norm_smul]
    exact Bound.const_mul _ ((norm_cost (.of_forall (realM.le_opNorm _))).trans (.const_mul _ hu))
  refine (norm_cost (.of_forall (norm_dotProduct_le ..))).trans ?_
  have m := norm_cost (.of_forall (norm_mulVec_le (halfLow u (center Z t)) (vel Z t)))
  aprice [m, h, vel_bound hZ ht]

lemma center_narrow (Z) {v : Hy ℝ} (hv : Ev (1 ≤ v)) (t : Hy ℝ) :
    Ev (narrow Z v (center Z t)) :=
  hv.mono fun hv => by
    have := zero_le_one.trans hv
    rw [narrow, center_time, sub_self, norm_zero]
    positivity

namespace Rider

variable [RaysAPI] [Collar.Theory]
variable {Z : Delay.Tw} {v : Hy ℝ} {p : Hy TDisk} (r : Rider Z v p) (hv : Ev (1 ≤ v))
include r hv

lemma near_cutoff {t : Hy ℝ} (ht : Ev (t ∈ window)) :
    ‖(ride Z v p).rate t + sound Z (halfLow p) t‖ ≲ 1 := by
  have hx := ht.mono (center_box Z)
  have a := (r.sharp hx (center_narrow Z hv t)).1
  exact (sound_half r.valid ht (a.trans (by aprice [shallow hx, hv]))).congr
    ((r.normal.and r.real).mono fun ⟨hp, he⟩ => congrArg norm (cutoff r.valid hp he t).symm)
    (.of_forall rfl)

lemma jump_raw [Ray.FlowTheory]
    (hp : Ev (Ray.Coeff (doubled (halfLow p)))) :
    rtEnergy Z / 2 * (ride Z v p).jump + Ray.delay1 (doubled (halfLow p)) 0 (ray Z 0) ≲ 1 := by
  obtain ⟨C, h⟩ := std_one (· ∈ window)
    (fun t => ‖(ride Z v p).rate t + sound Z (halfLow p) t‖)
    (fun _ ht => r.near_cutoff hv ht)
  simp only [delay_eq r.valid, ← mul_add, Gauge.jump, Gauge.clock]
  apply Bound.const_mul
  apply Bound.of_at (C * |2 * π - 0|)
  filter_upwards [r.good, hp, h] with i hg hp h
  have hs := continuous_sound r.valid _ hp.toRegular.continuous
  rw [abs_one, mul_one, ← intervalIntegral.integral_add
    (hg.cd_rate.continuous.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le (by positivity : 0 ≤ 2 * π)]
  exact fun x hx => h x ⟨hx.1.le, hx.2⟩

end Rider

lemma probe_small [RaysAPI] [DoubleTheory] [Ray.TaylorTheory] {Z} (hZ : Valid Z) :
    ∃ C, ∀ {g}, Delay.Normal g → ∀ j ε,
      (∀ t ∈ window, jnorm 1 g (center Z t) ≤ ε) →
      |Ray.delay2 (doubled g) j 0 (ray Z 0) - Ray.delay1 j 0 (ray Z 0)| ≤ C * ε^2 := by
  obtain ⟨C, -, h⟩ := Ray.TaylorTheory.probe _ (rtEnergy Z) hZ.energy_pos
  obtain ⟨B, hb⟩ := DoubleTheory.bounds 1
  refine ⟨C * B^2, fun {g} hg j ε he => ?_⟩
  have ev : EvenDisk g := HalfDisk.quiet ⟨hg.smooth, hg.symm⟩ hg.quiet
  rw [mul_assoc, ← mul_pow]
  refine h (ev.coeff hg.per) _ _ _ ⟨(hZ.onRay 0).energy.ge, (hZ.onRay 0).energy.le⟩ _ ?_
  rw [zero_add]
  intro t ht
  rw [point_foot hZ]
  exact (hb.at_incl (by decide) ev _).trans (mul_le_mul_of_nonneg_left (he t ht) hb.pos.le)

namespace Dance

variable {Z : Delay.Tw} {v W : Hy ℝ} {h b c p q : Hy TDisk}
  (d : Dance Z v W h b c p q)
include d

lemma sparse {t : Hy ℝ} (ht : Ev (t ∈ window)) :
    jnorm 1 (ReT h) (center Z t) ≲ 1 := by
  have hx := ht.mono (center_box Z)
  have a := d.low _ hx (center_narrow _ d.pos t)
  refine (Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_).trans
    (.const_mul ‖realM‖ (a.trans (by aprice [d.wealth])))
  exact (d.hn.and hx).mono fun ⟨hh, hx⟩ => (jnorm_mono (show 1 ≤ 2 by decide)).trans
    (jnorm_clm_comp realM ((hh.smooth _ hx.1).of_le (finite_le _)))

variable [OptNorm] [Delay.API] [RaysAPI] [DoubleTheory] [Ray.TaylorTheory]
  {x : Hy GravOsc}
  (hi : Ev (Delay.Input x (ReT h) (halfLow p)))
include hi

lemma reading :
    2 * qOpt * (expect Z x x).re - Ray.delay1 (doubled (halfLow p)) 0 (ray Z 0) ≲ 1 := by
  obtain ⟨C, hC⟩ := std_one (· ∈ window) (fun t => jnorm 1 (ReT h) (center Z t)) (fun _ => d.sparse)
  obtain ⟨A, hA⟩ := probe_small d.valid
  apply Bound.of_at (A * C^2)
  filter_upwards [hi, hC] with i hi hc
  rw [← hi.delay2 (d.valid.onRay 0), abs_one, mul_one]
  exact hA hi.fst _ C hc

variable [Delay.SymbolAPI] [Ray.FlowTheory] [Collar.Theory]

lemma jump :
    ‖(rtEnergy Z : ℂ) / 2 * (ride Z v p).jump + 2 * qOpt * expect Z x x‖ ≲ 1 := by
  have raw := d.toRider.jump_raw d.pos (hi.mono fun hi => hi.snd.coeff)
  have e : rtEnergy Z / 2 * (ride Z v p).jump + 2 * qOpt * (expect Z x x).re ≲ 1 :=
    (raw.add (d.reading hi)).congr (.of_forall (by intro; abel)) (.of_forall rfl)
  refine (norm_cost ?_).trans (show |rtEnergy Z / 2 * (ride Z v p).jump +
      2 * qOpt * (expect Z x x).re| ≲ 1 by aprice [e])
  filter_upwards [hi] with i hi
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [Delay.expect_re _ hi.state.rapid]

end Dance

/-! ## Comparing the two formulas -/

variable [OptNorm] [SecNorm]

def testEnergy (y y' : GravOsc) : ℂ := ip2 y' (Grav.energy y)

/-- Difference between the quartic and its calibration prediction.
No powers of frequency normalized out yet. -/
def defect (Z : Delay.Tw) (y y' x x' : GravOsc) : ℂ :=
  2 * actualB y x y' x' -
    qOpt / (rtEnergy Z : ℂ) * testEnergy y y' * expect Z x x'

omit [OptNorm] [SecNorm] in
lemma mul_cost {A B : Hy ℝ} {z w : Hy ℂ}
    (hz : ‖z‖ ≲ A) (hw : ‖w‖ ≲ B) :
    ‖z * w‖ ≲ A * B := by
  simp only [norm_mul]
  exact hz.mul hw

omit [OptNorm] [SecNorm] in
lemma scale_cost (a : ℂ) {B : Hy ℝ} {z : Hy ℂ} (hz : ‖z‖ ≲ B) : ‖a * z‖ ≲ B := by
  simp only [norm_mul]
  exact hz.const_mul _

abbrev lowLeg (a : TDisk) : TDisk := a + dag a

/-- Main high-low estimate, on the diagonal in the low wave.
The error is O(high frequency); the main term has an extra
factor of the low frequency. -/
lemma Dance.compare
    [Delay.API] [Delay.SymbolAPI] [RaysAPI] [DoubleTheory] [Ray.FlowTheory] [Ray.TaylorTheory]
    [Collar.Theory] [FG.Theory] [WAction.Theory] [ProbeTheory]
    {Z : Delay.Tw} {v W : Hy ℝ} {a b c p q : Hy TDisk} {x y y' : Hy GravOsc}
    (d : Dance Z v W (lowLeg a) b c p q)
    (ha : Ev (Note x a)) (hb : Ev (Note y b)) (hc : Ev (Note y' c))
    (hp : Ev (PairLeg (lowLeg a) (lowLeg a) p))
    (hq : Ev (PairLeg (lowLeg a) b q))
    (he : ‖testEnergy y y'‖ ≲ v^1000) :
    ‖defect Z y y' x x‖ ≲ v^1000 := by
  obtain ⟨μ, hμ, hf⟩ := ProbeTheory.flux
  have e : ‖8 * μ * actualB y x y' x + (ride Z v p).jump * μ * testEnergy y y'‖ ≲ v^1000 := by
    refine d.tally_error.congr ?_ (.of_forall rfl)
    filter_upwards [d.good, ha, hb, hc, hp, hq] with i hg ha hb hc hp hq
    exact congrArg norm (absorb_flux hg hf ha hb hc hp hq)
  have hi : Ev (Delay.Input x (ReT (lowLeg a)) (halfLow p)) := by
    filter_upwards [ha, hp, d.real] with i ha hp hr
    exact ProbeTheory.input ha hp hr
  have j := mul_cost (d.jump hi) he
  simp only [one_mul] at j
  refine (sub_cost (scale_cost (4*μ)⁻¹ e) (scale_cost (2*(rtEnergy Z : ℂ))⁻¹ j)).congr
    (.of_forall ?_) (.of_forall rfl)
  intro
  apply congrArg norm
  have h : (rtEnergy Z : ℂ) ≠ 0 := by exact_mod_cast d.valid.energy_pos.ne'
  unfold defect
  field_simp
  ring

end

open ADS.Tree
open scoped ComplexConjugate

/-! ## Localized waves

From here we use the metric packet representatives to supply
the localization estimates needed above. The index of both
packets tends to infinity; we can use the ultrapower index itself.
This will give the limit precisely along an allowed filter in
`Tree.IsCalibrated`.
-/

abbrev index : Hy ℕ := UIdx.index
abbrev base : Hy ℝ := index
abbrev freq (p : ℕ) : Hy ℝ := Diamond.n p index

lemma climb : Near atTop index := near_atTop.mpr ev_index

lemma grow : Near atTop base := tendsto_natCast_atTop_atTop.comp climb.tendsto

lemma one_base : Ev (1 ≤ base) := near_atTop.mp grow 1

lemma infinite : 1 ≺ base := by
  rintro ⟨C, -, h⟩
  obtain ⟨i, hc, h⟩ := ((near_atTop.mp grow (C+1)).and h).exists
  rw [abs_one, mul_one] at h
  linarith only [hc, h, le_abs_self (@base i)]

lemma base_mono {k m : ℕ} (h : k ≤ m) : base^k ≲ base^m :=
  .of_le (.of_forall (by intro; unfold base; positivity))
    (one_base.mono fun hb => pow_le_pow_right₀ hb h)

lemma base_mul (k m : ℕ) : base^k * base^m ≲ base^(k+m) := by simp only [pow_add]; exact .rfl

abbrev smear (Z : Delay.Tw) (p : ℕ) : Hy (V 4 → ℝ) :=
  Diamond.weight Z (freq p) 1

abbrev pitch (p k : ℕ) : Hy ℝ := (freq p)^((k:ℝ) + 0.25)

def years (p k : ℕ) : ℕ := 2*p*(k+1)

lemma pitch_years (p k) : pitch p k ≲ base^(years p k) := by
  apply Bound.of_abs_le
  filter_upwards [one_base] with i hb
  have h : 1 ≤ base^(2*p) := one_le_pow₀ hb
  change |(base^(2*p))^((k:ℝ)+0.25)| ≤ _
  rw [years, pow_mul _ (2*p), ← Real.rpow_natCast _ (k+1)]
  simp only [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h) _)]
  apply Real.rpow_le_rpow_of_exponent_le h
  norm_num

/-- Packet estimate for a metric, with large powers of the
localization weight allowed in the estimate. -/
def Focus (Z : Delay.Tw) (p : ℕ) (a : Hy TDisk) : Prop :=
  ∀ (k N : ℕ) (x : Hy (V 4)), Ev (x ∈ tube) →
    jnorm k a x * smear Z p x ^ N ≲ pitch p k

lemma smear_pos (Z p) (x : Hy (V 4)) : Ev (0 ≤ smear Z p x) :=
  .of_forall (by
    intro
    have : 0 ≤ freq p := pow_nonneg (Nat.cast_nonneg _) _
    simp only [smear, Diamond.weight, sub_self, mul_zero, add_zero]
    positivity)

namespace Focus

variable {Z : Delay.Tw} {p : ℕ} {a : Hy TDisk} (ha : Focus Z p a)
include ha

/-- Wherever the localization weight (squared) already grows at least
like the index, the field is negligible. -/
lemma spill {x : Hy (V 4)} (hx : Ev (x ∈ tube)) (hw : base ≲ smear Z p x ^ 2)
    (k R : ℕ) : jnorm k a x ≲ (base^R)⁻¹ := by
  have h := (ha k (2 * (years p k + R)) x hx).trans (pitch_years p k)
  simp only [pow_mul] at h
  have h' := (Bound.mul (.rfl (x := jnorm k a x)) (hw.pow (years p k + R))).trans h
  simp only [pow_add] at h'
  have nz (n : ℕ) : Ev (base^n ≠ 0) :=
    one_base.mono fun h => pow_ne_zero n (zero_lt_one.trans_le h).ne'
  aprice [h', nz (years p k), nz R]

lemma norm (k) : TNorm k a ≲ pitch p k := by
  obtain ⟨C, hC, h⟩ := standardize (· ∈ tube) (jnorm k a) (fun _ => pitch p k)
    (fun x hx => by simpa only [pow_zero, mul_one] using ha k 0 x hx)
  refine Bound.of_at C ?_
  filter_upwards [h] with i h
  rw [abs_of_nonneg (TNorm_nonneg ..)]
  exact TNorm_le (by positivity) h

lemma rough (k) : TNorm k a ≲ base ^ years p k :=
  (ha.norm k).trans (pitch_years p k)

variable (hna : Ev (Ward.Normal a))
include hna

lemma map (L : CM 4 →L[ℝ] CM 4) : Focus Z p (fun x => L (a x)) := by
  intro k N x hx
  have e : jnorm k (fun x => L (a x)) x ≲ jnorm k a x :=
    (Bound.of_le (.of_forall (jnorm_nonneg ..))
      ((hna.and hx).mono fun ⟨hna, hx⟩ => jnorm_clm_comp L
        ((hna.smooth _ hx).of_le (finite_le _)))).trans (.const_mul _ .rfl)
  exact (e.mul .rfl).trans (ha k N x hx)

lemma add {b : Hy TDisk} (hb : Focus Z p b) (hnb : Ev (Ward.Normal b)) :
    Focus Z p (a+b) := by
  intro k N x hx
  refine (Bound.of_le ?_ ?_).trans ((ha k N x hx).add (hb k N x hx))
  · exact (smear_pos ..).mono fun h => mul_nonneg (jnorm_nonneg ..) (pow_nonneg h _)
  filter_upwards [hx, hna, hnb, smear_pos Z p x] with i hx ha hb h
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (jnorm_add
    ((ha.smooth _ hx).of_le (finite_le _)) ((hb.smooth _ hx).of_le (finite_le _)))
      (pow_nonneg h _)

end Focus

/-- State with such a representative. -/
def Pulse (Z : Delay.Tw) (p : ℕ) (x : Hy GravOsc) : Prop :=
  ∃ a : Hy TDisk, Ev (Note x a) ∧ Focus Z p a

namespace Pulse

variable {Z : Delay.Tw} {p : ℕ} {x x' : Hy GravOsc}

lemma fast (h : Pulse Z p x) : Ev (Rapid x) := by
  obtain ⟨_, ha, -⟩ := h
  exact ha.mono fun ha => ha.state.rapid

lemma of_contracts [EdgeTheory] {s : ℕ → GravOsc} (h : Diamond.Contracts s Z p) :
    Pulse Z p (s index) := by
  obtain ⟨a, ha, hbound⟩ := exists_note h
  refine ⟨a index, .of_forall (ha _), fun k N x hx => ?_⟩
  obtain ⟨C, -, hC⟩ := hbound k N
  refine (Bound.of_le ((smear_pos ..).mono fun h => mul_nonneg (jnorm_nonneg ..) (pow_nonneg h _)) ?_).trans
    (.const_mul C .rfl)
  filter_upwards [climb.tendsto.eventually hC, hx] with i h hx using h x hx

variable [SecNorm] [ProbeTheory]

lemma add (h : Pulse Z p x) (h' : Pulse Z p x') : Pulse Z p (x+x') := by
  obtain ⟨a, ha, fa⟩ := h
  obtain ⟨b, hb, fb⟩ := h'
  exact ⟨a+b, (ha.and hb).mono (fun ⟨h, g⟩ => ProbeTheory.note_add h g),
    fa.add (ha.mono fun h => h.toNormal) fb (hb.mono fun h => h.toNormal)⟩

lemma smul (h : Pulse Z p x) (c : ℂ) : Pulse Z p (c • x) := by
  obtain ⟨a, ha, fa⟩ := h
  refine ⟨c • a, ha.mono (fun ha => ProbeTheory.note_smul c ha), ?_⟩
  have g := fa.map (ha.mono fun h => h.toNormal) (c • ContinuousLinearMap.id ℝ (CM 4))
  simp only [smul_apply, ContinuousLinearMap.id_apply] at g
  exact g

end Pulse

/-! ## Centers and separation -/

lemma stereo_sp (z : ESU) :
    sp (ESU.stereo z) = (1 + ESU.z z)⁻¹ • imQ z.2.1 := by
  have e (t : ℝ) (v : V 3) : sp (vecT t v) = v := by funext i; fin_cases i <;> rfl
  rw [ESU.stereo_apply, e]
  change ((1+1*ESU.z z)⁻¹ • imQ z.2.1) = _
  rw [one_mul]

lemma center_sp (Z t) : sp (center Z t) = Diamond.path Z t := by
  have h (z : ESU) : imQ (ESU.mirror z).2.1 = imQ z.2.1 := by
    funext i
    fin_cases i <;> exact neg_neg _
  change sp (foldDisk (point Z t)) = (1 + |ESU.z (point Z t)|)⁻¹ • imQ (point Z t).2.1
  rw [foldDisk]
  split_ifs with hz
  · rw [stereo_sp, abs_of_nonneg hz]
  · rw [stereo_sp, ESU.z_mirror, h, abs_of_neg (not_le.mp hz)]

def gap (Z : Delay.Tw) (x : V 4) := ‖sp x - Diamond.path Z (x 0)‖

lemma narrow_gap (Z v x) : narrow Z v x ↔ gap Z x ≤ (v^499)⁻¹ := by
  rw [narrow_iff, center_sp]; rfl

lemma gap_le (Z p) (x : Hy (V 4)) :
    freq p ^ (0.49995 : ℝ) * gap Z x ≲ smear Z p x := by
  simp only [smear, Diamond.weight, sub_self, mul_zero, add_zero, gap]
  refine .of_le (.of_forall ?_) (.of_forall (le_add_of_nonneg_left zero_le_one))
  intro
  have : 0 ≤ freq p := pow_nonneg (Nat.cast_nonneg _) _
  positivity

/-! Choose the high frequency to be `index^(2*fast d)`,
the low frequency `index^2`. -/
abbrev fast (d : ℕ) := 500 * d
abbrev gear (d : ℕ) : Hy ℝ := base^d

section
variable {d : ℕ} (hd : 1 ≤ d)

lemma freq_fast [Ultra.UIdx] : freq (fast d) = gear d ^ 1000 := by
  simp only [gear, freq, fast, Diamond.n, base, ← pow_mul]
  congr 1
  omega

lemma gear_pos : Ev (1 ≤ gear d) :=
  one_base.mono (fun h => one_le_pow₀ h)

include hd

lemma base_gear : base ≲ gear d := by
  simpa only [pow_one] using base_mono hd

lemma gear_large : 1 ≺ gear d :=
  infinite.trans_bound (base_gear hd)

variable {Z L : Delay.Tw} {x : Hy (V 4)}

lemma far (hx : Ev (¬ narrow Z (gear d) x)) :
    base ≲ smear Z (fast d) x ^ 2 := by
  have a := gap_le Z (fast d) x
  simp only [freq_fast] at a
  have b : Ev ((gear d ^ 499)⁻¹ ≤ gap Z x) :=
    hx.mono fun h => le_of_not_ge (mt (narrow_gap ..).mpr h)
  refine (base_gear hd).trans ?_
  have pos : Ev (1 ≤ gear d) := gear_pos
  aprice [a, b, pos]

def Separate (Z L : Delay.Tw) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ‖Diamond.path Z t - Diamond.path L t‖

lemma far_low (sep : Separate Z L) (hx : Ev (narrow Z (gear d) x)) :
    base ≲ smear L 1 x ^ 2 := by
  obtain ⟨c, hc, h⟩ := sep
  have sm : gap Z x ≺ 1 := by
    have u := norm_cost (hx.mono fun g => (narrow_gap ..).mp g)
    exact u.trans_strict (by aprice [gear_large hd])
  have big : Ev (c/2 ≤ gap L x) := by
    filter_upwards [sm.lt_mul (half_pos hc)] with i hi
    rw [abs_one, mul_one, gap, abs_norm, norm_sub_rev] at hi
    unfold gap
    linarith only [h (x 0), hi,
      norm_sub_le_norm_sub_add_norm_sub (Diamond.path Z (x 0)) (sp x) (Diamond.path L (x 0))]
  have a : (base^2) ^ (0.49995 : ℝ) * gap L x ≲ smear L 1 x :=
    gap_le L 1 x
  aprice [a, big, one_base, hc]

end

/-! ## Choosing the power separation -/

lemma norm3 {u} (h : Ward.Normal u) : TNorm 3 u ≤ TNorm 4 u :=
  TNorm_le (TNorm_nonneg ..) fun _ hx =>
    (jnorm_mono (by decide : 3 ≤ 4)).trans (h.toTLocal.jnorm_le_TNorm _ _ hx)

/-- Number of derivatives in a crude bound for pair solutions. -/
def Loss (k : ℕ) : Prop :=
  ∀ {Z L n m} {a b : Hy TDisk}, Ev (OpenLeg a) → Ev (OpenLeg b) →
    Focus Z n a → Focus L m b →
    ∃ p : Hy TDisk, Ev (PairLeg a b p) ∧
      TNorm 3 p ≲ base ^ (years n k + years m k) ∧
      (Ev (dag a = a) → Ev (dag b = b) → Ev (dag p = p))

lemma loss [SecNorm] [ProbeTheory] : ∃ k, Loss k := by
  obtain ⟨k, C, -, h⟩ := ProbeTheory.pair
  refine ⟨k, fun ha hb fa fb => ?_⟩
  obtain ⟨p, hp⟩ := ev_exists.mp ((ha.and hb).mono fun ⟨a, b⟩ => h a b)
  refine ⟨p, hp.left, ?_, fun ha => ev_imp.mp (ev_imp.mp hp.right.right ha)⟩
  have e := Bound.of_le (.of_forall (TNorm_nonneg ..))
    (hp.mono fun hp => (norm3 hp.1.toNormal).trans hp.2.1)
  exact e.trans (((Bound.const_mul C (fa.rough k)).mul (fb.rough k)).trans (base_mul ..))

lemma real_leg (a) : dag (lowLeg a) = lowLeg a := by
  funext x
  apply Matrix.ext
  intro i j
  simp [lowLeg, dag, add_comm]

lemma low_focus [SecNorm] [ProbeTheory] {L m} {a : Hy TDisk}
    (ha : Ev (OpenLeg a)) (fa : Focus L m a) :
    Ev (OpenLeg (lowLeg a)) ∧ Focus L m (lowLeg a) := by
  have g := ha.mono (fun h => ProbeTheory.open_dag h)
  have h := ha.mono (fun h => h.toNormal)
  have f := fa.map h barM
  exact ⟨ha.mono (fun h => ProbeTheory.open_add h (ProbeTheory.open_dag h)),
    fa.add (b := dag a) h f (g.mono fun h => h.toNormal)⟩

/-- Meshes needed to absorb all error terms. d is the exponent
for gear (small power of high frequency); R prices large expenses. -/
structure Mesh (k d R : ℕ) : Prop where
  ge : 200 ≤ d
  loss : Loss k
  lowPair : years 1 k + years 1 k ≤ d
  budget : d*71 ≤ R
  low : years 1 3 ≤ R
  high : years (fast d) 3 ≤ R
  mixed : years 1 k + years (fast d) k ≤ R

lemma mesh [SecNorm] [ProbeTheory] : ∃ k d R, Mesh k d R := by
  obtain ⟨k, h⟩ := loss
  let d := 200 + (years 1 k + years 1 k)
  exact ⟨k, d, d*71 + years 1 3 + years (fast d) 3 + years 1 k + years (fast d) k,
    by constructor <;> first | exact h | omega⟩

lemma sharp (d) : pitch (fast d) 0 ≲ gear d ^ 250 ∧
    pitch (fast d) 1 ≲ gear d ^ 1250 ∧ pitch (fast d) 2 ≲ gear d ^ 2250 := by
  have gp := gear_pos (d := d)
  simp only [pitch, freq_fast]
  exact ⟨by aprice [gp], by aprice [gp], by aprice [gp]⟩

variable {k d R : ℕ} {Z L : Delay.Tw} {x x' y y' : Hy GravOsc}

namespace Mesh

lemma one (h : Mesh k d R) : 1 ≤ d := (by decide : 1 ≤ 200).trans h.ge

lemma fast_ge (h : Mesh k d R) : 100000 ≤ fast d :=
  Nat.mul_le_mul_left 500 h.ge

lemma dance [SecNorm] [ProbeTheory] (h : Mesh k d R)
    (hZ : Delay.Valid Z) (sep : Separate Z L)
    {a b c : Hy TDisk} (ha : Ev (OpenLeg a)) (hb : Ev (OpenLeg b)) (hc : Ev (OpenLeg c))
    (fa : Focus L 1 a) (fb : Focus Z (fast d) b) (fc : Focus Z (fast d) c) :
    ∃ p q : Hy TDisk, Ev (PairLeg (lowLeg a) (lowLeg a) p) ∧ Ev (PairLeg (lowLeg a) b q) ∧
      Dance Z (gear d) (base^R) (lowLeg a) b c p q := by
  obtain ⟨hg, fg⟩ := low_focus ha fa
  obtain ⟨p, hp, fp, r⟩ := h.loss hg hg fg fg
  obtain ⟨q, hq, fq, -⟩ := h.loss hg hb fg fb
  exact ⟨p, q, hp, hq, {
      valid := hZ
      large := gear_large h.one
      normal := hp.mono fun h => h.toNormal
      real := r (.of_forall (real_leg _)) (.of_forall (real_leg _))
      cost := fp.trans (base_mono h.lowPair)
      pos := gear_pos
      budget := by simpa only [pow_mul] using base_mono h.budget
      hn := hg.mono fun h => h.toNormal
      bn := hb.mono fun h => h.toNormal
      cn := hc.mono fun h => h.toNormal
      qn := hq.mono fun h => h.toNormal
      hw := (fg.rough 3).trans (base_mono h.low)
      bw := (fb.rough 3).trans (base_mono h.high)
      cw := (fc.rough 3).trans (base_mono h.high)
      qw := fq.trans (base_mono h.mixed)
      low _ hx hn := by
        simpa only [pow_mul] using fg.spill hx.left (far_low h.one sep hn) 2 (R*6)
      high _ hx hn := by
        simpa only [pow_mul] using fc.spill hx.left (far h.one hn) 2 (R*6)
      size := (fc.norm 0).trans (sharp d).1
      once := (fb.norm 1).trans (sharp d).2.1
      twice := (fb.norm 2).trans (sharp d).2.2 }⟩

end Mesh

section
variable [OptNorm] [SecNorm] [Delay.SymbolAPI]

/-! ## Polarization in the low leg -/

section
variable [BulkTheory] {u u' w v v' : GravOsc}

omit [OptNorm] [Delay.SymbolAPI] in
lemma bulk_left (hv : Rapid v) (hv' : Rapid v') (hu : Rapid u) (hu' : Rapid u') (hw : Rapid w) (c : ℂ) :
    actualB v (u + c • u') v' w = actualB v u v' w + c * actualB v u' v' w := by
  have h := BulkTheory.quartic
  rw [h.swap hv (hu.add (hu'.smul c)) hv' hw, h.add hu (hu'.smul c) hv hv' hw,
    h.smul c hu' hv hv' hw, h.swap hu hv hv' hw, h.swap hu' hv hv' hw]

omit [OptNorm] [Delay.SymbolAPI] in
lemma bulk_right (hv : Rapid v) (hv' : Rapid v') (hw : Rapid w) (hu : Rapid u) (hu' : Rapid u') (c : ℂ) :
    actualB v w v' (u + c • u') = actualB v w v' u + conj c * actualB v w v' u' := by
  have h := BulkTheory.quartic
  rw [h.herm hv hw hv' (hu.add (hu'.smul c)), bulk_left hv' hv hu hu' hw c,
    map_add, map_mul, ← h.herm hv hw hv' hu, ← h.herm hv hw hv' hu']

lemma defect_left (hv : Rapid v) (hv' : Rapid v') (hu : Rapid u) (hu' : Rapid u') (hw : Rapid w) (c : ℂ) :
    defect Z v v' (u + c • u') w = defect Z v v' u w + c * defect Z v v' u' w := by
  unfold defect
  rw [bulk_left hv hv' hu hu' hw c, Delay.expect_add Z hu (hu'.smul c) hw,
    Delay.expect_smul Z hu' hw c]
  ring

lemma defect_right (hv : Rapid v) (hv' : Rapid v') (hw : Rapid w) (hu : Rapid u) (hu' : Rapid u') (c : ℂ) :
    defect Z v v' w (u + c • u') = defect Z v v' w u + conj c * defect Z v v' w u' := by
  unfold defect
  rw [bulk_right hv hv' hw hu hu' c, Delay.expect_add_right Z hw hu (hu'.smul c),
    Delay.expect_smul_right Z hw hu' c]
  ring

def diag (Z : Delay.Tw) (v v' u : GravOsc) := defect Z v v' u u

lemma cross_term (hv : Rapid v) (hv' : Rapid v') (hu : Rapid u) (hu' : Rapid u')
    (c : ℂ) (hc : c * conj c = 1) :
    diag Z v v' (u + c • u') - diag Z v v' u - diag Z v v' u' =
      conj c * defect Z v v' u u' + c * defect Z v v' u' u := by
  unfold diag
  rw [defect_left hv hv' hu hu' (hu.add (hu'.smul c)) c, defect_right hv hv' hu hu hu' c,
    defect_right hv hv' hu' hu hu' c, mul_add, ← mul_assoc c (conj c), hc]
  ring

open Complex (I)

lemma polarize (hv : Rapid v) (hv' : Rapid v') (hu : Rapid u) (hu' : Rapid u') :
    (1/2) * ((diag Z v v' (u + (1:ℂ) • u') - diag Z v v' u - diag Z v v' u') +
      I * (diag Z v v' (u + I • u') - diag Z v v' u - diag Z v v' u')) =
    defect Z v v' u u' := by
  rw [cross_term hv hv' hu hu' 1 (by simp), cross_term hv hv' hu hu' I (by simp),
    Complex.conj_I, map_one]
  linear_combination (defect Z v v' u' u - defect Z v v' u u') / 2 * Complex.I_sq

end

section
variable [Delay.API] [RaysAPI] [DoubleTheory] [Ray.FlowTheory] [Ray.TaylorTheory]
  [Collar.Theory] [FG.Theory] [WAction.Theory] [ProbeTheory]
variable (h : Mesh k d R) (hZ : Delay.Valid Z) (sep : Separate Z L)
  (hy : Pulse Z (fast d) y) (hy' : Pulse Z (fast d) y')
  (he : ‖testEnergy y y'‖ ≲ freq (fast d))
include h hZ sep hy hy' he

lemma Mesh.diagonal (hx : Pulse L 1 x) :
    ‖diag Z y y' x‖ ≲ freq (fast d) := by
  obtain ⟨a, ha, fa⟩ := hx
  obtain ⟨b, hb, fb⟩ := hy
  obtain ⟨c, hc, fc⟩ := hy'
  obtain ⟨_, _, hp, hq, g⟩ := h.dance hZ sep (ha.mono fun h => h.toOpenLeg)
    (hb.mono fun h => h.toOpenLeg) (hc.mono fun h => h.toOpenLeg) fa fb fc
  simp only [freq_fast] at he ⊢
  exact g.compare ha hb hc hp hq he

lemma Mesh.bound [BulkTheory] (hx : Pulse L 1 x) (hx' : Pulse L 1 x') :
    ‖defect Z y y' x x'‖ ≲ freq (fast d) := by
  have hd {u : Hy GravOsc} (hu : Pulse L 1 u) := h.diagonal hZ sep hy hy' he hu
  have b (c : ℂ) := sub_cost (sub_cost (hd (hx.add (hx'.smul c))) (hd hx)) (hd hx')
  refine (scale_cost (1/2) (add_cost (b 1) (scale_cost Complex.I (b Complex.I)))).congr
    ?_ (.of_forall rfl)
  filter_upwards [hy.fast, hy'.fast, hx.fast, hx'.fast] with i a b c d
  exact congrArg norm (polarize a b c d)

end

end

/-! ## Normalizing -/

lemma energy_price {z : Hy ℂ} {e : ℂ} (p : ℕ)
    (h : Near (𝓝 e) (z / freq p)) : ‖z‖ ≲ freq p := by
  have a : Ev (‖z / freq p‖ ≤ ‖e‖ + 1) :=
    h.tendsto.norm.eventually (ge_mem_nhds (lt_add_one _))
  apply Bound.of_at (‖e‖+1)
  filter_upwards [a, one_base] with i hi hb
  have hf : 0 < freq p := pow_pos (zero_lt_one.trans_le hb) _
  rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hf.ne'),
    ← abs_norm z] at hi

lemma negligible {u : Hy ℂ} {p : ℕ} (hu : ‖u‖ ≲ freq p) :
    Near (𝓝 (0:ℂ)) (u / (freq p * (base:ℂ)^2)) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    ((Asymptotics.isLittleO_one_iff ℝ).mp (Little.littleO (StrictBound.little ?_)))
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real]
  aprice [hu, infinite]

lemma probe_scale [Ultra.UIdx] (p) :
    (probeScale p index : ℂ)^2 = freq p * (base:ℂ)^2 := by
  simp only [probeScale, freq, Diamond.n, base]
  push_cast
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma Mesh.limit
    [OptNorm] [SecNorm] [Delay.API] [Delay.SymbolAPI] [RaysAPI] [DoubleTheory]
    [Ray.FlowTheory] [Ray.TaylorTheory] [Collar.Theory] [FG.Theory]
    [WAction.Theory] [ProbeTheory] [BulkTheory]
    (h : Mesh k d R) (hZ : Delay.Valid Z) (sep : Separate Z L)
    (hy : Pulse Z (fast d) y) (hy' : Pulse Z (fast d) y')
    (hx : Pulse L 1 x) (hx' : Pulse L 1 x') {A B : ℂ}
    (ha : Near (𝓝 A) (testEnergy y y' / freq (fast d)))
    (hb : Near (𝓝 B) (expect Z x x' / (base:ℂ)^2)) :
    Near (𝓝 (qOpt / (rtEnergy Z : ℂ) * A * B))
      (2 * actualB y x y' x' / (probeScale (fast d) index : ℂ)^2) := by
  have small := negligible (h.bound hZ sep hy hy' (energy_price _ ha) hx hx')
  have ht := small.tendsto.add ((ha.tendsto.const_mul (qOpt / (rtEnergy Z : ℂ))).mul hb.tendsto)
  rw [zero_add] at ht
  refine ht.congr fun i => ?_
  rw [defect, probe_scale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-! ## Calibration -/

abbrev highLeg (C : Pr) (ξ : V 4) (p : ℕ) (s : Bool) : Hy GravOsc :=
  high (mirror s C.1) (mirror s ξ) p index

abbrev slowLeg (C : Pr) (s : Bool) : Hy GravOsc :=
  low (mirror s C.2) index

abbrev mode (ξ z : V 4) : ℝ := Delay.symbol (0, ξ) (z, 0)

lemma radii (C : Pr) (ξ : V 4) :
    ‖Delay.crossX (0, ξ) (C.2, 0)‖ = rx C ξ ∧
    ‖Delay.crossY (0, ξ) (C.2, 0)‖ = ry C ξ := by
  have hz : Spin.asSpin 0 = 0 := by funext i; fin_cases i <;> rfl
  simp only [Delay.crossX, Delay.crossY, hz, dotProduct_zero, zero_sub, norm_div, norm_neg, rx, ry]
  norm_num

section
variable [Delay.SymbolAPI]

lemma mode_phase (ξ) (t z) : mode ξ (Spin.phase t z) = mode ξ z := by
  have he : (Spin.phase t z, (0:V 4)) = Delay.rtPhase t (z, 0) := by
    rw [Delay.rtPhase]
    simp only [(lin_phase t).map_zero]
  unfold mode
  rw [he, Delay.symbol_comm, Delay.symbol_phase, Delay.symbol_comm]

lemma mode_scale (ξ) (r : ℝ) (z) : mode ξ (r • z) = r^2 * mode ξ z := by
  have he : (r • z, (0:V 4)) = r • (z, (0:V 4)) := by simp
  unfold mode
  rw [he, Delay.symbol_comm, Delay.symbol_smul, Delay.symbol_comm]

end

section
variable {C : Pr} {ξ : V 4} (h : ProbeOK C ξ)
include h

lemma valid : Delay.Valid (0, ξ) :=
  Delay.valid_right (fun hz => (Packet.pairing_pos h.rad_ne).ne' (by rw [hz, pairing_zero]))

lemma mode_nonzero_args :
    Delay.crossX (0, ξ) (C.2, 0) ≠ 0 ∧ Delay.crossY (0, ξ) (C.2, 0) ≠ 0 :=
  ⟨norm_pos_iff.mp (by rw [(radii C ξ).1]; exact h.xpos),
    norm_pos_iff.mp (by rw [(radii C ξ).2]; exact h.ypos)⟩

lemma mode_value :
    mode ξ C.2 = Pack.Bessel.f (rx C ξ) (ry C ξ) := by
  rw [mode, Delay.symbol, ite_eq_left (mode_nonzero_args h), (radii C ξ).1, (radii C ξ).2]

lemma mode_cont [Delay.SymbolAPI] : ContinuousAt (mode ξ) C.2 := by
  obtain ⟨ha, hb⟩ := mode_nonzero_args h
  exact (Delay.continuousAt_symbol ha hb).comp
    (f := fun z => ((0, ξ), (z, 0)))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt

lemma lead_high [PacketAPI] {p : ℕ} (hp : 2 ≤ p) (s : Bool) :
    Near (𝓝 (if s then 0 else (rtEnergy (0, ξ) : ℂ)))
      (testEnergy (highLeg C ξ p false) (highLeg C ξ p s) / freq p) := by
  have e : rtEnergy (0, ξ) = pairing ξ ξ / 4 := by simp [rtEnergy, pairing_pi]
  rw [e]
  simp only [freq, Diamond.n, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact climb.map (Packet.high_energy hp h.hor h.reg.fst h.rad_ne s)

variable [EdgeTheory] [Diamond.ProbeAPI]

lemma pulse_low (s) : Pulse (C.2, 0) 1 (slowLeg C s) :=
  .of_contracts (Diamond.contracts_low h.reg.snd s)

lemma pulse_high {p} (hp : 100000 ≤ p) (s) :
    Pulse (0, ξ) p (highLeg C ξ p s) :=
  .of_contracts (Diamond.contracts_high hp h.hor h.rad_ne s)

lemma lead_low [Delay.SymbolAPI] [PacketAPI] (s : Bool) :
    Near (𝓝 (if s then 0 else (mode ξ C.2 : ℂ)))
      (expect (0, ξ) (slowLeg C false) (slowLeg C s) / (base:ℂ)^2) := by
  have hw := Packet.low_weighted (Delay.integrable_horizon ξ) (mode_phase ξ)
    (fun r _ => mode_scale ξ r) h.reg.snd (mode_cont h) s
  refine (climb.map hw).tendsto.congr' ?_
  filter_upwards [(pulse_low h false).fast, (pulse_low h s).fast] with i hx hy
  rw [Delay.horizon ξ hx hy, base, Complex.ofReal_natCast]
  rfl

omit [EdgeTheory] [Diamond.ProbeAPI] in
lemma value [OptNorm] [RaysAPI] (s : Signs) :
    qOpt / (rtEnergy (0, ξ) : ℂ) *
      (if s.1 then 0 else (rtEnergy (0, ξ) : ℂ)) *
      (if s.2 then 0 else (mode ξ C.2 : ℂ)) =
    if s = noFlips then ((qOpt * Pack.Bessel.f (rx C ξ) (ry C ξ) : ℝ) : ℂ) else 0 := by
  have hn : (rtEnergy (0, ξ) : ℂ) ≠ 0 := by
    exact_mod_cast (valid h).energy_pos.ne'
  rw [mode_value h]
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [noFlips, div_mul_cancel₀ _ hn]

end

public theorem make [OptNorm] [SecNorm]
    [Delay.API] [Delay.SymbolAPI] [RaysAPI]
    [DoubleTheory] [Ray.FlowTheory] [Ray.TaylorTheory]
    [Collar.Theory] [FG.Theory] [WAction.Theory]
    [ProbeTheory] [BulkTheory] [EdgeTheory]
    [Diamond.ProbeAPI] [PacketAPI] :
    ProbeAPI where
  calibrated := by
    intro C ξ h s
    obtain ⟨k, d, R, m⟩ := mesh
    have hp : 2 ≤ fast d := (by decide : 2 ≤ 100000).trans m.fast_ge
    refine ⟨fast d, hp, map (@index) uf, inferInstance, climb, ?_⟩
    have ht := m.limit (valid h) (Diamond.path_sep h)
      (pulse_high h m.fast_ge false) (pulse_high h m.fast_ge s.1)
      (pulse_low h false) (pulse_low h s.2)
      (lead_high h hp s.1) (lead_low h s.2)
    rw [ProbeLimit, tendsto_map'_iff, ← value h]
    exact ht

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Probe.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe
