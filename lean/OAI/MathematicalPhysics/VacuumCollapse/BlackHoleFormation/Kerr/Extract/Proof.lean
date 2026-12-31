module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.KillAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Extract.Compactness
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.LinTest
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Rate
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.SampleNorm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Applying the extraction theorem

We instantiate `Extract.Stage.System` by the two-solution error difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

/-!
## Every shadow vanishes

Pass the equations (approximate stationary linear tests) and the feedback law
to the limit, then use ancient rigidity. Linearity and discrete time-translation
invariance are crucial. We do not need separate compactness for the parameter rate,
since it is determined by the feedback.
-/

section
namespace Kerr.Extract.Stage

open SmoothBranching.Ultra SmoothBranching.CEFE Kerr.Gauge SmoothBranching.CEFE.Gauge Ancient Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology ContDiff
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

def input (a : V 4 → Frm TAlg) (w : V 4 → Two LorAlg)
    (v : ℝ → V 4) (z : V 4) : TestInput :=
  (((a z, fderiv ℝ a z), w z), v (z 0))

structure System [Ctrl] (S : Stage) (a : Hy (V 4 → Frm TAlg)) (w : Hy (V 4 → Two LorAlg))
    (v : Hy (ℝ → V 4)) : Prop where
  lower : 1 / 2 < S.a
  upper : S.a ≤ 2 / 3
  order : 20 ≤ S.k
  pa : S.Prepared a
  pw : S.Prepared w
  thin : S.Thin w (fun r => r ^ (-23 / 8 : ℝ))
  drive {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ m, ∀ z ∈ S.box δ m, Play a v (tick m) z)
  test (δ : ℝ) (hδ : 0 < δ) (y : V 3) (i j : Fin 4) :
    Often fun m A => A ≲ 1 → ∀ z : Hy (V 4), Ev (z ∈ S.box δ m) → Ev (sp z = y) →
      ‖linTest y i j (input a w v z)‖ ≺₀ S.ε * A / W (z 0)

namespace System
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

variable {S : Stage}

private def contract (z : V 4) : Frm TAlg →L[ℝ] TAlg :=
  LinearMap.toContinuousLinearMap {
    toFun a := ∑ i, Thread.X z i • a i
    map_add' a a' := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm _ r] }

private lemma snap [UIdx] (b : S.Frame) (a : V 4 → Frm TAlg) (j : ℕ) :
    snapshot (b.photo j a) (-tick j) =
      b.observe j (fun n => snapshot a (tick (n - j))) := by
  funext y i
  rw [b.observe_apply, b.observe_apply, snapshot, Frame.photo, b.observe_apply]
  refine b.observe_congr fun n hn => ?_
  rw [shift, ← tx_add, zero_add, tick_sub (Kernel.after_mem.mp hn).2, sub_eq_add_neg]
  rfl

variable [Ctrl] {a : Hy (V 4 → Frm TAlg)} {w : Hy (V 4 → Two LorAlg)}
  {v : Hy (ℝ → V 4)} (h : S.System a w v) (b : S.Frame)
include h

private lemma exact_feedback {j : ℕ} {z : V 4} (hz : z ∈ b.patch j) :
    Ev (
      b.photo j (fun y => v (y 0)) z =
        bump (z 0 - -tick j) • Ctrl.measure (snapshot (b.photo j a) (-tick j)) ∧
      contract z (b.photo j a z) =
        feed (z 0 - -tick j) z (snapshot (b.photo j a) (-tick j))) := by
  filter_upwards [b.supp, h.drive hz.1.2.1] with _ hs hd
  let L := bump (z 0 - -tick j) • Ctrl.measure
  have step (n) (hn : n ∈ (b.K.after j).s) :
      v (shift n z 0) = L (snapshot a (tick (n - j))) ∧
      contract z (a (shift n z)) = feed (z 0 - -tick j) z (snapshot a (tick (n - j))) := by
    have ht := b.translate hs (b.win hz) hn
    have he : shift n z 0 - tick (n - j) = z 0 - -tick j := by
      rw [shift_time, tick_sub (Kernel.after_mem.mp hn).2]; ring
    have h := hd (n - j) (shift n z)
      ⟨ht, by rw [shift_x]; exact ⟨le_rfl, hz.1.2.2.le⟩⟩
    rw [Play, he, Thread.X_stationary (shift_sp n z), feed_stationary _ (shift_sp n z)] at h
    exact h
  rw [snap]
  constructor
  · rw [← LinearMap.smul_apply, ← b.observe_lm]
    exact b.observe_congr fun n hn => (step n hn).1
  · rw [← b.photo_map, ← b.observe_lm]
    exact b.observe_congr fun n hn => (step n hn).2

private lemma belt_rad (t : ℝ) {y : V 3} (hy : y ∈ belt 0.01) :
    x (tx t y) ∈ Ioo 0.2 S.a := by
  rw [belt, mem_ofPred] at hy
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  rw [x_tx]
  constructor <;> linarith only [hl, hu, h.lower]

private lemma snap_small {j : ℕ} {t : ℝ} (ht : t < b.θ) (hj : t ∈ beat j)
    {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ y ∈ belt 0.01,
      let f := snapshot (b.photo j a) t - snapshot (b.shadow a) t
      ContDiffAt ℝ 2 f y ∧ jnorm 2 f y ≤ δ) := by
  refine ev_forall'.mpr fun y => ev_imp.mpr fun hy => ?_
  have h2 : 2 ≤ S.k := (by decide : 2 ≤ 20).trans h.order
  have hp {u} (hu : u ∈ belt 0.01) : tx t u ∈ b.past :=
    ⟨ht, (Ioo_subset_Ioo (by norm_num) le_rfl) (h.belt_rad t hu)⟩
  have hm {u} (hu : u ∈ belt 0.01) : tx t u ∈ b.patch j := ⟨b.past_region (hp hu), hj⟩
  obtain ⟨u, hu, lim⟩ := (isCompact_belt _).exists_near hy
  have hx : Near (𝓝[b.patch j] (tx t u)) (tx t y) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim.map_nhds (continuous_const.tx continuous_id).continuousAt,
      hy.mono fun hy => hm hy⟩
  have lim' := (b.coherent h.pa).near_jnorm_sub (b.region_nhds (hp hu)) (hm hu) hx
  filter_upwards [lim'.mem (Iic_mem_nhds hδ), hy,
      b.photo_smooth h.pa (by norm_num : (0 : ℝ) < 0.2)] with _ hl hy hs
  have hc := (hs j _ (b.win (hm hy)) (Ioo_subset_Icc_self (h.belt_rad t hy))).1
  have hc' : ContDiffAt ℝ 2 (b.photo j a - b.shadow a) (tx t y) :=
    (hc.of_le (by decide)).sub ((b.shadow_cd h.pa (hp hy)).of_le (Nat.cast_le.mpr h2))
  exact ⟨cd_snapshot hc',
    (jnorm_snapshot (n := 2) hc').trans ((jnorm_mono h2).trans hl)⟩

private lemma near_read {j : ℕ} {t : ℝ} (ht : t < b.θ) (hj : t ∈ beat j)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Snapshot →ₗ[ℝ] E)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ (α : Snapshot) (r : ℝ),
      (∀ y ∈ belt 0.01, ContDiffAt ℝ 2 α y) →
      (∀ y ∈ belt 0.01, jnorm 2 α y ≤ r) →
        ‖L α‖ ≤ C * r) :
    Near (𝓝 (L (snapshot (b.shadow a) t))) (L (snapshot (b.photo j a) t)) := by
  obtain ⟨C, hC, hb⟩ := hb
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [h.snap_small b ht hj (div_pos (half_pos hδ) hC)] with _ hs
  rw [dist_eq_norm, ← map_sub]
  refine (hb _ _ (fun y hy => (hs y hy).1) (fun y hy => (hs y hy).2)).trans_lt ?_
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self hδ

variable [CtrlLow]

private lemma feedback {j : ℕ} {z : V 4} (hz : z ∈ b.past) (hj : z 0 ∈ beat j) :
    Near (𝓝 (mkRate (b.shadow a) (z 0))) (b.photo j (fun y => v (y 0)) z) ∧
      Play (b.shadow a) (mkRate (b.shadow a)) (-tick j) z := by
  have ht := hj.1.trans_lt hz.1
  have hb : -tick j ∈ beat j := ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩
  have hp : z ∈ b.patch j := ⟨b.past_region hz, hj⟩
  have he := h.exact_feedback b hp
  have htick : IsTick (-tick j) := ⟨-(j : ℤ), by simp [tick]⟩
  refine ⟨?_, mkRate_eq _ htick hj, ?_⟩
  · rw [mkRate_eq _ htick hj]
    obtain ⟨C, hC, hm⟩ := CtrlLow.bound
    have lim := h.near_read b ht hb Ctrl.measure
      ⟨C, hC, fun α r ha hr => (hm α r ha hr).1⟩
    exact (lim.tendsto.const_smul _).congr' (he.mono fun h => h.1.symm)
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((b.near_shadow h.pa hp).map_nhds (contract z).continuous.continuousAt)
      (h.near_read b ht hb _ (feed_bound _ z)) he.right

private lemma near_input {j : ℕ} {z : V 4} (hz : z ∈ b.past) (hj : z 0 ∈ beat j) :
    Near (𝓝 (input (b.shadow a) (b.shadow w) (mkRate (b.shadow a)) z))
      (b.photo j (input a w v) z) := by
  have hp : z ∈ b.patch j := ⟨b.past_region hz, hj⟩
  have hd := b.near_fderiv h.pa ((by decide : 1 ≤ 20).trans h.order) hz hj
  unfold input
  simp only [Frame.photo_pair]
  exact (((b.near_shadow h.pa hp).tendsto.prodMk_nhds hd).prodMk_nhds
    (b.near_shadow h.pw hp)).prodMk_nhds (h.feedback b hz hj).1

private lemma shadow_test {z : V 4} (hz : z ∈ b.past) (i j : Fin 4) :
    linTest (sp z) i j (input (b.shadow a) (b.shadow w) (mkRate (b.shadow a)) z) = 0 := by
  let L := linTest (sp z) i j
  obtain ⟨k, hk⟩ := b.exists_patch (b.past_region hz)
  have small : Near (𝓝 0) (b.photo k (fun u => L (input a w v u)) z) := by
    refine b.photo_near (b.win hk) ?_
    majorize [h.test (x z) hz.2.1 (sp z) i j] with m A hm hA u ht he
    apply hm hA u _ he
    filter_upwards [ht, he] with _ ht he
    refine ⟨ht, ?_⟩
    rw [show x u = x z by rw [x, he]; rfl]
    exact ⟨le_rfl, hz.2.2.le⟩
  simp only [Frame.photo_map] at small
  exact tendsto_nhds_unique ((h.near_input b hz hk.2).map_nhds L.continuous.continuousAt) small

private lemma error :
    Error b.θ S.a (b.shadow a) (b.shadow w) (mkRate (b.shadow a)) :=
  have hk : (20 : ℕ∞ω) ≤ S.k := Nat.cast_le.mpr h.order
  error_of_test
    (fun _ hz => ((b.shadow_cd h.pa hz).of_le hk).contDiffWithinAt)
    (fun _ hz => ((b.shadow_cd h.pw hz).of_le hk).contDiffWithinAt)
    ((mkRate_cd _).of_le (by decide)).contDiffOn
    (fun _ hz => h.shadow_test b hz)

variable [KillAPI]

private lemma vanishing :
    EqOn (b.shadow a) 0 b.past ∧ EqOn (b.shadow w) 0 b.past := by
  have inner : InnerBound b.θ S.a (b.shadow a) := by
    intro l _ hl _
    obtain ⟨C, _, hc⟩ := b.shadow_bound h.pa hl
    exact ⟨C, fun z hz hx => (norm_le_jnorm ..).trans (hc z hz hx.1)⟩
  have outer : OuterBound b.θ S.a (b.shadow w) := by
    obtain ⟨C, _, hc⟩ := b.shadow_thin h.pw h.thin
    refine ⟨1 / 8, by norm_num, C, fun z hz hx => ?_⟩
    simpa only [abs_of_pos (Real.rpow_pos_of_pos hz.2.1 _)] using hc z hz hx
  have drive (t) (ht : IsTick t) :
      OnBeat b.past (b.shadow a) (mkRate (b.shadow a)) t := by
    intro z hz hj
    obtain ⟨k, rfl⟩ := ht.neg_nat (hj.1.trans_lt (hz.1.trans_le b.phase.2))
    exact (h.feedback b hz hj).2
  have hv := KillAPI.zero h.lower h.upper (h.error b) inner outer drive
  exact ⟨fun z hz => (hv z hz).1, fun z hz => (hv z hz).2.1⟩

theorem improve : S.Better a ∧ S.Better w :=
  ⟨h.pa.better_of_zero (fun b => (h.vanishing b).1),
    h.pw.better_of_zero (fun b => (h.vanishing b).2)⟩

end System

end Kerr.Extract.Stage
end

/-! ## The nonlinear difference -/

section
namespace Kerr.Extract
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

open SmoothBranching.CEFE SmoothBranching.Ultra Kerr.Gauge SmoothBranching.CEFE.Gauge Ancient Stage Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology ContDiff
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable (c : Ctx) (t : c.d.Time)

private def stage : Stage where
  a := 0.50001
  hi := by norm_num
  T := t.val
  k := c.N - 25
  ε := c.ε
  pos := .of_forall c.pos

section Domain

private def edge : Hy ℝ := c.d.tube.b c.d.top

private lemma edge_small : Near (𝓝 0) (edge c) :=
  near_zero_iff.mpr (little_one_iff.mp c.wall)

private lemma inside [UIdx] {δ : ℝ} (hδ : edge c ≤ δ) {m : ℕ} :
    (stage c t).box δ m ⊆ c.d.zone.set := by
  intro z hz
  have hs := slab_subset hz.1
  have ht := hs.2.trans t.mem.2
  exact ⟨⟨hs.1, ht⟩, (c.d.good.b_mono ht).trans (hδ.trans hz.2.1),
    by rw [c.inner]; exact hz.2.2⟩

private abbrev Point (d : Drum) := ∀ [UIdx], d.zone.Loc

variable {z : Hy (V 4)} {δ : ℝ} {m : Hy ℕ} {b : Bool}

private lemma viaPoint (hz : Ev (z ∈ c.d.zone.set))
    (F G : Hy (V 4 → ℝ))
    (h : ∀ q : Point c.d, Ev (q.val = z) → F q.val ≲{b} G q.val) :
    F z ≲{b} G z := by
  let q : Point c.d := c.d.zone.loc z
  have he : Ev (q.val = z) := hz.mono fun hz =>
    congrArg Subtype.val (c.d.zone.loc_val ⟨z, hz⟩)
  refine Rel.pre ?_ ((h q he).trans ?_)
  · exact Bound.of_ev_eq (he.mono fun he => congrArg F he.symm)
  · exact Bound.of_ev_eq (he.mono fun he => congrArg G he)

private lemma viaBox (hδ : 0 < δ) (hz : Ev (z ∈ (stage c t).box δ m))
    (F G : Hy (V 4 → ℝ))
    (h : ∀ q : Point c.d, Ev (q.val = z) → Ev (q.val 0 ∈ slab t.val m) →
      1 ≲ x q.val → F q.val ≲{b} G q.val) :
    F z ≲{b} G z := by
  have hd := (edge_small c).mem (Iic_mem_nhds hδ)
  refine viaPoint c (filter_all _i => inside c t ¡hd ¡hz) F G (fun q he => ?_)
  have hq : Ev (q.val ∈ (stage c t).box δ m) := filter_all _i => ¡he ▸ ¡hz
  apply h q he hq.left
  have hx := hq.right.left
  ugrow [hδ, hx]

private lemma inBox (q : Point c.d) (ht : Ev (q.val 0 ∈ slab t.val m)) (hx : 1 ≲ x q.val) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (q.val ∈ (stage c t).box δ m) := by
  obtain ⟨C, hC, h⟩ := hx
  refine ⟨1 / C, by positivity, ?_⟩
  filter_upwards [ht, h] with _ ht h
  rw [abs_one, abs_of_pos (c.d.good.x_pos q.property)] at h
  exact ⟨ht, (div_le_iff₀' hC).mpr h, q.property.2.2.trans_eq c.inner⟩

end Domain

section Jets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Reading (N : ℕ) (b : Bool) (j : Jet c.d.zone E) :=
  Often fun m A => ∀ q : Point c.d,
    Ev (q.val 0 ∈ slab t.val m) → 1 ≲ x q.val →
    Jet.PCap q (N - 25) b j (c.ε * A / W (q.val 0))

variable {f : Hy (V 4 → E)} {j : Jet c.d.zone E}
  (hf : ∀ [UIdx], Zone.Represents j.run f)
include hf

private lemma prepare
    (seed : ∀ q : Point c.d, Ev (q.val 0 = 0) → 1 ≲ x q.val →
      Jet.PCap q c.N true j c.ε)
    (low : Reading c t (c.N + 1) false j) :
    (stage c t).Prepared f where
  smooth hδ :=
    ((edge_small c).mem (Iic_mem_nhds hδ)).mono fun hd _ z hz =>
      hf.cd ⟨z, inside c t hd hz⟩
  budget := by
    have hk : (stage c t).k + 1 = c.N + 1 - 25 := by
      have := c.large
      change c.N - 25 + 1 = _
      omega
    majorize [low] with m A hm δ hδ z hz
    rw [hk]
    refine viaBox (b := false) c t hδ hz (jnorm _ f) (fun y => c.ε * A / W (y 0)) ?_
    exact fun q _ ht hx => (Jet.pcap_iff_jnorm (.of_forall hf)).mp (hm q ht hx)
  start z ht hx := by
    have hz : Ev (z ∈ (stage c t).box (x z) 0) := by
      refine .of_forall ?_
      intro
      refine ⟨?_, le_rfl, hx.2.le⟩
      rw [ht, mem_slab, tick_zero]
      exact ⟨le_rfl, by norm_num, t.mem.1⟩
    refine viaBox (b := true) c t hx.1 hz (jnorm _ f) (fun _ => c.ε) (fun q he _ hx => ?_)
    have h := seed q (he.mono fun he => by rw [he, ht]) hx
    exact (Jet.pcap_iff_jnorm (.of_forall hf)).mp (fun l hl => h l (hl.trans (Nat.sub_le ..)))

private lemma reading (h : (stage c t).Better f) :
    Reading c t c.N true j := by
  unfold Better at h
  majorize [h] with m A hm q ht hx
  obtain ⟨δ, hδ, hq⟩ := inBox c t q ht hx
  exact (Jet.pcap_iff_jnorm (.of_forall hf)).mpr (hm δ hδ q.val hq)

omit hf in
private lemma value {q : Point c.d} {k : ℕ} {b : Bool} {r : Hy ℝ}
    (h : Jet.PCap q k b j r) {v : Hy E} (e : ∀ [UIdx], v = j q) :
    ‖v‖ ≲{b} r := by
  simp only [e]
  exact h [] (Nat.zero_le _)

end Jets

private abbrev da : Hy (V 4 → Frm TAlg) := c.s.h.errA - c.s'.h.errA
private abbrev dw : Hy (V 4 → Two LorAlg) := c.s.h.errW - c.s'.h.errW
private abbrev dv : Hy (ℝ → V 4) := deriv c.s.h.p - deriv c.s'.h.p

private lemma rep_a [UIdx] : Zone.Represents c.err.a.run (da c) :=
  ⟨fun q => (c.s.represents_errA.cd q).sub (c.s'.represents_errA.cd q), fun _ => rfl⟩

private lemma rep_w [UIdx] : Zone.Represents c.err.w.run (dw c) :=
  ⟨fun q => (c.s.represents_errW.cd q).sub (c.s'.represents_errW.cd q), fun _ => rfl⟩

private lemma thin (h : c.err.Thin c.ε t) :
    (stage c t).Thin (dw c) (fun r => r ^ (-23 / 8 : ℝ)) := by
  refine ⟨edge c, edge_small c, ?_⟩
  majorize [h] with m A hm z hz
  refine viaPoint (b := false) c (hz.mono fun hz => inside c t le_rfl hz.1)
    (fun y => ‖dw c y‖) (fun y => c.ε * A / W (y 0) * x y ^ (-23 / 8 : ℝ)) (fun q he => ?_)
  exact hm q (filter_all _i => ¡he ▸ ¡hz.left.left) (filter_all _i => ¡he ▸ ¡hz.right)

private lemma timeDeriv [UIdx] (f : ℝ → V 4) (j : Jet c.d.zone (V 4))
    (h : Zone.Represents j.run (fun z => f (z 0))) (q : c.d.zone.Loc) :
    deriv f (q.val 0) = (j.P 0) q := by
  have hd := hasDerivAt_tx_left (f := fun z => f (z 0)) (x := sp q.val) (t := q.val 0) (by
    rw [tx_sp]; exact (h.cd q).differentiableAt (by simp))
  rw [tx_sp] at hd
  exact hd.deriv.trans ((h.P 0).eq q)

private lemma rate' [UIdx] (q : c.d.zone.Loc) :
    deriv c.s'.h.p (q.val 0) = (c.s'.err.p.P 0) q := by
  rw [← deriv_sub_const (show V 4 from c.s'.ref)]
  exact timeDeriv c _ _
    ⟨fun y => (c.s'.represents_p.cd y).sub contDiffAt_const, fun _ => rfl⟩ q

private lemma rate [UIdx] (q : c.d.zone.Loc) :
    deriv c.s.h.p (q.val 0) - deriv c.s'.h.p (q.val 0) = (c.err.p.P 0) q := by
  rw [← deriv_sub ((c.s.valid.cd_p q.property).differentiableAt (by simp))
    ((c.s'.valid.cd_p q.property).differentiableAt (by simp)), c.err_p]
  exact timeDeriv c _ _
    ⟨fun y => (c.s.represents_p.cd y).sub (c.s'.represents_p.cd y), fun _ => rfl⟩ q

private lemma param_small (h : c.s'.err.Param 1 true t) (q : Point c.d)
    (hq : Ev (q.val 0 ≤ t.val)) :
    ‖c.s'.h.p (q.val 0)‖ ≺₀ 1 := by
  have hle : Ev (‖c.s'.h.p (q.val 0)‖ ≤ ‖c.s'.err.p q‖ + ‖c.s'.ref‖) :=
    .of_forall (norm_le_norm_sub_add _ c.s'.ref)
  have hp : ‖c.s'.err.p q‖ ≺₀ 1 := h.val q hq
  ugrow [hle, hp, c.refTiny']

private lemma system [CartanAPI] [Ctrl] (hf : c.Feedback)
    (seed : c.err.Seed c.N c.ε)
    (low' : c.s'.err.Low (c.N + 60) 1 true t)
    (param' : c.s'.err.Param 1 true t)
    (low : c.err.Low (c.N + 1) c.ε false t)
    (param : c.err.Param c.ε false t)
    (far : c.err.Thin c.ε t) :
    (stage c t).System (da c) (dw c) (dv c) where
  lower := by norm_num [stage]
  upper := by norm_num [stage]
  order := by have := c.large; change 20 ≤ c.N - 25; omega
  pa := prepare c t (rep_a c) (fun q ht hx => (seed q ht hx).a)
    (Major.mono low fun _ _ h q ht hx => (h q ht hx).a)
  pw := prepare c t (rep_w c) (fun q ht hx => (seed q ht hx).w)
    (Major.mono low fun _ _ h q ht hx => (h q ht hx).w)
  thin := thin c t far
  drive hδ := by
    filter_upwards [(edge_small c).mem (Iic_mem_nhds hδ)] with _ hd m z hz
    obtain ⟨hl, hu, _⟩ := mem_slab.mp hz.1
    exact (hf.play m ⟨z, inside c t hd hz⟩ ⟨hl, hu⟩).self_of_nhds
  test δ hδ y i j := by
    majorize [low, low', param.slabs, param'.slabs] with m A h h' g g' ha z hz hy
    refine viaBox (b := true) c t hδ hz
      (fun u => ‖linTest y i j (input (da c) (dw c) (dv c) u)‖)
      (fun u => c.ε * A / W (u 0)) (fun q he ht hx => ?_)
    have hq := ht.mono fun ht => (slab_subset ht).2
    specialize h q ht hx
    specialize h' q ht hx
    specialize g q ht 0 0
    specialize g' q ht 0 0
    simp only [one_mul] at h' g'
    simp only [mul_div_assoc] at h g ⊢
    simp only [input, da, dw, dv, Pi.sub_apply, Rel]
    have hyq : Ev (sp q.val = y) := filter_all _i => ¡he ▸ ¡hy
    -- Avoid expensive full transparency during norm unification.
    with_reducible
      refine linTest_small c q.val y (.of_forall q.property) hyq (A / W (q.val 0)) ?_ ?_
        (param_small c t param' q hq) ?_ ?_ ?_ ?_ ?_ ?_ i j
    · have hw := ht.mono fun ht => Level.one_le_weight 3 (slab_subset ht).1
      ugrow [hw, ha]
    · have hp := param.val q hq
      rw [c.err_p] at hp
      exact hp
    · exact value c h.a rfl
    · exact value c h.w rfl
    · exact value c g (rate c q)
    · exact value c h'.a rfl
    · exact value c h'.w rfl
    · exact value c g' (rate' c q)

public theorem extract [CartanAPI] [Ctrl] [CtrlLow] [KillAPI] : ExtractAPI where
  improve c t hf seed low' param' low param far := by
    obtain ⟨ha, hw⟩ := (system c t hf seed low' param' low param far).improve
    majorize [reading c t (rep_a c) ha, reading c t (rep_w c) hw] with m A ha hw q ht hx
    exact ⟨ha q ht hx, hw q ht hx⟩

end Kerr.Extract
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Extract.extract
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
