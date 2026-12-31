module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Scoreboard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Memory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.ViscosityDetectorWithOneIngress


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.ActivationMemory

noncomputable section

open Set Filter _root_.MeasureTheory Analysis.AsymptoticField Chamber RegularStages PhysicalCascade
open Activation Main Tests Memory
open scoped FastCol FastNormed FastVector ContDiff

section
variable [Scale] [p : Params]

private abbrev B (i : ℕ) : ℝ := 10 * (jmax i : ℝ)

private lemma large [Separated p] {i} [Funded i] :
    cash 207 i ≤ B i ∧ B i ≤ 10 * cash 207 i := by
  have h : 2 ≤ cash 207 i := by bank
  change _ ≤ 10 * (⌊cash 207 i⌋₊ : ℝ) ∧ 10 * (⌊cash 207 i⌋₊ : ℝ) ≤ _
  constructor
  · linarith [Nat.lt_floor_add_one (cash 207 i)]
  · gcongr
    exact Nat.floor_le (scalePower_pos ..).le

private abbrev Hears (i) (w : Sequence) (t y) :=
  ∀ j < jmax i, cash 204.1 i ^ j * ‖w i (j + 1) t‖ ≤ scalePower y i

private abbrev beginAt : ℝ := 0.132

variable [Cuts]

private structure Pitch (i) (w : Sequence) : Prop where
  left (j) : j ≤ jmax i → ∀ t ≤ beginAt, w i j t = 0
  right (j) : j ≤ jmax i → w i j (release.seq i) = 0
  hears (t) : Hears i w t (p.S 207)
  prim (j) : j < jmax i → ∀ t, w i (j + 1) t = ∫ s in 0..t, w i j s

private lemma Cue.pitch {a b g w} (hc : Cue a b g w) : Ev i, Pitch i w := by
  obtain ⟨_, hw⟩ := hc.witness
  have h (t : RepresentativeSequence ℝ) : Ev i, Hears i w (t i) (p.S 207) :=
    hw.price t ((neg_nonpos.mpr (Real.log_nonneg (hc.lower _))).trans_lt (p.S_pos _))
  have ha : Ev i, ∀ t, Hears i w t (p.S 207) := holds_all.mpr h
  filter_upwards [seq_dates hc.dates, hw.support, ha, hw.prim] with i hd hs ha hp
  exact ⟨fun j hj t ht => hs j hj t fun ht' => not_le.mpr (by norm_num [beginAt])
    (hd.1.trans (ht'.1.trans ht)), fun j hj => hs j hj _ fun ht => hd.2.not_ge ht.2, ha, hp⟩

/-- Literal data (with linearization and fax outputs) for the memory estimate. -/
private structure Crew (i) (w : Sequence) (z : Movie) (f h : Lilt.Fax i) where
  H : Movie
  u : Movie
  F : VF
  live : Live i w z f h H u F
  pitch : Pitch i w
  timing : Timing i

namespace Crew

variable {i} {w : Sequence} {z : Movie} {f h : Lilt.Fax i} (c : Crew i w z f h)

private def d : Data :=
  ⟨beginAt, release.seq i, L i, vpow (-2) i, era i, c.H, Chamber.vel (L i) (base i c.H) c.u,
   c.u, z, c.F, fun j => w i j⟩

include c

private lemma ab : beginAt ≤ release.seq i :=
  (show beginAt ≤ Lilt.stop by norm_num [beginAt, Lilt.stop]).trans c.timing.long.le

private lemma price [Separated p] [Funded i] {t y} (hy : Hears i w t y) {Y}
    (hle : scalePower y i ≤ Y) :
    c.d.Price (B i) (jmax i) t Y := by
  intro j hj
  rw [pow_right_comm]
  refine le_trans ?_ ((hy _ hj).trans hle)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by bank [(large (i := i)).1, (large (i := i)).2]) _

private lemma prim {j} (hj : j < jmax i) :
    HasDerivR (c.d.P (j + 1)) (c.d.P j) c.d.J := by
  have ha : 0 ≤ beginAt := by norm_num [beginAt]
  have h : BRCOn (w i j) (Icc 0 (release.seq i)) :=
    ⟨fun t _ => ContinuousWithinAt.mono ((w i j).isCad.right t) inter_subset_right,
      ⟨_, fun t _ => (w i j).norm_apply_le t⟩⟩
  change HasDerivR (w i (j + 1)) _ _
  rw [funext (c.pitch.prim j hj)]
  exact (h.cont.hasDerivR_integral (h.intervalIntegrable (ha.trans c.ab))).mono
    (Icc_subset_Icc_left ha)

private lemma quiet [Chamber.SpeedJetTheory] :
    EqOn z 0 (Icc Lilt.start beginAt) := by
  have hs := c.live.sol.mono (Icc_subset_Icc_right (c.ab.trans
    (c.timing.more.trans c.timing.before).le))
  refine Chamber.linearized_unique (by norm_num [Lilt.start, beginAt]) hs
    ⟨hs.toSol, hs.reg₁, .zero, .congr_F .zero ?_⟩ c.live.start
  intro t ht
  simp [Chamber.force₁, Chamber.vel₁, Chamber.vel,
    inducedSpeed, change, play, profile, biotSavart_zero,
    c.pitch.left 0 (Nat.zero_le _) _ ht.2, lieTwo_op.zero_left]

section

private lemma solution :
    Material.Solution (L i) (vpow (-2) i) (era i) c.H
      (Chamber.vel (L i) (base i c.H) c.u) c.u := by
  have s := c.live.sol.mono c.timing.sub
  have hH : CxRPer ∞ (L i) c.H (era i) := s.reg.ambient
  refine ⟨s.pos, isOpen_Ioo, ordConnected_Ioo, ⟨?_, fun t ht => (hH.slice t ht).per⟩,
    s.cx, ?_, fun t ht => (c.live.quiet t ht).2, fun t ht => (c.live.quiet t ht).1, s.eqn⟩
  · intro t ht x
    exact (contDiffOn_infty.mpr fun k => (c.live.mild k).contDiffOn).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  · intro t _
    change c.H t + (1 : ℝ) • biotSavart (L i) (c.u t) = _
    rw [one_smul]
    rfl

variable [KernelTheory] [Separated p] [Funded i] [Chamber.SpeedJetTheory]

private lemma spec : Spec c.d (B i) (jmax i) := by
  obtain ⟨hh, hk⟩ := large (i := i)
  have hb : basic i ≤ B i := by bank [hh]
  have hco : fair i ≤ B i := by bank [hh]
  have hr : 2 / B i ≤ (fair i)⁻¹ := by bank [hh]
  have hj : c.d.J ⊆ era i :=
    Icc_subset_Ioo (by norm_num [d, beginAt, Lilt.start]) c.timing.more
  have hvel (t) (ht : t ∈ era i) (x) : JetBoundAt 1 1 1 (c.d.v t) x (B i) :=
    ((c.solution.smooth.1.cx.slice t ht).of_le (by per_order)).jetOn c.live.sol.pos x trivial
    |>.weaken ((c.live.price t ht).2.trans hb)
  have hf : SpatiallyPeriodic ∞ (L i) c.F :=
    ⟨contDiff_infty.mpr (fun k => contDiffOn_univ.mp (c.live.pipe.bill k).contDiffOn),
      c.live.pipe.per⟩
  refine {
    order := ?_
    large := rfl
    period := show 1 ≤ L i by bank
    period_le := show L i ≤ _ by bank [hh]
    visc := scalePower_pos ..
    visc_le := show vpow (-2) i ≤ _ by bank
    log := ?_
    ab := c.ab
    dur := sub_le_iff_le_add.mpr
      (((c.timing.more.trans c.timing.short).le).trans (by norm_num [d, beginAt]))
    past := ?_
    sol := c.solution
    response := ?_
    init := c.quiet ⟨by norm_num [d, beginAt, Lilt.start], le_rfl⟩
    vort t ht x := ((c.live.price t ht).1 x).trans hb
    vel t ht x := (hvel t ht x).norm_le
    grad t ht x := ((hvel t ht x).fderiv_le zero_lt_one le_rfl).trans_eq (div_one _)
    ambient := ((c.live.mild _).mono le_rfl le_rfl hr).weaken hco
    field := hf
    jets := ((c.live.pipe.bill _).mono le_rfl le_rfl hr).weaken hco
    price t _ := c.price (c.pitch.hears t) hh
    prim _ h := c.prim h
    left _ h := c.pitch.left _ h _ le_rfl
    right _ h := c.pitch.right _ h }
  · have : (10 : ℝ) ≤ jmax i := by bank [hh]
    exact_mod_cast this
  · refine le_trans ?_ (Real.exp_le_exp.mpr hh)
    change L i * _ / vpow (-2) i ≤ _
    bank [hk, hh]
  · refine Icc_subset_Ioo ?_ c.timing.more
    have hv : (B i)⁻¹ < 0.001 := by bank [hh]
    change 0.13 < 0.132 - (B i)⁻¹
    linarith
  · rw [Data.tail_zero]
    exact Response.of_linear (c.live.sol.mono (hj.trans c.timing.sub))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun t ht => (c.live.quiet t (hj ht)).1)
      (hf.smooth.differentiable (by simp))

open CavityDisplay

/-- Cost of a print. In the middle regime we have tight control of an
approximate curl potential (rather than z); that's sufficient. -/
private lemma ticket
    (ink : Vantage i) (hn : Near c.d (B i) (jmax i)) {y}
    (hy : (B i ^ jmax i)⁻¹ ≤ scalePower y i) {t} (hc : Hears i w t y)
    (hlate : t ∈ all i → release.seq i ≤ t → ∀ x, ‖z t x‖ ≤ scalePower y i)
    {r J g} (q : Print i r J z g) (hr : Usable i r) (hJ : J ⊆ all i) :
    ‖g t‖ ≤ scalePower y i * big 450 i := by
  have hp := scalePower_pos y i
  by_cases ht : t ∈ J
  swap
  · rw [q.off t ht, norm_zero]
    exact mul_nonneg hp.le (scalePower_pos ..).le
  rw [SolX.norm_le_iff, q.shows t ht]
  have hz := (c.live.sol.cx₁.slice t (hJ ht)).smooth.continuous
  have easy (h : ∀ x, ‖z t x‖ ≤ scalePower y i) : Fine i r (z t) (scalePower y i * big 450 i) :=
    (ink.whole hr hz h).weaken (by bank [hp])

  rcases le_total t beginAt with he | he
  · apply easy
    intro x
    rw [c.quiet ⟨(hJ ht).1, he⟩, Pi.zero_apply, Pi.zero_apply, norm_zero]
    exact hp.le
  rcases le_total (release.seq i) t with hl | hl
  · exact easy (hlate (hJ ht) hl)

  have hj : t ∈ c.d.J := ⟨he, hl⟩
  intro x _
  refine (ink.colored hr hz ((hn.cx.slice t hj).smooth.of_le (by per_order))
    (fun _ _ => hn.bound _ hj (c.price hc le_rfl) _)
    (fun _ _ => (hn.error _ hj _).trans hy)).weaken ?_
  bank [hp, (large (i := i)).1, (large (i := i)).2]

end

open ShellMeasurement MemoryGeometry

private lemma clip : c.d.J ⊆ Icc 0 1 :=
  Icc_subset_Icc (by norm_num [d, beginAt]) (c.timing.more.trans c.timing.short).le

/-- Sensor support lies in both the memory segment and first printing interval;
pull its spatial test through the box. -/
private lemma sensor (s : Sale (Root.system i)) (j : Fin 3) :
    ShellMeasurement.read (Root.system i) j f =
      ∫ t in c.d.a..c.d.b, phi j t * samplePair c.d.L (foil (Root.system i)) (c.d.z t) := by
  have hs (t) (ht : phi j t ≠ 0) : beginAt < t ∧ t < Lilt.stop := by
    obtain ⟨hl, hg⟩ := LocalizedVorticity.Glass.tips_in j ((phi_bump j).supp ht)
    exact ⟨lt_trans (by norm_num [beginAt]) hl, hg.trans (by norm_num [Lilt.stop])⟩
  unfold ShellMeasurement.read
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le
    (show c.d.a ≤ c.d.b from c.ab)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (s := Ioc c.d.a c.d.b)
    (Ioc_subset_Ioc (by norm_num [d, beginAt]) (c.timing.more.trans c.timing.short).le)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    by_cases hb : phi j t = 0
    · simp [hb]
    have hl : t ∈ Lilt.side := ⟨(lt_trans (by norm_num [Lilt.start, beginAt]) (hs t hb).1).le,
      (hs t hb).2⟩
    dsimp only
    rw [c.live.first.shows t hl]
    have hu := c.live.sol.cx₁.slice t ⟨hl.1, ht.2.trans
      (c.timing.more.trans c.timing.before).le⟩
    exact congrArg (_ * ·) (s.real hu.smooth.continuous)
  · intro t ht
    have h : phi j t = 0 := by
      by_contra hn
      exact ht.2 ⟨(hs t hn).1, ((hs t hn).2.trans c.timing.long).le⟩
    rw [h, zero_mul]

end Crew

variable [Separated p]

section
omit [Cuts]

private lemma high (C : ℝ) : Ev i, C ≤ B i := by
  filter_upwards [eventually_funded, holds_le_scalePower (p.S_pos 207) C] with i hi hc
  exact hc.trans large.1

private lemma cover (y : ℝ) : ∃ N ≥ (1 : ℕ), Ev i, (B i ^ N)⁻¹ ≤ scalePower y i := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (-y / p.S 207))
  rw [max_lt_iff, div_lt_iff₀ (p.S_pos _)] at hN
  have hp : 0 < N := by exact_mod_cast hN.1
  refine ⟨N, hp, ?_⟩
  filter_upwards [eventually_funded] with i hi
  refine le_trans ?_ (scalePower_mono (a := -(p.S 207 * N)) (by linarith [hN.2]) i)
  rw [scalePower_neg, scalePower_mul_natCast, Pi.inv_apply, Pi.pow_apply]
  exact inv_anti₀ (pow_pos (scalePower_pos ..) _) (pow_le_pow_left₀ (scalePower_pos ..).le large.1 _)

private lemma leakage (y : ℝ) : Ev i, (B i ^ jmax i)⁻¹ ≤ scalePower y i := by
  obtain ⟨N, _, hN⟩ := cover y
  filter_upwards [hN, eventually_lt_jmax N, high 1] with i hi hj hb
  exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hb hj.le)).trans hi

end

private abbrev Cast (w : Sequence) (z : RepresentativeSequence Movie) (f h : ∀ i, Lilt.Fax i) :=
  Ev i, ∃ c : Crew i w (z i) (f i) (h i), Near c.d (B i) (jmax i)

namespace Cast

open ShellMeasurement MemoryGeometry
variable {w : Sequence} {z : RepresentativeSequence Movie} {f h : ∀ i, Lilt.Fax i}
  (hc : Cast w z f h)
include hc

private lemma after (hr : Returns z) (t : RepresentativeSequence ℝ) (y : ℝ) :
    Ev i, t i ∈ all i → release.seq i ≤ t i → ∀ x, ‖z i (t i) x‖ ≤ scalePower y i := by
  have hw : Faint z release.seq := by
    intro x
    rw [rapid_iff_le_scalePower]
    intro u
    filter_upwards [hc, leakage u] with i hi hy
    obtain ⟨c, hn⟩ := hi
    exact (hn.finish _).trans hy
  refine holds_imp.mpr (fun ht => holds_imp.mpr fun ht' => holds_all.mpr fun x =>
    rapid_iff_le_scalePower.mp (hr hw t ?_ x) y)
  filter_upwards [ht, ht'] with i hi hj
  exact ⟨hj, hi.2⟩

variable [KernelTheory] [Chamber.SpeedJetTheory]

omit [Separated p] in
private lemma notch [HarmonicTransfer.FarApart] {u : Fax} (hf : Represents f u) (j) :
    delta j u = 0 := by
  rw [(delta_represents j hf).dc_zero_iff, rapid_iff_le_scalePower]
  intro y
  obtain ⟨N, hp, hN⟩ := cover y
  obtain ⟨C, hC⟩ := bcOn_of_compact (k := N) (isCompact_Icc (a := 0) (b := 1))
    (fun _ _ => ((phi_bump j).smooth.of_le (by per_order)).contDiffAt)
  filter_upwards [hc, eventually_funded, eventually_sale, eventually_fee (2*N + 1), hN,
    eventually_lt_jmax (N + 32), high C, high |Material.readPrice N|]
    with i ci hi hs hfee hN ho hc hr
  obtain ⟨c, hne⟩ := ci
  rw [c.sensor hs j, Real.norm_eq_abs]
  refine (hne.cancel ⟨ho.le, hp, hs.foil_per, ?_, ?_, hr⟩).trans hN
  · refine (hfee.mono le_rfl (by norm_num) le_rfl).weaken ?_
    exact pow_le_pow_left₀ (scalePower_pos ..).le c.spec.period_le _
  · exact ((hC.subset c.clip).mono le_rfl (by norm_num) le_rfl).weaken hc

/-- Estimate at any hypertime at which the witness has a price.
Doesn't require that the time is in the probe interval, nor even that such a
price holds globally. -/
private lemma capture (hr : Returns z) (t : RepresentativeSequence ℝ) (y : ℝ)
    (hy : Ev i, Hears i w (t i) (y - p.B 500)) :
    Ev i, ‖f i (t i) + h i (t i)‖ ≤ scalePower y i := by
  filter_upwards [hc, eventually_funded, CavityDisplay.vantage, hy,
    leakage (y - p.B 500), hc.after hr t (y - p.B 500)] with i ci hi ink he hy hz
  obtain ⟨c, hn⟩ := ci
  refine (norm_add_le ..).trans ((add_le_add
    (c.ticket ink hn hy he hz c.live.first ⟨by bank, by bank⟩ ?_)
    (c.ticket ink hn hy he hz c.live.second (CavityDisplay.usable i) ?_)).trans ?_)
  · exact fun _ ht => ⟨ht.1, ht.2.le.trans (c.timing.long.trans
      (c.timing.more.trans c.timing.before)).le⟩
  · exact fun _ ht => ⟨le_trans (by norm_num [Lilt.start]) ht.1, ht.2.le⟩
  · rw [scalePower_sub, Pi.div_apply]
    bank [scalePower_pos y i]

omit [Separated p] in
private lemma bill [HarmonicTransfer.FarApart] {u v : Fax} (hf : Represents f u) (hh : Represents h v)
    (hr : Returns z) {a b g} (hq : Cue a b g w) :
    Bill a b g u v := by
  have hs (t : Hyper ℝ) :
      Represents (fun i => f i (t.seq i) + h i (t.seq i)) (SmTime.trace (u + v) t) :=
    SmTime.trace_at (hf.add hh) (Hyper.mk_seq t)
  obtain ⟨_, hw⟩ := hq.witness
  refine ⟨fun t => ?_, fun t ht => ?_, hc.notch hf⟩
  · have hv := zero_lt_one.trans_le (hq.lower t)
    rw [mul_comm, ← le_div_iff₀ hv, ← Real.exp_log hv, ← Real.exp_sub,
      (hs t).dc_norm]
    exact Growth.of_le_scalePower (hc.capture hr t.seq _ (hw.price _ (by
      rw [Hyper.mk_seq]
      have : p.B 500 < p.B 530 := Real.exp_lt_exp.mp (by trop)
      linarith)))
  · have hn : Ev i, ¬ (a.seq i ≤ t.seq i ∧ t.seq i ≤ b.seq i) := by
      have h : ¬ (a ≤ t ∧ t ≤ b) := ht
      transfer i [h]; exact h
    rw [(hs t).dc_zero_iff, rapid_iff_le_scalePower]
    refine fun y => hc.capture hr t.seq y ?_
    filter_upwards [hn, hw.support] with i hi hw
    intro j hj
    rw [hw _ hj _ hi, norm_zero, mul_zero]
    exact (scalePower_pos ..).le

end Cast

end

public theorem resonance [KernelTheory] [Chamber.SpeedJetTheory] [Chamber.VarPairTheory] :
    WStep (Cuts.OK HarmonicTransfer.FarApart) (: Resonance) := by
  filter_upwards
  intros
  constructor
  intro a b g w z u v f h cue hf hh plays hr
  refine Cast.bill ?_ hf hh hr cue
  obtain ⟨C, hC⟩ := eventually_atTop.mp eventually_near
  filter_upwards [plays, cue.pitch, timing, eventually_funded, high C] with i run pit tim rich cost
  obtain ⟨H, u, F, live⟩ := run
  let c : Crew i w (z i) (f i) (h i) := ⟨_, _, _, live, pit, tim⟩
  exact ⟨c, hC _ cost _ _ c.spec⟩

end
end StableCascade.ActivationMemory

end OAI.MathematicalPhysics.NavierStokes
