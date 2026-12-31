module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.AirPlayback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Issue
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Dispatch
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.Analysis.Calculus.JetBounds.Series
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Booking the mission

Obtain chamber activation (`Charter` and `Exposure`). This file
does the reduction to the booked trials of `Dispatch`.

From the pass and tickle conditions, build the forecast and,
from the wake readings, the memory charges. For this the samples
issued by the writing specification were themselves chosen using
the preparation theorem (see `Issue`). Thus we can really submit
preparation calls with this memory, and so book the trials.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Climate and the meter

Recover the two wind budgets on representatives from pass and
tickle conditions.

This includes charging the graph switch carefully: puncture the
left end for the graph estimate and use the early meter at the
switch itself. Only need the light bound well past that switch,
and no matching of endpoint values between phases.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main Tests Cage Set
open scoped FastVector FastCol

variable [Scale] [p : Params] [Separated p] {i : ℕ}

open ReturnCalibration

lemma Grade.rail [Funded i] (g : Grade) : Rail i (g.reserve i) (g.precision i) := by
  constructor <;> cases g <;> bank []

/-- The grade tolerance has room to spare against the precision. -/
theorem Grade.slack (g : Grade)
    {X} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
    {x : ∀ i, X₀ i} {a : X} (r : Represents x a) (h : ‖a‖ ≤ error g.tolerance) :
    Ev i, ‖x i‖ ≤ g.precision i ^ 2000 := by
  have e : Ev i, ‖x i‖ < saving (g.voucher - 0.02) i :=
    r.eventually_lt (h.trans_lt (by cases g <;> trop []))
  filter_upwards [eventually_funded, e] with i _ hi
  exact hi.le.trans (by cases g <;> bank [])

private lemma low_jet [Funded i] (f : SolG (AmbientField.radiusLow i) (AmbientField.P i))
    {M} (h : ‖f‖ ≤ M) :
    ∀ k, JetBoundOn k 2 (farRadius i) f univ M :=
  fun k => (SolX.norm_gev_le_iff.mp h k).shrink (by bank [])

private lemma high_jet [Funded i] (f : AmbientField.Raw.High i)
    {M} (h : ‖f‖ ≤ M) (t) :
    ∀ k, JetBoundOn k 2 (shortRadius i) (f t) univ M :=
  fun k => (SolX.norm_gev_le_iff.mp ((f.norm_apply_le t).trans h) k).shrink (by bank [])

omit [Separated p] in
private lemma ticking (x : Env i) (t) : |R.rate x t| ≤ ‖x.2.2‖ := by
  unfold R.rate
  split
  · exact x.2.2.norm_apply_le t
  · rw [abs_zero]
    exact norm_nonneg _

variable [Downbeat] [LayerGeneration.Premiere] [LayerGeneration.Cache]

theorem Climate.base [Nominal] [Cloud] [AmbientField.Playback] (cap : Ev i, Capital i)
    {x : ∀ i, Env i} {w : AmbientField.WEnv.X} {g : Grade}
    (h : Climate g w) (r : Represents x w) :
    Ev i, BaseWind (g.precision i) (x i) := by
  obtain ⟨l, lrep, lsky⟩ := AmbientField.Playback.low.plays
  obtain ⟨b, brep, bsky⟩ := AmbientField.Playback.high.plays
  have low : Ev i, ‖(x i).1.1 - l i‖ < scalePower (-Expo.visc - 3 * Expo.memOrd) i :=
    (r.fst.fst.sub lrep).eventually_lt (h.low.trans_lt (by trop []))
  have high := g.slack (r.fst.snd.sub brep) h.high
  have viscosity : Ev i, ‖ρ (x i) - 1‖ < vpow (-0.00108) i :=
    (r.snd.fst.sub Represents.one).eventually_lt (h.viscosity.trans_lt (by trop []))
  have rate := g.slack r.snd.snd h.rate
  filter_upwards [eventually_funded, cap, low, high, viscosity, rate, lsky, bsky]
    with i _ c l0 b0 v0 t0 ls bs
  change ∀ t ∈ _, _ = Cloud.sky i t at ls
  change ∀ t ∈ _, _ = Cloud.sky i t at bs
  have rail := g.rail (i := i)
  constructor
  · intro t ht
    rw [← ls _ ht]
    have inc := (c.incident_bounds ⟨ht.1, ht.2.le⟩).1
    rw [c.viscosity, c.T] at inc
    refine low_jet (((x i).1.1 - l i) t)
      ((Cad.norm_apply_le _ _).trans (l0.le.trans ?_))
    bank [inc, rail.min]
  · intro t ht
    rw [← bs _ ht]
    exact high_jet _ b0 t
  · exact v0.le
  · exact fun t => (ticking _ t).trans t0

variable [Cuts] [Cuts.Layer]

omit [LayerGeneration.Cache] [Scale] [Downbeat] p [Separated p] in
private lemma graphClock {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Ioo (score i).g (score i).f) :
    Hyper.mk t ∈ Ioo tg ti := by
  rw [Cuts.Layer.g, Cuts.Layer.i]
  rw [mem_Ioo]
  transfer i [ht]
  exact ht

section

variable {L : ∀ i, AmbientField.Raw.Low i} {l : AmbientField.Low.X}
    (r : Represents L l)
include r

omit [LayerGeneration.Cache] [Downbeat] in
private lemma soft_clock (h : Light l) :
    Ev i, ∀ t ∈ Ioo (score i).g (score i).f, ‖L i t‖ < vpow (-0.00009) i := by
  nonstandard
  intro t ht
  exact (Rep.atMk r _).eventually_lt ((h _ (graphClock ht)).trans_lt (by trop []))

private lemma early_clock (cap : Ev i, Capital i)
    (h : ∀ t ∈ Icc 0.18 tg, ‖l t‖ ≤ earlyLimit) :
    Ev i, ∀ t ∈ Icc 0.18 (score i).g, ‖L i t‖ ≤ big 859.2 i * incident i t := by
  nonstandard
  intro t ht
  have ht' : Hyper.mk t ∈ Icc 0.18 tg := by
    rw [Cuts.Layer.g, mem_Icc, ← Hyper.std_ofScientific]
    transfer i [ht]
    exact ht
  have small : Ev i, ‖L i (t i)‖ < scalePower (p.B 859.2 - Expo.visc - Expo.memOrd) i :=
    (Rep.atMk r _).eventually_lt ((h _ ht').trans_lt (by trop []))

  filter_upwards [ht, small, cap, eventually_funded] with i hit hs c _
  rw [incident, Plan.incUnit, ite_eq_left hit.2, c.viscosity, c.T]
  exact hs.le.trans (by bank [])

variable [Weight] [Weight.Layer]

private lemma graph_clock (cap : Ev i, Capital i)
    (h : ∀ t ∈ Ioo tg ti, R13 t * ‖l t‖ ≤ tier 859) :
    Ev i, ∀ t ∈ Ioo (score i).g (score i).f, ‖L i t‖ ≤ big 859.2 i * incident i t := by
  nonstandard
  intro t ht
  have tg := graphClock ht
  obtain ⟨moderate, ratio⟩ := Weight.Layer.graph t ⟨tg.1.le, tg.2⟩
  have raw := Hyper.projectsTo_mk.mp moderate.represents
  have small := (Represents.smul (raw.crpow_nonneg (by norm_num : (0:ℝ) ≤ 1.3))
    (Rep.atMk r t)).eventually_lt (r := p.B 859.2) (by
      rw [norm_smul, norm_crpow, ← ratio]
      exact (h _ tg).trans_lt (by trop []))
  filter_upwards [ht, cap, small, eventually_funded] with i hit c hs _
  have hr := c.plan.depth.one _ ⟨hit.1.le, hit.2.le⟩
  rw [norm_smul] at hs
  rw [incident, Plan.incUnit, ite_eq_right hit.1.not_ge]
  bank [hr, hs]

end

theorem Tickles.dot [Weight] [Weight.Layer] [Width] [Screens] [Script]
    (cap : Ev i, Capital i) (g : Grade)
    {x : ∀ i, Env i} {d v light}
    (h : Tickles v d) (hl : light → Light d.2.1.1)
    (r : Represents x d.2) :
    Ev i, DotWind (g.precision i) light (x i) := by
  have early := early_clock r.fst.fst cap h.early
  have graph := graph_clock r.fst.fst cap h.graph
  have soft : Ev i, light → ∀ t ∈ Ioo (score i).g (score i).f,
      ‖(x i).1.1 t‖ < vpow (-0.00009) i := by
    by_cases lt : light
    · exact (soft_clock r.fst.fst (hl lt)).mono fun _ f _ => f
    · exact holds_of_all fun _ l => (lt l).elim
  have high : Ev i, ‖(x i).1.2‖ < big 859.2 i :=
    r.fst.snd.eventually_lt (h.high.trans_lt (by trop []))
  have viscosity : Ev i, ‖ρ (x i)‖ < vpow (-0.00108) i :=
    r.snd.fst.eventually_lt (h.viscosity.trans_lt (by trop []))
  have rate := g.slack r.snd.snd (h.rate.trans (by cases g <;> trop []))
  filter_upwards [eventually_funded, cap, early, graph, soft, high, viscosity, rate]
    with i _ c e m s b0 v0 t0
  constructor
  · intro t ht
    apply low_jet
    rcases le_or_gt t (score i).g with early | late
    · exact e t ⟨ht.1, early⟩
    · exact m t ⟨late, ht.2.trans_eq c.handoff.symm⟩
  · exact fun _ => high_jet _ b0.le _
  · intro t l ht deep
    exact low_jet _ (s l _ ⟨c.graph_lt.trans_le deep.1, ht.2.trans_eq c.handoff.symm⟩).le
  · exact v0.le
  · exact fun t => (ticking _ t).trans t0

end StableCascade.Activation

/-!
## Reading with perturbations

Make literal activation memories for a trial. The slip goes into
the memory via a tiny lift; the screen itself keeps all other
perturbations precisely off the non-live region.

We **don't** ask for recentering of a request: actual memory
programs may differ slightly in cue from the echo. That is useful
because we have reading tolerances for nearby cues; we want to
charge that difference on the launch profiles only.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade MemoryGeometry Set _root_.MeasureTheory
open scoped FastVector FastCol ContDiff

local notation "Field" => R3 → R3

/-! ### Read stability -/

namespace R

private lemma curl_le {f : Field} {A} (h : JetBoundOn memoryOrder 1 1 f univ A) (y) :
    ‖curl f y‖ ≤ 3 * A := by
  simpa [pdCost] using
    (((h.everywhere y).order (by decide)).curl (k := 0) one_pos).norm_le

namespace Reads

variable {d : Dim} {x : Root} {s : PacketWriting.Spec d} {a a' c c' : ℝ}
    {z z' : d.Z → ℝ} {M M' : Field}

lemma diff (h : Reads x s a z M c) : Differentiable ℝ M :=
  h.jet.contDiff.differentiable (by norm_num [memoryOrder])

private lemma target_mix (u : ℝ) (b j) :
    s.target (a+u*a') (z+u • z') b j = s.target a z b j + u • s.target a' z' b j := by
  cases b
  · simp only [PacketWriting.Spec.target, add_smul, Pi.add_apply, Finset.sum_add_distrib,
      Pi.smul_apply, smul_add, Finset.smul_sum, smul_smul, smul_eq_mul]
    exact add_add_add_comm ..
  · rw [PacketWriting.Spec.target, add_smul, mul_smul]; rfl

lemma mix [x.Tuned] (h : Reads x s a z M c) (k : Reads x s a' z' M' c') (u : ℝ) :
    Reads x s (a + u*a') (z + u • z') (M + u • M') (c + |u| * c') where
  jet := by
    rw [add_mul, mul_assoc |u|]
    exact h.jet.add (k.jet.const_smul u)
  size b j live y hy := by
    obtain ⟨v, v'⟩ := max_le_iff.mp (h.size b j live y hy)
    obtain ⟨w, w'⟩ := max_le_iff.mp (k.size b j live y hy)
    rw [curl_mix h.diff k.diff, add_mul, mul_assoc |u|]
    simp only [Pi.add_apply, Pi.smul_apply]
    apply max_le
    · refine (norm_add_le ..).trans (add_le_add v ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left w (abs_nonneg u)
    · have hn : 0 ≤ x.h (x.E b) := by cases b <;> weave
      refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hn).trans ?_
      rw [mul_add, norm_smul, mul_left_comm _ ‖u‖]
      exact add_le_add v' (mul_le_mul_of_nonneg_left w' (abs_nonneg u))
  mean b j live := by
    have intM : IntegrableOn M (cube x b j) :=
      h.diff.continuous.continuousOn.integrableOn_compact (LayerGeneration.isCompact_cube ..)
    have intN : IntegrableOn (fun y => u • M' y) (cube x b j) :=
      (k.diff.continuous.const_smul u).continuousOn.integrableOn_compact
        (LayerGeneration.isCompact_cube ..)
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [integral_add intM intN, integral_smul, smul_add, smul_comm _ u,
      target_mix, add_sub_add_comm, ← smul_sub, add_mul, mul_assoc |u|]
    refine (norm_add_le ..).trans (add_le_add (h.mean _ _ live) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (k.mean _ _ live) (abs_nonneg u)

lemma tiny [x.Tuned] (h : JetBoundOn memoryOrder 1 1 M univ (x.V ^ (-8:ℝ))) :
    Reads x s 0 0 M 1 where
  jet := h.weaken (by weave)
  size b _ _ y _ := by
    have hv := (h.everywhere y).norm_le
    have hc := curl_le h y
    have min := x.strength_min b
    apply max_le
    · exact hv.trans (by cases b <;> weave [min])
    · cases b <;> weave [hc, min]
  mean b j _ := by
    have hv := norm_setIntegral_le_of_norm_le_const (s := cube x b j)
      (LayerGeneration.volume_cube_lt_top ..) (fun y _ => (h.everywhere y).norm_le)
    have min := x.strength_min b
    have hp : 0 ≤ x.mesh b := by cases b <;> weave
    rw [cube, LayerGeneration.volume_real_cube _ hp] at hv
    rw [show s.target 0 0 b j = 0 by cases b <;> simp [PacketWriting.Spec.target],
      sub_zero, norm_smul, cube]
    cases b <;> weave [min, hv]

lemma perturb [x.Tuned] (h : Reads x s a z M 1)
    (gap : JetBoundOn memoryOrder 1 1 (M' - M) univ (x.V ^ (-8:ℝ))) :
    Reads x s a z M' 2 := by
  have h' := h.mix (tiny gap) 1
  rwa [mul_zero, add_zero, smul_zero, add_zero, one_smul, add_sub_cancel,
    abs_one, mul_one, one_add_one_eq_two] at h'

end Reads

/-! ### Extra slots -/

section

variable [Scale] [p : Params] [Almanac] [Separated p] {i : ℕ} [Funded i]

abbrev residual (i) := Real.exp (-cash 292 i)

/-- What is needed of slip, with price loose enough to allow
amplified calls at charter. -/
def Debt (i : ℕ) (e : Field) :=
  (∃ g, SpatiallyPeriodic ∞ (AmbientField.P i) g ∧
    JetBoundOn memoryOrder 1 1 g univ (residual i) ∧ curl g = e) ∧
  Tail i 0.18 0.40 0.0148 e

lemma Slip.debt {e} (h : Slip i e) : Debt i e := by
  obtain ⟨g, rg, pg, cg⟩ := h.weak
  refine ⟨⟨_, rg, pg.weaken (by bank []), cg⟩, ?_⟩
  exact fun y hy d => (h.strong y hy (d.trans (by norm_num))).trans (by bank [])

omit [Separated p] [Funded i] in
private lemma Mist.mix {f g} (h : Mist i f) (k : Mist i g)
    {a b : ℝ} (hc : |a| + |b| ≤ 1) : Mist i (a • f + b • g) := by
  have r := h.toClosedTwo.smul a (period i)
  refine ⟨r.add (k.toClosedTwo.smul b (period i)) (period i),
    fun t ht => ?_, fun t ht x hx d => ?_⟩
  · have jet := h.cost t ht
    refine ((jet.const_smul a).add ((k.cost t ht).const_smul b)).weaken ?_
    rw [← add_mul]
    exact mul_le_of_le_one_left (jet.nonneg univ_nonempty) hc
  · rw [Pi.add_apply, Pi.smul_apply b, curl_mix]
    · rw [Pi.smul_apply a, curl_op.const_smul_pi, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      apply (norm_add_le ..).trans
      rw [norm_smul, norm_smul]
      apply (add_le_add (mul_le_mul_of_nonneg_left (h.core _ ht _ hx d) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (k.core _ ht _ hx d) (abs_nonneg b))).trans
      rw [← add_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hc
    · exact (r.reg.slice _ ht).smooth.differentiable (by simp)
    · exact (k.reg.slice _ ht).smooth.differentiable (by simp)

lemma Extra.OK.charge [Screens] {s : Extra} (h : s.OK i) {y : Super i} (hy : ‖y.2‖ ≤ space i) :
    Debt i (s.error y) ∧ Mist i (s.wind y) := by
  have fare := hy.trans (by bank [] : space i ≤ 1)
  have a := (norm_fst_le _).trans fare
  have b := (norm_fst_le _).trans ((norm_snd_le _).trans fare)
  have duo := (norm_snd_le _).trans ((norm_snd_le _).trans hy)
  refine ⟨?_, h.m.mix h.n (by bank [(norm_fst_le _).trans duo, (norm_snd_le _).trans duo])⟩
  obtain ⟨f, rf, pf, cf⟩ := h.e.weak
  obtain ⟨g, rg, pg, cg⟩ := h.j.weak
  unfold Extra.error
  refine ⟨⟨blast i • (y.2.1 • f + y.2.2.1 • g),
    ((rf.smul y.2.1).add (rg.smul y.2.2.1)).smul (blast i), ?_, ?_⟩, ?_⟩
  · exact (((pf.const_smul y.2.1).add (pg.const_smul y.2.2.1)).const_smul
      (blast i)).weaken (by bank [a, b])
  · rw [curl_op.const_smul_pi, curl_mix, curl_op.const_smul_pi, cf, cg]
    · exact (rf.smul y.2.1).smooth.differentiable (by simp)
    · exact rg.smooth.differentiable (by simp)
  · intro x hx d
    have hc := d.trans (by norm_num : (0.40:ℝ) ≤ 0.41)
    simp only [Pi.smul_apply, Pi.add_apply]
    bank [a, b, h.e.strong x hx hc, h.j.strong x hx hc]

end

/-! ### Launch receipts -/

variable [Scale] [p : Params] [Almanac] [Width] [Script] {i : ℕ}

/-- Memory for one slot: actual recall with matching weakened
exterior charge and tail on the curl. -/
structure Memory (i) (a : ℝ) (z : Cue i) (f M : Field) : Prop where
  reg : SpatiallyPeriodic ∞ (AmbientField.P i) M
  curl_eq : curl M = f
  reads : Reads (Root.system i) (Script.spec i) a z M 2
  off (x) : x ∉ (Script.spec i).zone (Root.system i) →
    max ‖M x‖ ‖curl M x‖ ≤ Real.exp (-cash 293 i)
  tail : Tail i 0.18 0.40 0.0148 f

section

variable [Separated p] [Funded i] [(Root.system i).Tuned]

lemma Memory.chord {z v : Cue i} {f g M N : Field} (h : Memory i 1 z f M)
    (k : Memory i 0 v g N) {u : ℝ} (hu : |u| ≤ 1) :
    Load (Root.system i) (Script.spec i) (z + u • v) (M + u • N) ∧
    Tail i 0.18 0.40 0.0144 (curl (M + u • N)) := by
  have rd := h.reads.mix k.reads u
  rw [mul_zero, add_zero] at rd
  refine ⟨⟨⟨_, ?_, rd⟩, ?_⟩, ?_⟩
  · linarith only [hu]
  · intro y hy
    rw [curl_mix h.reads.diff k.reads.diff]
    simp only [Pi.add_apply, Pi.smul_apply]
    obtain ⟨hv, hc⟩ := max_le_iff.mp (h.off y hy)
    obtain ⟨kv, kc⟩ := max_le_iff.mp (k.off y hy)
    bank [hv, hc, kv, kc, hu]
  · intro y hy d
    rw [curl_mix h.reads.diff k.reads.diff, h.curl_eq, k.curl_eq,
      Pi.add_apply, Pi.smul_apply]
    bank [h.tail y hy d, k.tail y hy d, hu]

private lemma fill [Screens] [Script.Credited] {a z} {M₀ M : Mesh i} {e}
    (latent : ∀ x ∈ region i, D i 0.18 x ≤ 0.42 → curl M x = 0)
    (h : Reads (Root.system i) (Script.spec i) a z M₀ 1)
    (gap : ‖M - M₀‖ ≤ vpow (-p.B 900) i) (slip : Debt i e) :
    ∃ N, Memory i a z (curl M + e) N := by
  obtain ⟨g, rg, pg, cg⟩ := slip.1
  have mix : curl (⇑M + g) = curl M + curl g :=
    funext fun x => curl_op.add (M.differentiable x) (rg.smooth.differentiable (by simp) x)
  refine ⟨⇑M + g, SpatiallyPeriodic.add ⟨M.contDiff, M.per⟩ rg, mix.trans (by rw [cg]), ?_, ?_, ?_⟩
  · apply h.perturb
    rw [add_sub_right_comm]
    exact ((M-M₀).bound.add pg).weaken (by bank [gap])
  · intro x hx
    obtain ⟨v, c⟩ := M.quiet x (by rwa [Script.Credited.zone])
    rw [mix, Pi.add_apply, v, zero_add, Pi.add_apply, c, zero_add]
    exact (max_le_max (pg.everywhere x).norm_le (curl_le pg x)).trans (by bank [])
  · intro x hx d
    rw [Pi.add_apply, latent x hx (d.trans (by norm_num)), zero_add]
    exact slip.2 x hx d

end
end R

variable [Scale] [p : Params] [Separated p] [Almanac] [Width] [Script]
  [Screens] [Lilt.Latent] [Script.Credited] [Root.TunedTable]

/-- Push the reading into the actual trial memory,
given the slip debt, while charging cue discrepancy. -/
theorem Assay.memory {a} {z z' : Cue} {w : Wake.X} {z₀ : ∀ i, R.Cue i}
    {X : ∀ i, R.Mesh i} {e : RepresentativeSequence (Field)} {g : Grade}
    (h : Assay a z w) (rx : Represents X w) (rz : Represents z₀ z')
    (cue : ‖z - z'‖ ≤ ReturnCalibration.error g.tolerance)
    (debt : Ev i, R.Debt i (e i)) :
    Ev i, ∃ v M, R.Memory i a v (curl (X i) + e i) M ∧
      ‖v - z₀ i‖ ≤ g.precision i ^ 2000 := by
  obtain ⟨z₁, m, hz, hw, v, N, rv, rn, rd⟩ := h
  have wake : Ev i, ‖X i - N i‖ < vpow (-p.B 900) i :=
    (rx.sub rn).eventually_lt (hw.trans_lt (by trop []))
  have e₁ : ‖z₁ - z'‖ ≤ ReturnCalibration.error g.tolerance :=
    um_trans (um_symm (hz.trans (by cases g <;> trop []))) cue
  filter_upwards [wake, g.slack (rv.sub rz) e₁, debt, rd, Lilt.Latent.quiet,
    eventually_funded, Root.TunedTable.tuned] with i gap key slip reading latent _ _
  obtain ⟨M, r⟩ := R.fill (latent _) reading gap.le slip
  exact ⟨_, M, r, key⟩

open Tests
omit [Almanac] [Lilt.Latent] [Script.Credited] in
lemma Tickles.small [Cuts] [Weight] [Weight.OK] {d : FeedIn.X} (h : ‖d‖ ≤ headroom) :
    Tickles 0 d := by
  obtain ⟨m, h⟩ := max_le_iff.mp h
  obtain ⟨wind, h⟩ := max_le_iff.mp h
  obtain ⟨low, high⟩ := max_le_iff.mp wind
  obtain ⟨visc, rate⟩ := max_le_iff.mp h
  have localLow t := (MCad.norm_apply_le _ t).trans low
  refine ⟨(norm_zero.trans_le zero_le_one), ?_, fun _ _ => (localLow _).trans (by trop []),
    ?_, high.trans (by trop []), visc.trans (by trop []), rate⟩
  · have zero : Dose 0 0 := by
      refine Assay.of_represents Represents.zero Represents.zero ?_
      filter_upwards [Root.TunedTable.tuned, eventually_funded] with i _ _
      exact R.Reads.tiny fun _ _ => JetBoundAt.zero.weaken (by weave)
    exact zero.rewake (by rw [sub_zero]; exact m.trans (by trop []))
  · intro t ht
    have price := Weight.OK.hi t
    rw [Weight.OK.graph ht.1.le ht.2] at price
    trop [price, localLow t]

end StableCascade.Activation

/-!
## Booking comparisons

Let the echo launch the profiles for the ideal and for the metered
tangent. Scale a launch difference back up to working-cue size to
estimate it. Thus the *actual* cues used by preparation can be a
little off. With the memory receipts, this suffices to book all
the paired preparation calls.

Taken together with climate estimates we now have clearance for a
mission.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main ReturnCalibration Set
open PressureFeedback FourierSynthesis MemoryGeometry
open scoped FastCol FastVector

section

open R

variable [Scale] [p : Params] [Screens]

-- Spell out FeedIn.X for ModelNorm instance inference.
private abbrev Stage := Wake.X × (AmbientField.Low.X × AmbientField.High.X) × 𝓡 × MCad 𝓡

private lemma within {x y : ∀ i, Inp i} {a : Stage} (hx : Represents x a)
    (h : Ev i, ‖y i - x i‖ ≤ space i) : ValNear y a headroom := by
  apply (ValNear.exp_iff hx).mpr
  apply Growth.of_le
  filter_upwards [h] with i h
  rw [scalePower_neg]
  exact h.trans (le_abs_self _)

end

section Receipt
variable [Scale] [p : Params] [Separated p]
  [LayerGeneration.Cache] [LayerGeneration.Premiere] [Downbeat]

section

open VortexLayer

variable {i : ℕ} [Funded i]

-- Direct estimate from the palette and target envelopes. Here we
-- only need one horizontal order and no layer depth.
private lemma horizontal (c : Capital i) {Λ} (pal : LayerGeneration.Palette (budget i) Λ)
    {f} (h : LayerGeneration.TargetOK (budget i) (score i) Λ 500 f) (z : ℝ) :
    JetBoundOn 1 1 1 (fun X => profile Λ f (put X z)) univ (big 863 i) := by
  have card : (Λ.base.card : ℝ) ≤ big 860 i := by
    rw [← c.envelope]
    have rows : 1 ≤ (budget i).rows := Nat.ceil_pos.mpr ((budget i).pos _)
    exact (Nat.cast_le.mpr (Finset.card_le_card (pal.base_sub rows))).trans pal.card
  have radius : (budget i).κ = big 800 i := c.pin.at_160000
  have gain : (budget i).Λ = big 900 i := c.pin.at_200000
  let L : R2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hl : ‖L‖ ≤ 1 := norm_euc_proj_le _
  intro X _
  unfold profile
  refine (JetBoundAt.sum (B := fun _ => big 862 i) ?_).weaken ?_
  · intro a ha
    have env := (h.horiz a ha z 1).everywhere X
    rw [c.envelope, radius, gain] at env
    have denom : 1 ≤ (big 900 i ^ (0.5:ℝ)) ^ (Λ.probe a).natAbs :=
      one_le_pow₀ (by bank [])
    have freq := pal.freq a ha
    rw [c.envelope] at freq
    have signal : JetBoundAt 1 2 (big 861 i)⁻¹ (fun X => wave a (put X z)) X 3 :=
      (jetAt_wave L (by bank [freq, hl])).weaken Real.exp_one_lt_three.le
    have zoom := ((env.shrink (by bank [])).mul signal).one_of_two.scale
      (by bank [] : 1 ≤ big 861 i)
    rw [mul_inv_cancel₀ (scalePower_pos ..).ne'] at zoom
    refine (zoom.map Complex.reCLM).weaken ?_
    rw [Complex.reCLM_norm, Nat.factorial_one, Nat.cast_one]
    bank [denom]
  · rw [Finset.sum_const, nsmul_eq_mul]
    bank [card]

variable [Width] [Machine]

private abbrev Market (i) := ∀ z, ‖z‖ ≤ big 857 i →
  LayerGeneration.TargetOK (budget i) (score i) (Machine.spectrum i) 500 (Machine.target i z)

-- Apply to a profile difference after scaling to a working target.
private lemma discount (c : Capital i) (pal : LayerGeneration.Palette (budget i) (Machine.spectrum i))
    (price : Market i) {W ε} (rail : Rail i W ε)
    {f g : R.Cue i} (gap : ‖f - g‖ ≤ ε ^ 1000) (z : ℝ) :
    JetBoundOn 1 1 1 (fun X =>
      (profile (Machine.spectrum i) (Machine.target i f) -
       profile (Machine.spectrum i) (Machine.target i g)) (put X z))
      univ (ε ^ 100) := by
  let u := (ε ^ 1000)⁻¹ • (f-g)
  have hu : ‖u‖ ≤ big 857 i := by
    unfold u
    bank [gap, rail.positive]
  have shift : f = ε ^ 1000 • u + g := by
    rw [smul_inv_smul₀ (pow_ne_zero _ rail.positive.ne'), sub_add_cancel]
  rw [shift, map_add, map_smul, profile_add, profile_smul, add_sub_cancel_right]
  exact ((horizontal c pal (price u hu) z).const_smul (ε^1000)).weaken
    (by bank [rail.ceiling, rail.positive])

private lemma book [Screens] [Script] [Almanac] [(Root.system i).Tuned]
    {z : Trial i} (c : Capital i) (rail : Rail i z.W z.ε)
    (pal : LayerGeneration.Palette (budget i) (Machine.spectrum i)) (fee : Market i)
    (armed : R.Armed (Root.system i) (Script.spec i) (budget i) (score i)
      (Machine.spectrum i) (Machine.target i))
    {f g f' g' M N}
    (base : R.Memory i 1 f (curl z.x.1 + z.e) M)
    (tan : R.Memory i 0 g (curl z.d.1 + z.j) N)
    (gap : ‖f - f'‖ ≤ z.ε ^ 2000) (gap₁ : ‖g - g'‖ ≤ z.ε ^ 2000)
    (hint : ‖f'‖ < big 856 i) (hint₁ : ‖g'‖ < big 856 i) :
    z.Booked (Machine.spectrum i) (Machine.target i f') (Machine.target i g') := by
  have target {u : ℝ} (hu : |u| ≤ 1) : ‖f + u • g‖ ≤ big 857 i := by
    rw [← sub_add_cancel f f', ← sub_add_cancel g g']
    bank [hu, gap, gap₁, hint, hint₁, rail.ceiling, rail.positive]
  obtain ⟨D, accept, serve⟩ := armed
  refine ⟨D, Machine.target i f, Machine.target i g, M, N,
    serve, c.length.symm ▸ base.reg, c.length.symm ▸ tan.reg,
    base.curl_eq, tan.curl_eq, ?_, ?_, ?_, ?_, ?_, fun hu => (base.chord tan hu).2⟩
  · intro u hu
    rw [← map_smul, ← map_add]
    exact fee _ (target hu)
  · intro u hu
    rw [← map_smul, ← map_add]
    exact fee _ (by bank [hint, hint₁, hu])
  · intro u hu w
    rw [← map_smul, ← map_add, ← map_smul, ← map_add]
    apply discount c pal fee rail
    rw [add_sub_add_comm, ← smul_sub]
    bank [hu, gap, gap₁, rail.ceiling, rail.positive]
  · intro u hu
    rw [← map_smul, ← map_add, c.length]
    exact accept (base.chord tan hu).1 (fee _ (target hu))
  · intro u hu
    rw [c.crude]
    obtain ⟨C, pc, rd⟩ := (base.chord tan hu).1.reads
    refine (rd.jet.order (by decide)).weaken ?_
    exact (mul_le_mul_of_nonneg_right pc (scalePower_pos ..).le).trans (by bank [])

end

namespace Mission

open Tests Cage

variable [Almanac] [Screens] [Nominal] [Width] [Script] [Coupon] [Coins] [Cuts] [Tests.Weight]

/-- Authorized by a pass and a tickle, with admission in extra slots. -/
def Admitted (c : Mission) :=
  ∃ z a d, Pass c.g z a ∧ Tickles c.v d ∧ Represents c.X a ∧ Represents c.Y d ∧
  (c.light → Light d.2.1.1) ∧
  Ev i, R.Debt i (c.e i) ∧ R.Debt i (c.j i) ∧ R.Mist i (c.mist i) ∧ R.Mist i (c.dmist i)

variable {c : Mission}

lemma chords [Cloud] [AmbientField.Playback] [Cuts.Layer] [Weight.Layer]
    (cap : Ev i, Capital i) (day : Ev i, Day i)
    (h : c.Admitted) : c.Chords := by
  obtain ⟨_, _, _, p, t, rx, ry, l, b⟩ := h
  have base := p.climate.base cap rx.snd
  have dot := t.dot cap c.g l ry.snd
  filter_upwards [eventually_funded, cap, day, base, dot, b] with i _ s d wind tangent a
  obtain ⟨_, _, m, n⟩ := a
  exact ⟨c.g.rail, wind, tangent, m, n, s, d⟩

-- The ideal profile drives the echo. Pair the tangent to the one
-- requested by the meter; when this is zero, use a literally zero
-- echo tangent target, as needed for the stronger filings.
lemma bookings [Machine] [Machine.OK] [Lilt.Latent] [Script.Credited]
    [Script.Ready] [Root.TunedTable] [SmallCoins]
    (cap : Ev i, Capital i)
    (h : c.Admitted) : c.Bookings := by
  obtain ⟨_, _, _, p, t, rx, ry, _, b⟩ := h
  obtain ⟨F, rf⟩ := exists_represents Coins.ideal
  have echo : ∃ G, Represents G c.v ∧ (c.v = 0 → G = 0) := by
    by_cases hv : c.v = 0
    · rw [hv]
      exact ⟨_, Represents.zero, fun _ => rfl⟩
    · obtain ⟨G, r⟩ := exists_represents c.v
      exact ⟨_, r, fun e => (hv e).elim⟩
  obtain ⟨G, rg, gc⟩ := echo
  have base := p.awake.memory rx.fst rf p.cue (e := c.e) (b.mono fun _ a => a.1)
  have tan := t.wake.memory ry.fst rg (g := c.g) (e := c.j)
    (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) (b.mono fun _ a => a.2.1)
  have hf : Ev i, ‖F i‖ < big 856 i := rf.eventually_lt (SmallCoins.ideal.trans (by trop []))
  have hg : Ev i, ‖G i‖ < big 856 i := rg.eventually_lt (t.cue.trans_lt (by trop []))

  refine ⟨_, _, rf, rg, gc, ?_⟩
  filter_upwards [cap, base, tan, hf, hg, eventually_funded, Root.TunedTable.tuned,
    Machine.OK.palette, Machine.OK.works, Script.Ready.armed] with i s h k hf hg _ _ pal fee arm
  obtain ⟨_, _, base, gap⟩ := h
  obtain ⟨_, _, tan, gap₁⟩ := k
  exact book s c.g.rail pal fee arm base tan gap gap₁ hf hg

open R ChamberPackets VX Entry
variable [Machine] [Cloud] [Castle] [Scenery]
  [LayerGeneration.View] [Spotlight] [Relay.Helm] [Theater]

/-! ### The two applications

For the charter, send small-meter tangent tests after perturbing
the input within headroom. For sharp exposure, send the actual
meter and use the particular chronicle solutions.
-/

variable [Root.TunedTable] [Weight.OK]

private lemma charter (launch : ∀ c : Mission, c.Admitted → c.Solved) : Charter := by
  constructor
  intro g z a x pass rx
  have full : Ev i, ∀ (s : Extra) (y d : Super i),
      s.OK i → ‖y - (x i, 0)‖ ≤ space i → ‖d‖ ≤ space i →
      Granted y.1 d.1 (s.error y) (s.error d) (s.wind y) (s.wind d) := by
    let : Nonempty Extra := ⟨⟨0, 0, 0, 0⟩⟩
    nonstandard
    intro s y d hs hy hd
    let c : Mission := ⟨g, 0, False, fun i => (y i).1, fun i => (d i).1,
      fun i => (s i).error (y i), fun i => (s i).error (d i),
      fun i => (s i).wind (y i), fun i => (s i).wind (d i)⟩
    refine (launch c ?_).granted
    obtain ⟨a', ry, p⟩ := within rx (y := c.X) (hy.mono fun _ h => (norm_fst_le _).trans h)
    obtain ⟨b, rd, t⟩ := within (x := fun _ => 0)
      (Represents.zero (X := Stage) (X₀ := Inp)) (y := c.Y)
      (hd.mono fun _ h => by rw [sub_zero]; exact (norm_fst_le _).trans h)
    rw [sub_zero] at t
    refine ⟨_, _, _, pass.near p, Tickles.small t, ry, rd, False.elim, ?_⟩
    filter_upwards [hs, hy, hd, eventually_funded] with i ok u v _
    have snd : ‖(y i).2‖ ≤ space i := by
      have p : ‖(y i).2 - 0‖ ≤ space i := (norm_snd_le _).trans u
      rwa [sub_zero] at p
    obtain ⟨ex, m⟩ := ok.charge snd
    obtain ⟨ed, n⟩ := ok.charge ((norm_snd_le _).trans v)
    exact ⟨ex, ed, m, n⟩
  exact full.mono fun _ h => ⟨h _ _ _⟩

-- Exposure is the sharp comparison for an already given play;
-- actually we need only its solve and initial data.
private lemma expose (launch : ∀ c : Mission, c.Admitted → c.Solved) : Exposure := by
  refine ⟨Tickles.small, ?_⟩
  intro g z a v d x y e j w u _ _ pass tick rx ry he hj plays
  let c : Mission := ⟨g, v, Light d.2.1.1, x, y, e, j, 0, 0⟩
  have goes : c.Admitted := by
    refine ⟨z, a, d, pass, tick, rx, ry, id, ?_⟩
    filter_upwards [he, hj, eventually_funded] with i ex ed _
    exact ⟨ex.debt, ed.debt, .zero _, .zero _⟩
  refine (launch c goes).sharp (holds_of_all fun _ => rfl) ?_
  filter_upwards [plays] with i ok
  refine ⟨?_, ok.start, ok.begin⟩
  have dry (l : Chamber.Load) : plus l 0 = l := add_zero _
  rw [Trial.A, Trial.B,
      show (c.trial i).mist = 0 from rfl, show (c.trial i).dmist = 0 from rfl,
      dry, dry]
  exact ok.sol

end Mission
end Receipt

open Cage ChamberPackets Chamber R

/-! ### Assembly -/

theorem activate [KernelTheory] [SpeedTheory] [SpeedJetTheory]
    [PreserveCore] [Entry.WarmTheory] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart Cache.Pins Premiere.OK Venue.Ap Downbeat.Prepares
      AmbientField.Matinee AmbientField.TrajectoryColumnBounds.Prices AmbientField.Playback
        Tests.Cuts.Layer Tests.Weight.Layer Tests.Weight.OK
      Root.TunedTable Script.Credited Script.Ready Lilt.Latent
      Guardline Dispersal Classic Portico Fortified
      Machine.OK SmallCoins LampHeld VX.Ward Scenery.Playbill)
      (Charter : Exposure) := by
  filter_upwards [Entry.WarmTheory.invoke] with p warm
  intros
  have cap := capital
  have launch (c : Mission) (h : c.Admitted) : c.Solved :=
    Mission.dispatch warm (passage cap) (Mission.chords cap day h) (Mission.bookings cap h)
  exact ⟨Mission.charter launch, Mission.expose launch⟩

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
