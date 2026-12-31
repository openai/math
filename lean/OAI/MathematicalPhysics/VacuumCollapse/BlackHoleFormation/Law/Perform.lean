module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePattern
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceScript
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.CordEcho
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Level
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Performing in rhythm

Before any probing we can choose the score from the calibrated
station (its short period) and the longer-term predictions, fixing
one law across the row.

Check after probing that launches indeed play the score:
* shallow convergence transports the strict accent of a short
  period even on the very first beats;
* deep tracking at a single fixed launch records the predicted
  echo, possibly one very long extended period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section

section
namespace Law

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)
namespace Perform
open SmoothBranching

open Core SmoothBranching.Merger
open SmoothBranching.BaseStation (P)
open SmoothBranching.ECore (Γ)
open CoreOut SmoothBranching.ADS.Star SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Geometry SmoothBranching.Closed
open scoped SmoothBranching.Assembly.Merger

attribute [local instance] pattern

/-! ## Planning -/

private lemma regular (r : ℕ) : 4 ≤ (order r : ℕ∞ω) := by
  exact_mod_cast (show 4 ≤ order r by unfold order; omega)

section
variable [BaseStation] [Candidate] [Plus]

private structure Beat where
  d : ℝ
  b : ℝ
  dt : ℝ
  k : ℕ
  pos : 0 < k
  period : P = k * dt
  tune : Tune
  chases : Candidate.challenge.chases tune.L tune.j
  order : tune.j = Plus.j
  listen : Listen Candidate.Q tune d b dt BaseStation.e (edge BaseStation.e rim stop)

variable [PlaysEtude]

private def beat : Beat := Classical.choice (by
  obtain ⟨z,d,b,t,hc,hj,⟨k,hk,hp⟩,h⟩ := PlaysEtude.etude
  exact ⟨⟨d,b,t,k,hk,hp,z,hc,hj,h⟩⟩)

private def motif : Motif :=
  ⟨Candidate.Q, beat.tune, beat.dt, beat.d, beat.b⟩

variable [Refrain] [Stride] [Reprise] [Core.Echo] [Emit.Badge]

private def rounds (n : ℕ) := Refrain.reps n * Stride.reps

private def score (n : ℕ) : Score where
  toMotif := motif
  k := rounds n * beat.k
  ρ := Reprise.ρ n
  decay := Emit.Badge.decay n
  limit := ⟨(Core.Echo.h n).toRadGraph, Reprise.ge n⟩

private lemma duration (n : ℕ) : (score n).duration = Refrain.T n := by
  simp only [Score.duration, score, motif, rounds, Refrain.T, Stride.T, Nat.cast_mul, mul_assoc,
    beat.period]

/-- Select a law for this score before probing. -/
@[instance_reducible] def plan [Composer] [CandidateOK] : RowPlan :=
  ⟨fun n => (beat.tune, (Composer.compose (score n) CandidateOK.wins).choose)⟩

/-! ## Deep tracking -/

variable [BaseOK] [Run] [ECore] [IField] [EField] [EmitterStart] [Passage] [Folds]

private def launch (n : ℕ) : Core :=
  {actual n with T := Refrain.T n, x := Emit.Badge.x n, decay := Emit.Badge.decay n}

private lemma deep [Target] {n : ℕ} {b : ℝ} (hr : Reprise.Valid n)
    (he : Core.Echo.Valid n) (h : Reprise.Track n b) (ht : Core.Echo.Track n)
    (hp : Reprise.ρ n ∈ Icc (0.8:ℝ) 1.2) : (score n).Match (launch n) where
  dt := beat.listen.pos
  k := Nat.mul_pos (Nat.mul_pos (Refrain.pos _) Stride.pos) beat.pos
  rate := hp
  valid := beat.listen.valid
  large := (beat.listen.hit 0).price.1
  d := beat.listen.small
  b := beat.listen.south
  room t x hx := ⟨he.basic.lower trivial hx, he.basic.upper trivial hx⟩
  metric p := by
    rw [duration]
    change Reprise.ge n _ = Real.exp (2 * Reprise.ρ n * _) • Reprise.ge n _
    have id := hr.step (-(p 0 + Refrain.T n))
    rw [neg_add, add_assoc, neg_add_cancel, add_zero] at id
    unfold Reprise.ge expanding
    rw [hr.period_e p, Pi.add_apply, tx_zero, neg_add, id, smul_smul, ← Real.exp_add]
    congr 2
    ring
  radius := duration n ▸ he.period
  time := (duration n).symm
  decay := rfl
  deep := by
    refine ⟨b, ?_⟩
    have w : (score n).window (launch n) b = fun k => {
        g := Coord.window (EField.phys n) (-(k * Refrain.T n))
          (Reprise.scale n b (k * Refrain.T n))
        r := fun q => (Passage.h n).r (q.1 + -(k * Refrain.T n), q.2) } := by
      funext k
      have e : Real.exp b * unit (score n).ρ (launch n) k =
          Reprise.scale n b (k * Refrain.T n) := by
        rw [unit, seam, mul_neg, ← neg_mul]
        rfl
      rw [Score.window, e]
      congr 2
      funext q
      rw [rWin, add_comm]
      rfl
    rw [w]
    obtain ⟨_, hu, hg⟩ := h.rate
    obtain ⟨_, hv, hw⟩ := ht.rate
    exact {
      sliced := fun p => (hr.sliced_e p).smul (Real.exp_pos _)
      cd := contDiff_iff_contDiffAt.mpr fun p =>
        (h.window_e p).contDiffAt.of_le (regular _)
      reg := he.basic.reg
      metric := fun p => (h.window_e p).of_le (regular _)
      radius := fun _ hq => ht.window hq
      fastMetric := ⟨_, hu, fun p => (hg p).of_le (regular _)⟩
      fastRadius := ⟨_, hv, fun _ hq => hw _ _ hq⟩
    }

end

/-! ## All beats, including shallow ones -/

section

variable [BaseStation] [ECore]

private def base : Ticker := ⟨Γ, BaseStation.e⟩

private def sample [EField] [Passage] (i : ℕ × ℤ) : Ticker where
  g p := EField.e i.1 (tx (i.2 * P) 0 + p)
  r q := (Passage.h i.1).r (q.1 + i.2 * P, q.2)

section
variable [Target] [BiGauge] [Level]

private lemma meter [Candidate] [Plus] [PlaysEtude] :
    Tempo.Meter motif base (edge BaseStation.e rim stop) where
  listen := beat.listen
  sheet := Level.edge
  front := ⟨Level.strict.toValid, Level.strict.face⟩

private lemma close [EBase]
    [Run] [Passage] [IField] [EField] [EShallow] [Stride] [Refrain] [Core.Echo] [TracksEcho] :
    base.RegularLimit shallow sample where
  sliced := EBase.sliced
  cd := contDiff_iff_contDiffAt.mpr fun p =>
    (EShallow.tends p).contDiffAt.of_le (regular _)
  reg := {
    pos := fun _ hx =>
      (show (0:ℝ) < 0.14 by norm_num).trans (Level.bounds _ _ hx).1
    cd := fun _ hx => (TracksEcho.tends hx).contDiffAt
  }
  metric p := (EShallow.tends p).of_le (regular _)
  radius _ hq := TracksEcho.tends hq

end

private lemma sample_window [Run] [Passage] [IField] [EField] [Stride] [BaseOK]
    [EmitterStart] [Folds] [Emit.Badge] [Refrain]
    (n j : ℕ) :
    (Ticker.ofCore (launch n)).Window (Tempo.start P j) (sample (n, -(j:ℤ))) := by
  have e : Tempo.start P j = ((-(j:ℤ):ℤ):ℝ) * P := by simp [Tempo.start]
  rw [e]
  constructor
  · intro p
    rw [add_comm p]
    change ∃ _ : ℝ, _ ∧ _ = _ • EField.phys n _
    unfold EField.phys expanding
    exact ⟨_, inv_pos.mpr (Real.exp_pos _),
      (inv_smul_smul₀ (Real.exp_pos _).ne' _).symm⟩
  · rintro ⟨t,x⟩
    rw [Prod.mk_add_mk, add_zero]
    rfl

end

/-! ## Using the chamber certificate -/

private lemma pre {c : Core} {r : ℕ} (hc : Cert r c) : PreVacuum c := by
  obtain ⟨s, _, h, _, wide⟩ := hc.fills
  intro p ht hr hg
  have ht' := (continuous_apply (0 : Fin 4)).continuousAt.eventually (eventually_lt_nhds ht)
  have hs : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  have he : ∀ᶠ q in 𝓝 p, q ∈ eCoords := by
    filter_upwards [ht', (continuous_rad.comp hs).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hr)] with q hq hrad
    exact ⟨hq.le, Ioo_subset_Icc_self hrad⟩
  have eq : c.repaired =ᶠ[𝓝 p] c.ge := by
    filter_upwards [he, hc.horizon.reg.eventually_neg ht.le hg] with q hq hqp
    exact hc.agrees hq hqp.le
  have hm : p ∈ s.ann :=
    ⟨he.self_of_nhds, sub_nonpos.mpr ((sub_neg.mp hg).trans
      (wide _ ht.le _ (rad_angle _)).2).le⟩
  rw [← Coord.ricci_congr eq, ← eq.eq_of_nhds]
  exact (h.region p hm).self_of_nhds.2.2

private lemma market [Composer] {c : Core} {r : ℕ} (hc : Cert r c) (hk : 100 ≤ r)
    {s : Score} (h : s.Match c) : Market s.ρ c where
  pos := hc.chatter.pos
  horizon := hc.horizon.of_le (by exact_mod_cast (show 3 ≤ r + 1 by omega))
  null := hc.null_ge
  reg p hp := ⟨(hc.reg_ge p hp).1.of_le (by decide), (hc.reg_ge p hp).2⟩
  brief := hc.brief
  view := Composer.view h

private lemma daylight [DaylightAPI] {c : Core} {r : ℕ} (hc : Cert r c)
    {ρ : ℝ} (hp : 0 < ρ) (hm : Market ρ c) (he : Emit.Spec ρ (Beacon.profile c) c.gi) :
    Daylight ρ c := by
  refine DaylightAPI.daylight ⟨hp, hm, fun p h => ?_, he⟩
  obtain ⟨_, _, fills, _⟩ := hc.fills
  have f := fills.smooth p h.1 ((radClock_nonpos.mpr h.2).trans zero_le_one)
  exact ⟨f.self_of_nhds.1.of_le (by decide), f.mono fun _ hq => hq.2⟩

/-! ## Performance -/

attribute [local instance] plan

theorem plan_ok
    [Composer] [DaylightAPI] [Tempo.API] [Plus]
    [Target] [Candidate] [CandidateOK]
    [BaseStation] [BiGauge] [ECore] [BaseOK] [PlaysEtude] [Level] [EBase]
    [Stride] [Refrain] [Reprise] [Core.Echo] [Emit.Badge] [RepriseOK] [EchoOK]
    [Run] [Passage] [IField] [EField] [EmitterStart] [Folds]
    [TracksReprise] [TracksEcho] [Emit.Issued] [EShallow] [ActualGood] [Windows] :
    PlanOK := by
  obtain ⟨δ, hd, hit⟩ := Tempo.API.stable beat.k meter close
  constructor
  have hr : Icc (0.8:ℝ) 1.2 ∈ 𝓝 1 := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [RepriseOK.valid, EchoOK.valid, TracksReprise.often, TracksEcho.often,
    RepriseOK.tends_ρ.eventually hr,
    ActualGood.ev, Emit.Issued.spec, eventually_shallower.mp hit, Windows.often]
    with n hr he ht hu hp hg spec hw win
  obtain ⟨_, ht⟩ := ht
  have h := deep hr he ht hu hp
  have le := Refrain.stride_le n
  have hc : Cert Run.r (launch n) := Cert.relabel hg _ _ _ le
  have hm := market hc Run.hr h
  have rise := daylight hc h.rho hm spec
  have plays : (score n).Plays (launch n) :=
    ⟨h, hm, δ, hd, Tempo.API.accent (m := motif) beat.pos beat.period
      (fun j => ⟨_, sample_window n j, hw _⟩)⟩
  have window : Windowable (actual n) beat.tune.j := by rwa [beat.order]
  exact ⟨_, Emit.Badge.x n, Emit.Badge.decay n, le, beat.chases, window,
    (Composer.compose (score n) CandidateOK.wins).choose_spec
      _ plays (pre hc) rise⟩

end Perform
end Law
end

namespace Assembly.Core
open Law
attribute [scoped instance] Perform.plan Perform.plan_ok
end Assembly.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
