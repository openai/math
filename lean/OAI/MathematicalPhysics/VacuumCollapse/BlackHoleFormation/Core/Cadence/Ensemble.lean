module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Desk

/-!
Taking in the I estimates; also, constructing a phase reference and
completing the score when we have a worker for E that respects
synchronization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! Providers for the uniform base, trajectory estimates in chamber I,
and launch-asymptotic convergence in that chamber. -/

public section

theorem uniform [Target] [BaseStation] [BaseOK] [BiGauge] [ECore] [EBase] [IBase] [Level] :
    UniformBase := by
  let K := {x : V 4 | x 0 ∈ Icc 0 (0+P) ∧ rad (sp x) ≤ 0.1302}
  have hi : Returns zone K i := by
    intro x hx
    obtain ⟨k, y, hy, rfl⟩ := center 0 x
    refine ⟨shift k, period_z BaseOK.period_i k, y, ⟨hy, ?_⟩, add_comm ..⟩
    change rad (sp (shift k + y)) < _ at hx
    rw [sp_add, shift, sp_tx, zero_add] at hx
    exact hx.le
  have he := returns_frame 0 BaseOK.period_e EBase.per
  exact {
    bounded_i := hi.bounded compact_box Level.cd
    bounded_e := he.bounded (compact_frame _) EBase.cd
    slice_i := hi.stable compact_box Level.cd.continuous (fun x hx =>
      IBase.sliced x (hx.2.trans_lt (by norm_num)))
    slice_e := he.stable (compact_frame _) EBase.cd.continuous (fun x _ => EBase.sliced x)
  }

open scoped SmoothBranching.Assembly.Target

variable [Run] [BaseStation] [IField]

omit [Run] [BaseStation] [IField] in
lemma disk {x : V 4} (hx : x ∈ zone) : sp x ∈ Interior.disk :=
  (show rad (sp x) < 0.1302 from hx).trans (by norm_num)

open SmoothBranching.Interior SmoothBranching.WaveRequest in
omit [Run] [BaseStation] in
private lemma tunnel_tube [Service] [IZone] [IMargin] [IRule] :
    tunnel ⊆ tube := by
  have hm : -Service.margin ≤ -IField.margin := IRule.eq.symm ▸ neg_le_neg IMargin.le
  exact fun _ hx => ⟨hm.trans_lt hx.1, Cadence.disk hx.2⟩

open SmoothBranching.Interior SmoothBranching.WaveRequest in
theorem trajectory [BiGauge] [BiSeries] [Scene] [Service] [Refrain] [LocalAPI]
    [WaveRequest] [IPerformance] [WaveLaunch] [IZone] [IMargin] [IRule] :
    Trajectory where
  near_i := by
    intro ε he
    filter_upwards [LocalAPI.close ε he] with n hn x hx
    obtain ⟨a, b⟩ := hn (req n) x (tunnel_tube hx)
    rw [IPerformance.iEq]
    exact ⟨a.of_le (finite _), b⟩
  near_d := by
    intro ε he
    filter_upwards [LocalAPI.drift_small ε he] with n hn t _
    rw [IPerformance.cEq, sub_zero]
    exact ⟨((cd_d (LocalAPI.drift ..).1).of_le (finite _)).contDiffAt, hn _ _⟩
  drift := by
    filter_upwards with n
    rw [IPerformance.cEq]
    exact ⟨(LocalAPI.drift n (req n)).2 _ LocalAPI.margin_pos, (LocalAPI.drift ..).1⟩
  small := squeeze_zero_norm' (WaveLaunch.ok.mono fun n h => by
    rw [← h.lam_eq]; exact h.ready.lam_small) LocalAPI.budget
  higher := by
    filter_upwards [LocalAPI.close 1 zero_lt_one] with n hn
    rw [IPerformance.iEq, IPerformance.cEq]
    obtain ⟨C, b, d⟩ := LocalAPI.higher n (req n)
    refine ⟨⟨C, fun x hx =>
        ⟨(hn _ x (tunnel_tube hx)).1.of_le (finite _), b x (tunnel_tube hx)⟩⟩,
      C, fun x _ => ⟨?_, d x⟩⟩
    exact ((cd_d (LocalAPI.drift ..).1).of_le (finite _)).contDiffAt

theorem i_shallow [Trajectory] [BaseOK] [UniformBase] [IBase] [IFacts] :
    IShallow := by
  have le : (order Run.r : ℕ∞ω) ≤ reserve Run.r :=
    Nat.cast_le.mpr (by unfold order reserve; omega)
  have h : ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
      TendsCAt (order Run.r) shallowI copy i p :=
    fun _ ht hx => (Trajectory.slide_i tendsto_shallower_fst
      (.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le)
      (fun _ => period_n BaseOK.period_i _) ⟨ht, hx⟩).of_le le
  exact {
    tends := h _
    smooth := IFacts.smooth
    temporal := temporal h
    tends_c t := (Trajectory.slide_c tendsto_shallower_fst _ t).of_le le
    drift := Trajectory.drift
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.uniform
  BlackHoleFormation.Core.Cadence.trajectory BlackHoleFormation.Core.Cadence.i_shallow

end

/-!
# Obtaining a score

The workers compare any two good requests. We choose one such request,
if available, to set the phase reference—even before launch. After launch
we know an example of a good request, the launched one itself. Comparing
it both to its shift and to the reference gives the score.
-/

section

open scoped SmoothBranching.Assembly.Target SmoothBranching.Assembly.Worker
open SmoothBranching.Interior SmoothBranching.Interior.Service SmoothBranching.Merger.EWorker

variable [Service] [EWorker]

private def onStage (n : ℕ) (r : ERequest) : Prop :=
  r.n = n ∧ good r ∧ ∃ a, r.i = (run n a).u ∧ r.c = (run n a).c

local instance : Nonempty ERequest := ⟨⟨0, 0, 0, 0⟩⟩

private def refReq (n) := Classical.epsilon (onStage n)

@[instance_reducible] public def guide : Guide where
  i n := (refReq n).i
  e n := solve (refReq n)
  d n := deriv (refReq n).c

attribute [local instance] guide

variable [Run] [BaseStation] [BiGauge] [BiSeries] [Scene] [Stride] [Refrain] [LocalAPI]

private lemma compare {n} {r s} (hr : onStage n r) (hs : onStage n s)
    {T} (hT : T = 0 ∨ T = Refrain.T n) :
    InSync T r s := by
  obtain ⟨a, ai, ac⟩ := hr.2.2
  obtain ⟨b, bi, bc⟩ := hs.2.2
  obtain ⟨hi, hc⟩ := LocalAPI.echo n a b T hT
  have sub : inLane.tail ≤ chamberTail :=
    inf_le_inf_left _ (principal_mono.mpr fun _ h => Cadence.disk h)

  constructor
  · rw [ai, bi]
    exact (hi.mono sub).congr (.of_forall fun x => by dsimp only; rw [add_comm x])
  · rw [ac, bc]
    exact hc.congr (.of_forall fun x => by dsimp only; rw [add_comm x])

variable [Duet]

private lemma lock {n} {r} (hr : onStage n r) :
    inLane.Lock (Refrain.T n) r.i (Guide.i n) ∧
    outLane.Lock (Refrain.T n) (solve r) (Guide.e n) ∧
    driftLane.Lock (Refrain.T n) (deriv r.c) (Guide.d n) := by
  have hp : ∃ k : ℤ, Refrain.T n = k*P :=
    ⟨Refrain.reps n * (Stride.reps : ℤ), by
      simp [Refrain.T, Stride.T, mul_assoc]⟩
  have hs : onStage n (refReq n) := Classical.epsilon_spec ⟨r, hr⟩
  have a := compare hr hr (.inr rfl)
  have b := compare hr hs (.inl rfl)
  have e := Duet.sync hr.2.1 hr.2.1 rfl hp a
  have f := Duet.sync hr.2.1 hs.2.1 (hr.1.trans hs.1.symm) ⟨0, by simp⟩ b
  refine ⟨⟨a.field, b.field.congr ?_⟩, ⟨e, f.congr ?_⟩, ⟨?_, ?_⟩⟩
  · filter_upwards with x
    simp; rfl
  · filter_upwards with x
    simp; rfl
  · rw [drift_tail]
    exact a.drift
  · rw [drift_tail]
    exact b.drift.congr (.of_forall fun _ => by dsimp only; rw [zero_add]; rfl)

public theorem score [IField] [WaveRequest] [IPerformance] [EReady] [Trajectory] [NearE] :
    Score := by
  have h : ∀ᶠ n in atTop, onStage n (request n) :=
    EReady.often.mono fun n hn => ⟨rfl, hn, WaveRequest.req n, IPerformance.iEq _,
      IPerformance.cEq _⟩
  have sub : inLane.forward ⊆ tunnel := fun _ hx =>
    ⟨(neg_neg_of_pos IField.margin_pos).trans hx.2, hx.1⟩
  exact {
    near_i := (Trajectory.near_i.of_le (high_le _)).restrict sub
    near_e := NearE.ok
    near_d := Trajectory.near_d.of_le (high_le _)
    lock_i := h.mono fun _ hn => (lock hn).1
    lock_e := h.mono fun _ hn => (lock hn).2.1
    lock_d := h.mono fun _ hn => (lock hn).2.2
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.guide BlackHoleFormation.Core.Cadence.score

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
