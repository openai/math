module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchCentersQuiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.AnalyticExamplesAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Premises
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Witness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchPositive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong

/-!
# Lifting launches to open conclusions

Wrap up both lifts, retaining the exact center in both neighborhoods.
Doing the future construction *first* for sequences avoids uniform width
choices. Past completeness and the radiation conclusion can instead use
a single center.

See `Launch.Lift` for the wide case strategy and `StrongLift` for the
strong topology contract. `success_quiet` is used to assemble the principal
results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

open Filter Interior RestMass
open scoped Matrix.Norms.Elementwise

/-! ## All-orders refinement -/

open Set Topology in
private lemma rapid {m R : ℝ} {d e : Data} (hd : d.StaticEnd m R) (c : ℕ → ℝ)
    (he : ∀ i x, R ≤ rad x →
      Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ i (e - Data.schwarzschild m) x‖ ≤ c i)
    (j : ℕ) :
    ∃ r, ∀ i ≤ j, ∀ x, r < rad x →
      (1 + rad x) ^ (i+3) * ‖iteratedFDeriv ℝ i (e - d) x‖ ≤ 1 := by
  apply Strong.rapid (R := R) c
  intro i x hR
  have eq : e - d =ᶠ[𝓝 x] e - Data.schwarzschild m := by
    filter_upwards [(continuous_rad.tendsto x).eventually (lt_mem_nhds hR)] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hd y hy.le]
  rw [(eq.iteratedFDeriv ℝ i).eq_of_nhds]
  exact he i x hR.le

private lemma analytic_all [WideAPI] [StrongLift] {v} {k : ℕ}
    (hv : StrongOpen k v) (h : Ana.AnalyticExamples v) :
    Ana.AnalyticExamplesAll v := by
  obtain ⟨m, hm, d, e, R, hd, he, hs, ha, heff, C, hc, bound⟩ := h
  have w := hv.strong _ _ _ hd
  have s (j) := StrongLift.of_static w.toSmoothVac w.pos hs j
  have u (j) : Wide j d := Wide.of_static w.toSmoothVac hs
  refine ⟨m, hm, d, e, R, ⟨hd, fun j => ⟨s j, u j⟩⟩, ⟨he, fun j => ?_⟩, hs, ha, heff, C, hc, bound⟩
  obtain ⟨_, fast⟩ := rapid hs (fun n => C * (C * n) ^ n) bound j
  exact Strong.both_of_rapid (s j) (u j) (hv.strong _ _ _ he).toSmoothVac
    (StrongLift.contDiff_model w.pos _) fast

/-! ## Joint lifting -/

private lemma select_series {Q : ℕ → ℝ → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, Q n x) :
    ∃ ε : ℕ → ℝ, ∀ᶠ n in atTop, Q n (ε n) :=
  ⟨fun n => Classical.epsilon (Q n), h.mono (fun _ => Classical.epsilon_spec)⟩

private lemma wide_restrict [WideAPI] {j k : ℕ} (h : j ≤ k) {u}
    (hu : WideOpen j u) :
    WideOpen k {d | d ∈ u ∧ Wide k d} where
  wide _ hd := hd.2
  isOpen d hd := by
    obtain ⟨ε, hε, he⟩ := hu.isOpen d hd.1
    exact ⟨ε, hε, fun e hw h' =>
      ⟨he e (hw.mono h) ((WideAPI.mono h _).trans_lt h'), hw⟩⟩

variable [WideAPI] [StrongLift]
  [Target] [BaseStation] [BiGauge] [BiSeries] [Scene]
  [LaunchBase] [RestMass] [RestTail]

/-- Extract neighborhoods in both topologies from successful runs.
Only concerns running forward from the data. If the wide conclusion
is not needed one can take `P := fun s d => s = true → ...`. -/
public theorem neighborhoods (P : Bool → Data → Prop)
    (ok : ∀ d : ℕ → Data,
      letI : Run := Target.run d
      ∀ [FlatRun] [LaunchMode] [LaunchConvergence] [StrongConvergence]
        [WaveRequest] [WaveLaunch], ∀ᶠ n in atTop, P LaunchMode.strong (d n)) :
    ∀ c, Premises c → ∃ j k, ∀ᶠ n in atTop,
      SpliceWitness (c n) ∧ ∃ u v,
        WideOpen j u ∧ c n ∈ u ∧ (∀ d ∈ u, P false d) ∧
        StrongOpen k v ∧ (μ, 0, c n) ∈ v ∧ (∀ m b d, (m, b, d) ∈ v → P true d) := by
  rintro c ⟨hc, witness, start⟩
  obtain ⟨ε, start⟩ := select_series start
  have pos : ∀ᶠ n in atTop, 0 < ε n := start.mono fun _ h => h.1
  let q := Scene.j0 + 1
  -- Any of the sufficiently tight perturbations is a wave launch.
  have h (d : ℕ → Data) [LaunchMode] (hw : @LaunchConvergence (Target.run d) _)
      (hv : @StrongConvergence (Target.run d) _ _ _)
      (hnear : ∀ᶠ n in atTop, ∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i (d n - c n) x‖ < ε n) :
      ∀ᶠ n in atTop, P LaunchMode.strong (d n) := by
    let : Run := Target.run d
    let : FlatRun := ⟨fun _ => rfl⟩
    let : WaveRequest := ⟨fun n => request n (d n) 0⟩
    have hw' : LaunchConvergence := hw
    have hv' : StrongConvergence := hv
    have : WaveLaunch := by
      constructor
      filter_upwards [start, hc.tail, LaunchConvergence.wide, hnear] with n hs hc hd hn
      apply hs.2 hd.cd.contDiffOn (fun x _ => Data.vacAtΛ_zero.mpr (hd.vac x)) (by
        rw [abs_zero]; exact hs.1.le)
      exact ⟨hs.1.le, fun _ _ =>
        ((hd.contDiff q).sub (hc.1.contDiff q)).contDiffAt,
        fun x _ => jnorm_le_iff.mpr fun i hi => (hn i hi x).le⟩
    exact ok d

  obtain ⟨j, hj⟩ := hc.eventually_wide_ok (P := P false) ⟨μ, RestTail.tail⟩ pos q
    (fun d hw hn => by
      let : LaunchMode := ⟨false, 0, 0⟩
      let : Run := Target.run d
      exact h d hw ⟨by intro; contradiction, by intro; contradiction, by intro; contradiction⟩ hn)
  obtain ⟨k, hk⟩ := StrongLift.eventually_strong_ok (P := P true) hc RestTail.pos
    RestTail.tail pos q
    (fun d L hL hw hv hn => by
      rw [← hL]
      let := L
      exact h d hw hv hn)
  refine ⟨j, k, ?_⟩
  filter_upwards [witness, hj, hk] with n hw hj hk
  obtain ⟨u, hu, hcu, ok⟩ := hj
  obtain ⟨v, hv⟩ := hk
  exact ⟨hw, u, v, hu, hcu, ok, hv⟩

/-- From good launches to joint open conclusions (retaining the center). -/
public theorem success_quiet [Past.Stability] [CentersQuiet] [Ana.AnalyticDatumAPI]
    [Constraint.KID_API] [PositiveAPI] {conclusion : Bool → DevPred}
    (ok : ∀ d : ℕ → Data,
      letI : Run := Target.run d
      ∀ [FlatRun] [LaunchMode] [LaunchConvergence] [StrongConvergence]
        [WaveRequest] [WaveLaunch], ∀ᶠ n in atTop,
        Past.Complete (d n) → HasDev (conclusion LaunchMode.strong) (d n)) :
    ∀ c, Premises c → ∀ᶠ n in atTop, Success conclusion (fun u v =>
      (∃ m R : ℝ, 0 < m ∧ (c n).StaticEnd m R ∧ c n ∈ u ∧ (m, 0, c n) ∈ v ∧
        QuietCenter (c n) ∧ ∀ j, Wide j (c n)) ∧
      Ana.AnalyticExamplesAll v ∧
      ∀ d ∈ u, SpliceWitness d ∧ d.PositiveMass) := by
  let goal b d := Past.Complete d → HasDev (conclusion b) d
  intro c hc
  obtain ⟨a, b, late⟩ := neighborhoods goal ok c hc
  filter_upwards [late, hc.1.tail, CentersQuiet.quiet c hc.1] with
    n ⟨wit, u, v, hu, hcu, wide, hv, hcv, strong⟩ tail hq
  obtain ⟨R, hR⟩ := RestTail.tail
  have static : (c n).StaticEnd μ (max 1 R) :=
    fun x hx => (tail.2 x ((le_max_left _ _).trans hx)).trans
      (hR x ((le_max_right _ _).trans hx))
  -- Past completeness for this center's neighborhoods.
  obtain ⟨r, past⟩ := Past.Stability.exists_open hq
  refine ⟨max 100 (max a (max b r)), fun j hj => ?_⟩
  obtain ⟨hj100, hj⟩ := max_le_iff.mp hj
  obtain ⟨ha, h⟩ := max_le_iff.mp hj
  obtain ⟨hb, hr⟩ := max_le_iff.mp h
  obtain ⟨p, hp, hcp, past⟩ := past j hr
  obtain ⟨w, hw, hcw, pos⟩ := PositiveAPI.nbhd hj100 (hp.wide _ hcp) static RestTail.pos
  let s := (p ∩ w) ∩ ({d | d ∈ u ∧ Wide j d} ∩ {d | Wide j d ∧ SpliceWitness d})
  have hs : WideOpen j s :=
    (hp.inter hw).inter ((wide_restrict ha hu).inter (witness_open (by omega)))
  have wc := hp.wide _ hcp
  have hcs : c n ∈ s := ⟨⟨hcp, hcw⟩, ⟨hcu, wc⟩, wc, wit⟩
  obtain ⟨t, ht, hct, sub, into, boosts⟩ := StrongLift.restrict hb static hs hcs hv hcv
  refine ⟨s, t, μ, hs, ht, boosts, into, ?_, ?_, ?_⟩
  · exact fun d hd => wide d hd.2.1.1 (past d hd.1.1)
  · exact fun m b d hd => strong m b d (sub hd) (past d (into m b d hd).1.1)
  · exact ⟨⟨μ, _, RestTail.pos, static, hcs, hct, hq,
        fun _ => Wide.of_static tail.1 static⟩,
      analytic_all ht (Ana.AnalyticDatumAPI.build ht hct static wit),
      fun d hd => ⟨hd.2.2.2, pos d hd.1.2⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
