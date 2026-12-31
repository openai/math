module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksLadderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksOuterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.BlocksStageMove

/-!
# Proof of the ladder result

We combine:

* a smooth staircase with distinguished pairs arbitrarily late;
* the anchor and fill results at those stations;
* the stirring results along paths.

After fixing regularity paying also for stirring, we can go as far
as needed along the staircase per rung.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Cyl Render Vacuum DeckStat Set Filter Wrap
open scoped Topology unitInterval
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace BlocksBuild

def Launchpad (l : ℕ) (x : Seed) : Prop :=
  ∀ R : ℝ, ∃ P : Plan,
    P.TwinReady l univ (met x.1) (lightOf x) ∧ R ≤ P.B

variable {test : Pair.Test} {F : ℝ → Box} {l N : ℕ} {Head : ℕ → Box → Seed → Prop}

/-- Pick the rungs, and the stirred paths. -/
theorem pick (play : Play test l N Head)
    (ready : ∀ n, ∀ᶠ t in atTop, Ready test N n (F t))
    (cont : ∀ᶠ t in atTop,
      (seedC (gasMode 2) N).Tendsto (fun s => (F s).seed) (𝓝 t) (F t).seed)
    (knots : ∃ᶠ t in atTop, Cone.Center.Berth l (F t).seed ∧ Launchpad l (F t).seed)
    (m : ℕ → ℕ) :
    ∃ gas : Ladder Seed, GasTrack l gas ∧
      (∀ n b t, Damping.Gentle (m n) (gas.arm n b t).1 ∧
        Course.Bare (m n) 1 (gas.arm n b t).1 ∧ Lit (gas.arm n b t).1) ∧
      (∀ n, n ≠ 0 → ∀ t, Course (m n) 1 (gas.spine n t).1) ∧
      Launchpad l gas.anchor := by
  -- Knots late enough for this rung and the next
  choose z hz using fun n => eventually_atTop.1 ((ready n).and cont)
  let k i := max (m i) (m (i+1))
  choose t kt ht using fun i => (knots.and_eventually
    ((eventually_ge_atTop (z (m i))).and ((eventually_ge_atTop (z (m (i+1)))).and
      (ready (k i))))).exists
  -- Tips, each serving two requests
  choose y Y using fun i => play.exists_head _ _ (ht i).2.2
  have now i : Head (m i) (F (t i)) (y i) := play.mono _ _ _ _ (le_max_left ..) (Y i)
  have next i : Head (m (i+1)) (F (t i)) (y i) := play.mono _ _ _ _ (le_max_right ..) (Y i)
  have stub i : Join l (Node l (m i)) (y i) (F (t i)).seed :=
    (play.spoke _ _ _ (now i)).2
  have shelf i : Join l (Stirred l (m (i+1))) (y i) (y (i+1)) := by
    -- Work over the raw segment
    let f (s : I) := (1 - (s : ℝ)) * t i + s * t (i+1)
    have late s : z (m (i+1)) ≤ f s := by
      dsimp [f]
      nlinarith only [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr (ht i).2.1),
        mul_nonneg s.2.1 (sub_nonneg.mpr (ht (i+1)).1)]
    have cf : Continuous f := by unfold f; fun_prop
    refine play.path _ (F ∘ f) (fun s => (hz _ _ (late s)).1) ?_ _ _ ?_ ?_
    · intro s ε hε
      exact (cf.tendsto s).eventually ((hz _ _ (late s)).2 ε hε)
    · simpa [f] using next i
    · simpa [f] using now (i+1)
  -- Concatenation data. The first edge can just reverse stub 0.
  let start : ℕ → Seed
    | 0 => (F (t 0)).seed
    | i+1 => y i
  have spine : ∀ i, Join l
      (fun x => Node l (m i) x ∧ (i ≠ 0 → Course (m i) 1 x.1)) (start i) (y i) := by
    rintro (_|i)
    · exact Gauge.Links.mono (Gauge.Links.symm (stub 0))
        (fun _ h => ⟨h, fun hn => (hn rfl).elim⟩)
    · exact Gauge.Links.mono (shelf i) (fun _ h => ⟨h.toNode, fun _ => h.course⟩)
  unfold Join Gauge.Links at stub spine
  choose a a0 a1 an _ ac using spine
  choose b b0 b1 bn _ bc using stub
  let gas : Ladder Seed := ⟨a, b⟩
  have nodes (i j s) : Node l (m i) (gas.arm i j s) := by
    cases j
    · exact (an i s).1
    · exact bn i s
  refine ⟨gas, ?_, fun i j s =>
    ⟨(nodes i j s).gentle, (nodes i j s).bare, (nodes i j s).lit⟩,
    fun i hi s => (an i s).2 hi, ?_⟩
  · exact {
      step i := (a1 i).trans (a0 (i+1)).symm
      seam i := (a1 i).trans (b0 i).symm
      seed i j s := (nodes i j s).gas
      cont i := fun | false => ac i | true => bc i
      berth i := by change Cone.Center.Berth _ (b i _); rw [b1]; exact (kt i).1
    }
  · change Launchpad l (a 0 0)
    rw [a0]
    exact (kt 0).2

end BlocksBuild

open BlocksBuild

public theorem makeBlocksAPI [Spec.Spectral] [Boxes] [Wrap.API] [Props] [OuterAPI] : BlocksAPI := by
  obtain ⟨test, sound, columns, p, stair⟩ := Spec.Spectral.stair
  obtain ⟨B, maker⟩ := Boxes.exists_maker
  constructor
  filter_upwards with l
  obtain ⟨N, hx, hN⟩ := ((Wrap.API.play l).and (eventually_ge_atTop (2*l+200))).exists
  obtain ⟨Head, play⟩ := hx test sound
  let F := B ∘ p
  have ready : ∀ n, ∀ᶠ t in atTop, Ready test N n (F t) :=
    fun n => Wrap.ready stair maker N n (by omega)
  refine pick play ready ?_ ?_
  · filter_upwards [ready 0] with t ht
    exact ((maker.smooth stair.valid stair.smooth t).seedAt
      (.of_forall fun u => (maker.valid (stair.valid u)).toScene)
      ht.high).tendsto_gas _
  -- Both cap results at the same distinguished stations
  have knots : ∃ᶠ t in atTop, Pair.Distinguished test (p t) :=
    frequently_atTop.mpr stair.distinguished
  refine (knots.and_eventually ((eventually_gt_atTop (0:ℝ)).and (ready (N+500)))).mono ?_
  rintro t ⟨dt, pos, ht⟩
  have hp : (F t).p = p t := maker.pair _
  obtain ⟨move, y, G, stage⟩ := Props.deliver (n := N)
    columns stair maker pos dt (by omega) (hp ▸ ht.extra)
  rw [← hp] at move dt
  obtain ⟨-, light, weight⟩ := play.station _ _ ht
  refine ⟨⟨weight dt, y, G, stage.mono (by omega)⟩, ?_⟩
  have he : lightOf (F t).seed = (F t).B ^ 2 := by
    change Gas.phys (Gas.light (F t).g ((F t).launch ^ 2)) = _
    rw [light, Gas.promote_sq]
  intro R
  obtain ⟨_, ⟨P, hp', rfl⟩, hr⟩ :=
    ((OuterAPI.make hN ht.high ht.live move).and (eventually_ge_atTop R)).exists
  exact ⟨P, he.symm ▸ hp', hr⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.makeBlocksAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
