module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MainDistinct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNewsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsRCE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.Calibrate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.R4
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterConventions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.RandomProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Endgame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry

/-!
# Proofs of main results (asymptotically flat)

For the principal results, see `principalAB` and `principalC`. See first
`programmableVisibility` and `creasedPassage` for the full versions with applications.
See also `Future.smoothFutures` for the general smooth futures result used in this solution.

Assembly notation (see `Tactic.Assemble`): `flat% thm` applies a theorem to the
assembled proofs/definitions for its assumptions in our current context;
`crease% thm` is the same with settings appropriate for Theorem C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

-- The last few steps here assemble proofs of thousands of lemmas.

set_option Elab.async false
set_option maxHeartbeats 40000000

open scoped Assemble

local macro "flat% " f:ident : term =>
  `(assembled% $f
      (axes := [Ultra.UIdx])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices]))

local macro "crease% " f:ident : term =>
  `(assembled% $f
      (axes := [Ultra.UIdx])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.C]))

local macro "discharge_flat" : tactic =>
  `(tactic| solve_assembled
      (axes := [Ultra.UIdx])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices]))

public section

theorem programmableVisibility : ProgrammableVisibility := by
  intro r hr
  let target : Target := ⟨r, hr⟩
  refine Engine.calibrationBandA.mono ?_
  rintro f ⟨hf, calibrate⟩
  refine ⟨hf, ?_⟩
  intro s hs ha hb
  refine calibrate s hs ha hb _ ?_
  clear calibrate hf hs ha hb
  unfold Engine.CalA
  intros
  subst f
  subst s
  -- After calibration, choose a common stride.
  refine (flat% Engine.chooseA) ?_
  intros
  -- Launch with these settings, including the now fixed dials.
  refine ⟨flat% Obs.Control.dials, (flat% Endgame.success) ?_⟩
  -- Run the argument with a sequence of data as in the launch lemma.
  intro d _ _ _ _ _ _
  let run : Run := Target.run d
  exact flat% Endgame.programmed

theorem creasedPassage : CreasedPassage := by
  let target : Target := ⟨100, le_rfl⟩
  refine Engine.calibrationBandC.mono ?_
  rintro f ⟨hf, calibrate⟩
  refine ⟨hf, ?_⟩
  intro s hs ha hb
  refine calibrate s hs ha hb _ ?_
  clear calibrate hf hs ha hb
  unfold Engine.CalC
  intros
  subst f
  subst s
  refine (crease% Engine.chooseC) ?_
  intros
  refine (crease% Endgame.success) ?_
  intro d _ _ _ _ _ _
  let run : Run := Target.run d
  exact crease% Endgame.creased

theorem principalAB : PrincipalAB := Endgame.principalAB programmableVisibility

theorem principalC : PrincipalC := Endgame.principalC creasedPassage

/-! ## Auxiliary results and applications -/

theorem Cau.devAPI : Cau.DevAPI := by discharge_flat

theorem divergenceFree : Cau.Plus.DivergenceFreeAPI := by discharge_flat

theorem Obs.conventions : Obs.Conventions := by discharge_flat

theorem kAPI : KAPI := by discharge_flat

theorem parallelAPI : ParallelAPI := by discharge_flat

theorem distinctFamilies : DistinctFamilies := flat% distinctFamilies_of_api

lemma NewsConclusion.radiation {u : Set Data} {c : DevPred} (h : NewsConclusion u)
    (ok : ∀ d ∈ u, HasDev c d) :
    ∃ (k : ℕ) (s : Set News), s.Nonempty ∧ News.OpenAtOrder k s ∧ News.PulseDense s ∧
      ∀ f ∈ s, HasRadiation c f := by
  obtain ⟨_, _, hne, hopen, pulse, news⟩ := h
  refine ⟨_, _, hne, hopen, pulse, fun f hf => ?_⟩
  obtain ⟨d, hd, ret⟩ := news f hf
  obtain ⟨_, _, _, _, mg, data, features⟩ := ok d hd
  exact ⟨_, _, _, _, mg, ret mg data, features⟩

theorem newsDivision : NewsDivisionAPI := by discharge_flat

theorem newsCE : NewsCEAPI := by discharge_flat

theorem Computation.Randomness.prescription : Computation.Randomness.Prescription := by discharge_flat

theorem simultaneousPrescription : SimultaneousPrescription :=
  @Endgame.prescription Computation.Randomness.prescription programmableVisibility

theorem twoRandomExponents : TwoRandomExponents :=
  @Endgame.randomness Computation.Randomness.prescription programmableVisibility

namespace Future
open Zone

theorem smoothAPI : SmoothAPI := by discharge_flat

theorem supplies : Supplies Experiment.concreteSet := flat% Zone.Experiment.supply

theorem smoothFutures : SmoothFutures Experiment.concreteSet :=
  @SmoothAPI.result smoothAPI _ supplies

end Future

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
