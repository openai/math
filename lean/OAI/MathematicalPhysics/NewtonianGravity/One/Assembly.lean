module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Crossing
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Encounter
import OAI.MathematicalPhysics.NewtonianGravity.Outgoing
import OAI.MathematicalPhysics.NewtonianGravity.Volumes
import OAI.MathematicalPhysics.NewtonianGravity.Three.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Rev.Main
import OAI.MathematicalPhysics.NewtonianGravity.One.Flight
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.One.Generic.Center
import OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Install
import OAI.MathematicalPhysics.NewtonianGravity.One.Speed
import OAI.MathematicalPhysics.NewtonianGravity.One.Predict
import OAI.MathematicalPhysics.NewtonianGravity.One.Stage
import OAI.MathematicalPhysics.NewtonianGravity.Stage
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal.Stage
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Stage
import OAI.MathematicalPhysics.NewtonianGravity.One.Complete
import OAI.MathematicalPhysics.NewtonianGravity.One.Link
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Card
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Physical
import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Build
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Theorem
import OAI.MathematicalPhysics.NewtonianGravity.One.Period
import OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.One.Straight
import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Main

/-!
# Assembling the scheduled construction

Paper I Parts I and III, especially ZD and M. Run all stages to get
the link systems, black box for proving positive volume with schedules.
Here relative to Paper III (see root module for the unconditional
results).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Assembly

open Filter

private theorem spine (encounter : Three.EncounterTheorem) (crossing : Three.CrossingAPI)
    (P : Problem) (blue : P.Blueprints) :
    Volume.Result P := by
  -- Installation and scheduling at the isolated interactions.
  have hints := Layout.hints P blue
  have speed := Speed.spec P blue
  have installed := P.installed encounter speed
  have matched := Match.matching P speed hints installed
  obtain ⟨screen, backstage, rep, listen⟩ := Plan.spec Predict.spec P blue matched
  have layout := Layout.geometry P blue screen.posed
  have read := Layout.read P blue screen.posed layout screen.poseCheap
  have straight := Layout.straight P blue screen.posed layout read

  -- Processor data, half flights and links for the full problem.
  obtain ⟨input, digital, loaded⟩ :=
    Problem.Seating.stageSpec Three.geometryTheorem P installed layout read screen backstage
  have term :=
    Problem.Terminal.stageSpec crossing K.spec P installed layout read backstage input loaded
  have half := Problem.Half.stageSpec K.spec P layout read backstage input term
  have join := joinSpec K.spec P layout read straight input half
  have linked := Link.smash P layout read straight screen input term half join rep

  -- Compile one program for the transitions.
  have turn := Problem.canTurnSpec P screen half
  have program := Processor.spec Rev.compilerTheorem P linked turn digital (listen read)

  -- Transfers and volumes on actual runs, including trajectories sent off the train.
  have phys :=
    Problem.physical endsVolume outgoingCriterion P screen layout term digital half join linked
  exact Volume.stage P blue digital linked phys program rep

public theorem construction (encounter : Three.EncounterTheorem) (crossing : Three.CrossingAPI) :
    Volume.Construction := by
  intro N d m hN hd hm ht r pal hg ε hε
  -- Modes and period depend on the palette. The step size may even depend on the
  -- design choices going into the installation at each encounter.
  let D : Three.Dim := ⟨N, N - 3, d, hd, by omega, by omega⟩
  have hp : 2 ≤ D.p := by dsimp [D]; omega
  have card : Fintype.card (Fin N) = Fintype.card (Fin D.p) + 3 := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.size
  obtain ⟨t, ho⟩ := Train.exists_ordered (m := m) card
  obtain ⟨W, δ, hmargin⟩ := hg.margin D
  let base : Problem :=
    ⟨D, hp, m, hm, ht, t, ho, r, pal, hg, W, δ, hmargin,
      1, Nat.one_pos, fun _ => 1, fun _ => Nat.one_pos⟩
  obtain ⟨period, l, hper, hl, blue⟩ := Layout.setup periodSpec Generic.centerSpec base
  let P := { base with period, period_pos := hper, l, l_pos := hl }
  -- Robust tests at a large enough cutoff can be treated on one outer filter.
  obtain ⟨k, hk⟩ := (P.eventually_outer.mp (spine encounter crossing P blue ε hε)).exists
  obtain ⟨J, hJ⟩ := hk.exists
  refine ⟨l k, period, J, hl k, hper, ?_⟩
  intro t ht hp
  exact hJ t ⟨ht, hp⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Assembly
