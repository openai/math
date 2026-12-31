module
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Agency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Bearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Movie
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast

/-!
# The Gala kit for horizontal appointments

The kit is local to a palace under daylight. It packages:
* Agency: Day-level weather service and sticker buyers
* Shoulder: station qualification
* Movie: high settlement and transfer
* Tide: low solver (including year sampling)
* Scala: actual airing and low play across takes.

No era horizontal-calendar service in the assumptions: that is
the role of theorems on this kit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Cuisine Tide Stereo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Gala (W : Palace S) (D : Daylight S) : Prop where
  agency : Agency W.toAtrium D
  ready : W.foundry.Ready
  stage : StageKit
  rank : RankQuotients.{0}
  cable : CableKit
  movie : Movie W.shop
  solver : Tide.Solver
  coast : Tide.Coast
  pol {p} : S.Strong p → ∀ e, (W.act p e).Polished
  scala {p} (hp : S.Strong p) (e) (l : S.Scope p) :
    Scala D (hut W l (pol hp e))

theorem Gala.shoulder {W : Palace S} {D : Daylight S} (g : Gala W D) :
    Shoulder W :=
  letI := g.stage
  Gig.shoulder g.ready

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
