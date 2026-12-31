module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Movie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Grammy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Projection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sheen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Training
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.String
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Runway
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Training.WindowG
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Training.WindowR
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spinner

/-!
# Arranging the amber law from stage services
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

section

open ArithmeticIntersections Arith LatticeModifications Supply Couture Rush Gig
open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}]

lemma project (W : Palace S) : Projection W := by
  intros I J U V I' J' U' V' X p e d b c f g w r _ bridge hb done
  refine ⟨bridge, ?_⟩
  filter_upwards [hb, done] with i baked landed
  exact baked.feeds landed (bridge.traces i) (Eventually.of_forall fun _ => rfl)

end

open LatticeModifications

lemma sheen {F : Type} [Field F] [NumberField F] (g : Config F) :
    Sheen g :=
  g.slotNest_shines

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)
variable (L : Daylight g.setup)

variable [Vacuum.VacuumKit] [g.ValidBig] [W.T.SecantLaws] [RankQuotients.{0}]
variable [Cuisine.Tide.Coast] [Cuisine.Tide.Solver]

theorem arrange
    [W.Equipped] [W.T.ProductLaws]
    (exec : W.Executed) (ready : W.YearReady)
    (gov : Cabaret.Government L W.toPallas)
    (agency : Agency W.toAtrium L) (shoulder : Shoulder W.toPalace)
    (sell : Bazaar W.toAgora L)
    (gram : Grammy W.toPalace L)
    (movie : Stereo.Movie W.shop) :
    AmberLaw W L :=
  have T : Training W L :=
    { exec, ready, gov, agency, shoulder, sell
      sheen := sheen g
      rkey := W.rsilk.keyed _
      gkey := fun S r => (W.gsilk S r).keyed _ }
  { rvenue := T.rvenue
    gvenue := T.gvenue
    rtransfer := T.rtransfer
    gtransfer := T.gtransfer
    rrise := rrise L movie.elevator
    grise := grise L movie.elevator
    fly := flight W movie.beacon
    sample := T.repeatR gram
    rseated R := T.rseated R
    gseated R := T.gseated R }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
