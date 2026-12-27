module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Trained
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector.SectorPlace

/-!
# Local comparison contract

The local comparison for a place of a given level; only the data in
the joint program/level are matched. The sector uses this place itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Program
variable (A : Program ι) (u : Factorial) (F : Level) (z : Place F)

abbrev run := (A.coords u F).run F z

abbrev localJet (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) :
    (A.run u F z).Jet :=
  (A.canvas u F).localJet A.P A.a z i b A.pos hb

theorem run_weight : (A.run u F z).weight = F.mass z := by
  rw [run, Count.Coords.run_weight, volume_coords, Level.mass]
  ring

end Program

namespace Theatre

universe v w
variable {C : Type w} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {K : ProCompletion C} (T : Theatre K)
structure LocalComparison (u : Factorial) (A : Program ι) (F : Level) (z : Place F) (v : Place ℚ)
    extends Comparison (A.run u F z) (T.run (Sector.ofPlace F z v)) where
  scale_eq : scale = T.factor
  jet (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F)
      (r : T.Regular (A.index i b)) :
    toComparison.MatchJet (A.localJet u F z i b hb) (r.jet _)

end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
