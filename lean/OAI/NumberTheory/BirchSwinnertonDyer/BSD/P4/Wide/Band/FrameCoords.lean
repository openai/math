module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsConstruction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]




theorem exists_coords_builder : Nonempty (Coords.Builder C) := by
  exact make_coords_builder

def Frame.coords {X : Band C} (F : X.Frame) : X.Coords :=
  (Classical.choice exists_coords_builder).build F

lemma Frame.Tame.coords {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
    {X : I → Band C} {F : ∀ i, (X i).Frame} (h : Frame.Tame T u F) :
    Coords.Tame T u (fun i => (F i).coords) :=
  (Classical.choice exists_coords_builder).tame h

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
