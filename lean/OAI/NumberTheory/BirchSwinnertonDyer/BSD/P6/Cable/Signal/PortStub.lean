module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.TopCat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Playback

/-! Internal nonexposed definition of Laurent-coordinate data. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal
open CategoryTheory Log P3.Vol

/-- Internal port data. Topology parameters as for the Laurent models. -/
noncomputable def box {C : Type*} [Category* C] [Preadditive C]
    [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {V : Type} [Nontrivial V] {R : Type*} [Ring R]
    [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]
    {W : C} (s : Signal V R W) : Mechanism.Box s := by
  exact s.studio

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal
