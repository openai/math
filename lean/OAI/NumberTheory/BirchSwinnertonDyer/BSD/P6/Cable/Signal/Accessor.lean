module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Playback
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.PortStub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.PortStub

/-! Access to the internal box implementation. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal
open CategoryTheory Log P3.Vol

lemma box_eq {C : Type*} [Category* C] [Preadditive C]
    [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {V : Type} [Nontrivial V] {R : Type*} [Ring R]
    [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]
    {W : C} (s : Signal V R W) : s.box = s.studio := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal
