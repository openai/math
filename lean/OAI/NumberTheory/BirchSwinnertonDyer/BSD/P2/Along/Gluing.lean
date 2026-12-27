module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Impl.Impl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

namespace BSD.P2.Along

theorem exists_tubeSeq : ∃ T : TubeSeq, T.Samples ∧
    ∀ {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
      [MonoidalCategory C] [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
      (W : Wire C) {f : ℝ}, 0 < f → W.HasLengths f → W.square.IsSharp (f^2) →
      T.Glued W.square (f^2) := by
  exact Impl.exists_tubeSeq

end BSD.P2.Along

end OAI.NumberTheory.BirchSwinnertonDyer
