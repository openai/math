module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down

/-!
# Limits and colimits of downshift
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C J : Type*} [Category* C] [Abelian C] [Category* J]

instance [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (down (C := C)) where
  preservesLimit := ⟨fun h => ⟨HomologicalComplex.isLimitOfEval _ _ fun i =>
    isLimitOfPreserves (eval C (.up ℤ) (i+1)) h⟩⟩

instance : PreservesFiniteLimits (down (C := C)) :=
  ⟨by intros; infer_instance⟩

instance [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (down (C := C)) where
  preservesColimit := ⟨fun h => ⟨HomologicalComplex.isColimitOfEval _ _ fun i =>
    isColimitOfPreserves (eval C (.up ℤ) (i+1)) h⟩⟩

instance : PreservesFiniteColimits (down (C := C)) :=
  ⟨by intros; infer_instance⟩

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
