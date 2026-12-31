module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.LevelHeight
import OAI.NumberTheory.Langlands.Base.Scalar

/-!
# Height scalars on a base
-/

public theorem OAI.NumberTheory.Langlands.Base.heightScalar_valid (B : Base) [B.Valid] :
    B.heightScalar.Valid :=
  ⟨B.scalar_add, B.scalar_mul, B.scalar_one⟩
