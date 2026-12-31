module

public import OAI.NumberTheory.Langlands.ArchGLBasic
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic

/-!
# Genericity of tempered representations: interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArchGL

/-- Existence of a nonzero Whittaker functional. -/
class Genericity : Prop where
  generic {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A} :
    Of π A → Arch.Generic π

namespace Of

export Genericity (generic)

end Of
end OAI.NumberTheory.Langlands.ArchGL
