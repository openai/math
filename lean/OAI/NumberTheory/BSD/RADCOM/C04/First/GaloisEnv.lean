module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import Mathlib.FieldTheory.Galois.Basic

/-! Galois envelope in `OAI.NumberTheory.BSD.RADCOM.NF`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.NF

open IntermediateField

def galoisEnv (K : NF) : NF :=
  ⟨normalClosure ℚ K KB, inferInstance⟩

instance (K : NF) : IsGalois ℚ K.galoisEnv :=
  IsGalois.normalClosure ℚ K KB

theorem le_galoisEnv (K : NF) : K ≤ K.galoisEnv :=
  le_normalClosure K.field

theorem galoisEnv_eq (K : NF) [hK : Normal ℚ K] : K.galoisEnv = K :=
  field_injective (@normalClosure_of_normal _ _ _ _ _ K.field hK)

theorem galoisEnv_mono : Monotone galoisEnv :=
  fun K L h => normalClosure_mono K.field L.field h

end OAI.NumberTheory.BSD.RADCOM.NF
