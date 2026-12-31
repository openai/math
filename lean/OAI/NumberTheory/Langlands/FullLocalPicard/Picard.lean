module

public import OAI.NumberTheory.Langlands.LocalDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs

/-!
# Picard compatibility of full local parameters
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField GlobalLanglandsGroup LocalWeil

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [FullLocal K]

/-- Compatibility of presentations with the Picard map. -/
class FullLocalPicard : Prop where
  picard_fin {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : FinPlace F} (P : Prolong K ι v) (x) :
    picard K ι (P.locFin x) = IdeleClass.single v (classArith _ (P.proj x.1))
  picard_inf {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : InfinitePlace F} (P : Prolong K ι v) (x) :
    picard K ι (P.locInf x) = IdeleClass.single v (classArith _ x)

end OAI.NumberTheory.Langlands
