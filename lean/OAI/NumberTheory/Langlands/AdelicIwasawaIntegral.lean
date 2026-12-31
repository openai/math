module

public import OAI.NumberTheory.Langlands.LocalIwasawaIntegral
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.MGL.Topology
public import OAI.NumberTheory.Langlands.MGL.HaarDefs

import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.AdelicScale
import OAI.NumberTheory.Langlands.MGL.Unimodular

/-!
# Iwasawa integration for adelic GL

Applies the abstract formula, just as for local GL. Here we leave the
(up to normalization) positive constant unspecified.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

namespace MGL

variable (du : Measure (unip n (Adele F))) (da : Measure (Fin n → (Adele F)ˣ))
  (dk : Measure (adelK n F)) (dg : Measure (MGL n (Adele F)))
  [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg]

theorem exists_borel_uak_adel :
    ∃ c, IsUAK (unip n (Adele F)).subtype diag Subtype.val borelDelta du da dk dg c :=
  exists_borel_uak_of_split iwasawa_borel_adel du da dk dg

end MGL

namespace Blocks

open MGL

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (du : Measure (s.unipotent (Adele F))) (da : Measure (∀ i, MGL (s.size i) (Adele F)))
  (dk : Measure (adelK n F)) (dg : Measure (MGL n (Adele F)))
  [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg]

theorem exists_uak_adel :
    ∃ c, IsUAK (s.unipotent (Adele F)).subtype s.block Subtype.val s.delta du da dk dg c :=
  s.exists_uak_of_split s.iwasawa_adel du da dk dg

end Blocks

end OAI.NumberTheory.Langlands
