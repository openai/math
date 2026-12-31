module

public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.LFuncBasic

/-!
# Finite contact moments
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve

open Extensions
open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [FullLocal K]

/-- Finite contact character calculations. The `m=0` moment uses a centered
character, the others don't. We take local parameters in the geometric
convention, so we use the inverse in the character. -/
class FiniteMoment : Prop where
  pos {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v)
    (E : Param (ZF K ι)) (m : ℕ+) :
    ∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, E.char z⁻¹ ∂P.fieldContact =
      v.logNorm * (E.comp P.locFin).eulerRoots.powerSum (m : ℕ)
  zero {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v)
    (E : Param (ZF K ι)) :
    ∫ z in {z | z.1 = 1}, E.char z⁻¹ - E.dim ∂P.fieldContact =
      -(v.logNorm : ℂ) * (E.comp P.locFin).artin

