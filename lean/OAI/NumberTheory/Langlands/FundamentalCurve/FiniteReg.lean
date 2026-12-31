module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteMoment
public import OAI.NumberTheory.Langlands.AbsoluteIndices

/-!
# Regularized finite place term
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve

open Extensions

open _root_.MeasureTheory TimeGroup Set
open scoped ENNReal ComplexConjugate

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Outside term = different. -/
class FiniteOutside : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : FinPlace F} (P : Prolong K ι v) :
    (absDegree v.Comp : ℝ≥0∞) * P.pt.contact {z | z.1 = 1 ∧ z.2 ∉ KF K ι} =
      absDiffExp v.Comp * ENNReal.ofReal v.logNorm

variable [FullLocal K]

/-- Regularized contact character calculation (finite part of the character formula). -/
class FiniteReg : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : FinPlace F} (P : Prolong K ι v)
      (E : Param (ZF K ι)) (hu : ∀ z, E.char z⁻¹ = conj (E.char z)) (h : ℝ → ℂ) :
    let f : ZF K ι → ℂ := fun z => h z.1.toAdd * E.char z⁻¹
    CylTest f →
      (absDegree v.Comp : ℂ) * P.pt.reg (extend (KF K ι) f) =
        (∑' m : ℕ+, (primeWeightK (v,m) : ℂ) *
            (E.comp P.locFin).eulerRoots.powerSum (m : ℕ) * h (primeTimeK (v,m))) +
        conj (∑' m : ℕ+, (primeWeightK (v,m) : ℂ) *
            (E.comp P.locFin).eulerRoots.powerSum (m : ℕ) * conj (h (-primeTimeK (v,m)))) -
        ((E.comp P.locFin).artin + (absDiffExp v.Comp : ℂ) * E.dim) * v.logNorm * h 0
