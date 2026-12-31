module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rankin L-factor roots on cuspidal pairs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Defining property of inverse roots (the factors are `1 - a q^(-s)`). -/
def IsUSCRoot (π τ : UPCusp K) (a : ℂ) : Prop :=
  ∃ s : ℂ, a = (resCard K : ℂ) ^ s ∧ π.toIrr.nu s = τ.toIrr.dual

open Classical in
/-- Inverse roots for unitary cuspidal pair, each occurring once. -/
def uscRoots (π τ : UPCusp K) : Finset ℂ :=
  if h : Set.Finite {a | IsUSCRoot π τ a} then h.toFinset else ∅

end OAI.NumberTheory.Langlands.FiniteRS
