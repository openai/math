module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Section
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.ReflectionImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open P4
open scoped ComplexConjugate

public lemma reflection (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
    (Y : Primary) (hy : Entry S Y) (z : ℂ) :
    sectionPotential B S hs Y hy (conj z) = sectionPotential B S hs Y hy z := by
  exact reflection_aux B S hs Y hy z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
