module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.ComparatorBridge

/-! # Bridge for the standalone Artin statement -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common BSDSpec.Artin

theorem artin_statement : Statement := by
  exact BSDSpec.Artin.headline

/-- The multiplicity in the standalone specification agrees with ours. -/
theorem artin_order_eq_mult
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(K/ℚ) V) (h : ρ.IsIrreducible) (s : ℂ) :
    order ρ s = if s.re = 1/2 then mult (Irr.of ρ h) s.im else 0 := by
  exact BSDSpec.Artin.order_mult ρ h s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
