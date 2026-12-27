module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.CycloImpl

/-!
Cyclotomic reciprocity formula by Brauer reciprocity on ℚ
and corestriction.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

public theorem inv_symbol_cycMod
    {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [LocalFld F]
    [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] {n : ℕ} (χ : Char F)
    (ψ : (ZMod (p^n))ˣ →* Multiplicative QModZ) (h : ∀ g, χ.hom g = ψ (cycMod F (p^n) g))
    (x : Fˣ) (u : ℤ_[p]ˣ) (hx : Algebra.norm ℚ_[p] (x:F) = (u : ℤ_[p])) :
    bhn.inv F (χ.symbol x) = -(ψ (Units.map (PadicInt.toZModPow n).toMonoidHom u)).toAdd := by
  exact cyc_formula χ ψ h x u hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
