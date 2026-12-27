module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawTheorem

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PacketElliptic

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Abelian _root_.CategoryTheory CategoryTheory Filter

public theorem conclusions_ec (E : Points ℚ) (g : E.dim = 1)
    (ℓ : Nat.Primes) (P : BiLine E E)
    (h : Hypotheses E ℓ P) : Conclusions E ℓ P := by
  let A := h.av.av
  have ha : A.dim = 1 := A.spec_dim.symm.trans g
  exact BSD.P8.Law.conclusions A (A.prices_ec ha) ℓ P h

public theorem hypotheses_ec (E : Points ℚ) :
    E.IsAV → E.dim = 1 →
    (∃ P, AutoDual E P ∧ P.IsPolarization (-𝟙 E)) ∧
    (NonCM E → ∀ᶠ ℓ in cofinite, ∀ P, AutoDual E P → Hypotheses E ℓ P) := by
  intro h
  exact BSD.P8.Law.elliptic_hypotheses h.av

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
