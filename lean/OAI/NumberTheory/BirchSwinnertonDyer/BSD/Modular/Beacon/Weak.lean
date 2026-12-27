module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon.Light

/-!
# Modularity from a beacon
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon

open Common GF

/-- Modularity from a nonconstant modular map to E,
defined over a cyclotomic field (in q-expansion sense). -/
theorem weak (E : EC ℚ) (N : ℕ) [NeZero N] (P : E.pts F)
    (hnc : ∀ x : E.pts ℂ, E.map (algebraMap ℂ F) (Subsingleton.elim ..) x ≠ P)
    (hfix : ∀ σ, cyc N σ = 1 →
      E.map (F.gal σ).toRingHom (Subsingleton.elim ..) P = P) : Weak E := by
  exact from_beacon E N P hnc hfix

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon
