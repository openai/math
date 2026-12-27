module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Notation for the absolute Galois group of the rationals and its localizations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

abbrev Gℚ := GalAbs ℚ

variable (q : Nat.Primes)

abbrev Gq := GalAbs ℚ_[q]
abbrev Iq : Subgroup (Gq q) := localInertia ℚ_[q]
abbrev Fq : Gq q := localFrob ℚ_[q]
abbrev loc : Gq q →ₜ* Gℚ := (ratPlace q).loc
abbrev Frob : Gℚ := loc q (Fq q)

lemma Frob_eq : Frob q = (ratPlace q).arithFrob := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
