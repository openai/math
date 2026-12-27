module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Cyclotomic facts in modular notation
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common

variable {p q : Nat.Primes}

lemma norm_prime_one (h : q ≠ p) : ‖(p.1 : ℚ_[q])‖ = 1 := by
  exact BSD.Common.norm_prime_one (ratPlace q) h

lemma cyc_Iq (h : q ≠ p) {σ : Gq q} (hσ : σ ∈ Iq q) :
    cyc ℚ_[q] p σ = 1 := by
  exact cyc_localInertia (norm_prime_one h) hσ

lemma cyc_Fq (h : q ≠ p) : (cyc ℚ_[q] p (Fq q)).val = q.1 := by
  simpa only [card_localRes_padic] using cyc_local_power (norm_prime_one h) _ (localFrob_spec _)

lemma cyc_loc (p : Nat.Primes) (σ : Gq q) :
    cyc ℚ p (loc q σ) = cyc ℚ_[q] p σ := by
  exact BSD.Common.cyc_loc (ratPlace q) p σ

lemma cyc_Frob (h : q ≠ p) : (cyc ℚ p (Frob q)).val = q.1 := by
  rw [Frob, cyc_loc, cyc_Fq h]

lemma cyc_Iq_surjective (p : Nat.Primes) (u : ℤ_[p]ˣ) :
    ∃ g ∈ Iq p, cyc ℚ_[p] p g = u := by
  exact cyc_surjective_localInertia p u

lemma cyc_surjective (p : Nat.Primes) : Function.Surjective (cyc ℚ p) := by
  intro u
  obtain ⟨g,-,hg⟩ := cyc_Iq_surjective p u
  exact ⟨_, (cyc_loc p g).trans hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
