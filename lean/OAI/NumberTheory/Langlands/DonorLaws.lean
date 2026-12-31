module

public import OAI.NumberTheory.Langlands.MotionDensity
public import OAI.NumberTheory.Langlands.Subtotal
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Approximating by donors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

class DonorLaws : Prop where
  /-- Frobenii jointly dense at the horizon. -/
  horizon (S : Finset Nat.Primes) (t : ℝ) : TimeGroup.HorizonHits
    (Donor.F '' {d : Donor K | d.p ∉ S ∧ t < d.P})
  /-- Each Lie level is seen at some subtotal. -/
  cofinal (L : LieQuotient K) :
    ∃ S : Finset Nat.Primes, subtotal K S ≤ L.proj.toMonoidHom.ker

end OAI.NumberTheory.Langlands
