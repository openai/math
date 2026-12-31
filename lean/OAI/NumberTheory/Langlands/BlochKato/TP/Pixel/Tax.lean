module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.NumberTheory.Langlands.PinPoint

/-!
# Pixel: good primes for reading on a Lie quotient

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

structure Good (l : LieQuotient K) (q : Nat.Primes) : Prop where
  tall : 4 < logPrime q
  unram (x : PlacePt K) : x.rational = (FinPlace.ratEquiv.symm q).toPlace →
    ∀ k : K, (1, k) ∈ x.D → l.proj k = 1

structure Tax (l : LieQuotient K) (t : Pin) : Prop where
  nonneg : 0 ≤ t
  pays (x : PinPoint) : 1 ≤ t x ∨
    ∃ v : FinPlace ℚ, x.rational = v.toPlace ∧ Good l v.p

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
