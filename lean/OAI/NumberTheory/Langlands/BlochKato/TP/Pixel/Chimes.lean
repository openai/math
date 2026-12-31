module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Pixel: aligned label condition

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- The cutoff values agree, and on positive value every pair has a wind-hit.
Only compares pairs whose centers differ by precisely the corresponding winding.
Used when *all* differences are integer multiples of the pitch. -/
structure Chimes (l : LieQuotient K) (q : Nat.Primes) {J : Type}
    (c : J → ℝ) (z : J → TimeGroup K) : Prop where
  level (i j) : cuff ((z i).1.toAdd - c i) = cuff ((z j).1.toAdd - c j)
  hit (i j) (w : ℕ) :
    0 < cuff ((z i).1.toAdd - c i) → c j = c i + w * logPrime q →
    Wind.Hit l q w (z j / z i) ∧ Wind.Hit l q w ((z i)⁻¹ * z j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

