module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tax
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush

/-!
# Pixel: wall brush packet existence

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] {I : ℕ → Type}

/-- Budget to read a wall. Length at most 2; payer's height bounded
by the fee divided by the square scale. -/
structure Budget (l : LieQuotient K) (E : HS I K) (side : Bool)
    (fee : HP I K) : Prop where
  nn : 0 ≤ E
  short : E.Short
  span : ∀ᶠ n in uf.f, ∀ i, ∃ t : ℝ, ∀ z,
    0 < (reps E n i : Seam K) z → |z.1.toAdd - t| ≤ 1
  pin : fee.IsPin
  pays : ∀ᶠ n in uf.f, ∀ i (x : PinPoint),
    (∃ v : FinPlace ℚ, x.rational = v.toPlace ∧ Good l v.p) ∨
    (∀ z, let p : Seam K := reps E n i
          (n : ℝ)^2 * (if side then p.flip z else p z) ≤ (reps fee n i).1 x)

structure SplashAPI (R : Rates K) : Prop where
  wall {l : LieQuotient K} {I : ℕ → Type} {E : HS I K} {side fee}
      {J : Type} [Finite J] {α : J → TimeGroup K → ℝ} :
    Budget l E side fee → (∀ j, Letter l (α j)) →
    ∃ b : Brush I K, b.Etches R E side fee ∧ ∀ j, b.Reads (fun _ _ => α j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

