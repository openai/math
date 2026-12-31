module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MaskCost

/-!
# Tariff for a finite-coefficient move
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- Adequacy of a pin fee. The infinite-place payment can be omitted in one
imaginary color. At the coefficient prime (assumed in S), the tariff grows
linearly with precision. -/
structure Fee (p m : ℕ) (S : Finset (Place ℚ)) (C : ℝ) (e : Seam K) (b : ℝ) (g : Pin) :
    Prop where
  nn : 0 ≤ g
  fin {x : PinPoint} {v : FinPlace ℚ} : x.rational = .finite v → x.rational ∈ S → C*b ≤ g x
  prime {x : PinPoint} {v : FinPlace ℚ} : x.rational = .finite v → v.p.val = p →
    C*b*(m+1) ≤ g x
  arch {x : PinPoint} {v} : x.rational = .infinite v → ¬e.QiColor → C*b ≤ g x
