module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignAPI

/-!
# Frequency support on scalar and cubic-root colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


open FundamentalCurve Complex

class TowerZeros : Prop where
  zeros {B : Base} [B.Valid] (T : Tower B) [T.Valid] (ρ : UDual T.K)
      (hρ : ∀ g, (∀ z : AlgClosure ℚ, z^3 = 1 → GalCompact.gal _ g z = z) → ρ.ρ g = 1)
      {t} (ht : t ∈ (Wave.freq ρ).support) :
    completedRiemannZeta (1/2 + I*t) = 0 ∨ _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.chi3.completedLFunction (1/2 + I*t) = 0
  gap {B : Base} [B.Valid] (T : Tower B) [T.Valid] (ρ : UDual T.K)
      (hρ : ∀ g, ρ.ρ g = 1) :
    0 ∉ (Wave.freq ρ).support

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
