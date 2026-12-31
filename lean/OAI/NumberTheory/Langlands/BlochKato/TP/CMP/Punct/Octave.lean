module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray

/-!
# Arithmetic input for sectorization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

variable (K) in
/-- One finite color group, varying by Frobenius power under returns. -/
structure Octave (v : Place ℚ) where
  G : Type
  [group : CommGroup G]
  [finite : Fintype G]
  color : AbsGal ℚ →* G
  lc : IsLocallyConstant ⇑color
  onto : Surjective color
  φ : G
  beat (x : PlacePt K) (h : x.rational = v)
      (a b : TimeGroup K) (e : a • x = b • x) :
    ∃ n : ℤ, b.1.toAdd = a.1.toAdd + n * v.period ∧
      color (GalCompact.gal K b.2) = color (GalCompact.gal K a.2) * φ ^ n
  pos : 0 < v.period
  p : ℕ
  freq : Real.exp v.period = p
  odd : Odd p

namespace Octave

attribute [instance] Octave.group Octave.finite

variable {v : Place ℚ} (O : Octave K v) {ℓ : ℕ}

theorem higher : 1 < O.p := by
  have h : (1:ℝ) < O.p := O.freq ▸ Real.one_lt_exp_iff.mpr O.pos
  exact_mod_cast h

/-- Factorization for a cyclotomic character. -/
def Sings (χ : AbsGal ℚ → (ZMod ℓ)ˣ) : Prop :=
  O.p.Coprime ℓ ∧ ∃ f : O.G →* (ZMod ℓ)ˣ, ∀ g, χ g = f (O.color g)

/-- Factorization for an additive pulse, sending positive return to one. -/
def Tick (pulse : AbsGal ℚ → ZMod ℓ) : Prop :=
  ∃ f : O.G → ZMod ℓ, (∀ a b, f (a*b) = f a + f b) ∧

f O.φ = 1 ∧ ∀ g, pulse g = f (O.color g)

/-- Equally abundant single-color lane labels, with sharpened shard cost. -/
structure Trill (κ : AbsGal ℚ → ZMod ℓ) : Prop where
  lc : IsLocallyConstant κ
  adds (a b) : O.color a = 1 → O.color b = 1 → κ (a*b) = κ a + κ b
  full (c) : ∃ a, O.color a = 1 ∧ κ a = c
  sharpen : ∃ E : GField,
    (∀ a b : K, O.color (GalCompact.gal K a) = 1 → O.color (GalCompact.gal K b) = 1 →
      κ (GalCompact.gal K a) = κ (GalCompact.gal K b) →
      GalCompact.artin K E a = GalCompact.artin K E b) ∧
    ∀ x : PlacePt K, x.rational = v → shard x E ≤ v.period / ℓ

end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
