module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Collision inputs for Arch-ID

Scalar blocks don't interact directly
with dial syntax; all the needed paired jet collisions and spanning
are expressed in this little language.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open _root_.NumberField Filter
open scoped Topology Finset

variable {F : GField}

/-- Test parameters; take `η n = a / n`. -/
structure Jets (v : InfinitePlace F) (H : ℝ) (η : ℕ → ℝ) (D : ℕ → F) : Prop where
  good : ∀ᶠ n in atTop, D n ≠ 0 ∧ IsIntegral ℤ (D n)
  centre : Tendsto (fun n => η n * Real.log (v (D n))) atTop (𝓝 H)
  sides (z : InfinitePlace F) (ne : z ≠ v) :
    Tendsto (fun n => η n * Real.log (z (D n))) atTop (𝓝 0)
  large : ∀ᶠ n in atTop, ∀ z : InfinitePlace F, 100 ≤ Real.log (z (D n))

def debt (η : ℝ) (D : F) (i j : ℕ) (z : FinPlace F) : ℝ :=
  η * - Real.log (z.toPlace.abv (1 + D * ((i : F) - j)))

def markHot (v : InfinitePlace F) (s δ : ℝ) : Pin :=
  s • Pin.stud F (.infinite v) + δ • Pin.H


variable {L : Type} [Lattice L] [OrderTop L] [Ranked L]

/-- Paired cuts for an N-row with centers `i+1`, displacements `1/D`. -/
def Burn (w : ℝ) (χ : Pin → L) (clear : L → Prop) (anchor : L → ℝ → Prop)
    (q N : ℕ) (d₀ p : Pin) (η : ℝ) (D : F) : Prop :=
  ∃ (W V : Fin N → L) (d : Pin),
    (∀ i, clear (W i)) ∧ (∀ i, clear (V i)) ∧ d₀ ≤ d ∧ Pin.width d < w ∧
    (∀ i, χ p ≤ W i ⊔ V i) ∧
    (∀ j S, j ∉ S → #S < q → χ d ≤ W j ⊔ S.inf W) ∧
    (∀ i j, i ≠ j → ∀ z, 0 < debt η D i.val j.val z →
      V i ≤ W j ⊔ χ (((1/2 - 2/q)*debt η D i.val j.val z) • Pin.stud F (.finite z))) ∧
    ∃ e > 0, ∀ k m, 0 < m → m < e → anchor k m →
      ∀ i, gap (W i) k ≤ (1 - (q : ℝ)⁻¹) * m


/-- Availability of hot pairs at some marker resolution `a` (an axis width). -/
def Hot (w : ℝ) (χ : Pin → L) (clear : L → Prop) (anchor : L → ℝ → Prop) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    ∀ (F : GField) (v : InfinitePlace F) (s δ : ℝ),
      0 < s → 0 < δ → Place.weight (.infinite v) * s + δ < w →
      ∀ᶠ q in (atTop : Filter ℕ), ∀ (N : ℕ) (d₀ : Pin),
        0 ≤ d₀ → d₀.Through F → Pin.width d₀ < w →
        ∀ D, Jets v (2*s+δ) (fun n => a/n) D →
          ∀ᶠ n in (atTop : Filter ℕ), Burn w χ clear anchor q N d₀ (markHot v s δ) (a/(n : ℕ)) (D n)

/-- Rank/anchor laws for scaled-to-unit pin structure. -/
structure Wick (w : ℝ) (χ : Pin → L) (clear : L → Prop) (anchor : L → ℝ → Prop) :
    Prop where
  clean (p : Pin) : 0 ≤ p → clear (χ p)
  sup (p e : Pin) : 0 ≤ p → 0 ≤ e → χ (p ⊔ e) = χ p ⊓ χ e
  rank (p : Pin) : 0 ≤ p → rk (χ p) = max (w - Pin.width p) 0
  gap (p : Pin) : 0 ≤ p → ∀ k m, 0 < m → m ≤ w - Pin.width p → anchor k m → gap (χ p) k = m
  hot : Hot w χ clear anchor

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
