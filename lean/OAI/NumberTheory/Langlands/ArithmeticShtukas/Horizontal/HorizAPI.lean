module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
Horizontal locus and a sector lag test for states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections TimeGroup Filter

variable (B : Base) {K : LabelKit} (N : Sky K B.R) (E : GField)

namespace Horizontal

variable {A : Lab K}

abbrev lag (z : TimeGroup Gal(E/ℚ)) {p : Nat.Primes} (v : AbovePrime E p) (t : ℝ) :
    TimeGroup Gal(E/ℚ) :=
  z * (Multiplicative.ofAdd (-t), (v.val.arFrob ℚ)⁻¹)

abbrev lagGap (x : TimeGroup Gal(E/ℚ) → State N.gen A) (c : ℝ)
    (z : TimeGroup Gal(E/ℚ)) (t : ℝ) {p : Nat.Primes} (v : AbovePrime E p) : ℝ :=
  let σ := N.sun (B.place E (.finite v.val))
  let T := c * scale z * deltaPrime p
  dist (σ (dilate T (x z))) (σ (dilate T (x (lag E z v t)))) / T

structure Wave (x : TimeGroup Gal(E/ℚ) → State N.gen A) : Prop where
  continuous : Continuous x
  steady : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, ∀ h : ℝ, |h| < δ →
    dist (x z) (x (z * tauBack h)) ≤ ε
  cheap (z) : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
    ∃ y, dist (x (z * tauBack t)) y ≤ ε ∧ N.height y ≤ ↑ε
  agreement : ∃ c > (0 : ℝ), ∀ z, ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ W : Finset Nat.Primes,
      (∀ p ∈ W, |logPrime p - t| < δ ∧
        ∃ v : AbovePrime E p, η < lagGap B N E x c z t v) →
      ∑ p ∈ W, deltaPrime p ≤ ε

end Horizontal

structure Horizontal (hor : ∀ (A : Lab K), State N.gen A → Prop) : Prop where
  closed (A) : IsClosed {x | hor A x}
  clear {A x} : N.height x = 0 → hor A x
  dilate {A x} : hor A x → ∀ t : ℝ, 0 ≤ t → hor A (dilate t x)
  tens {A A' x y} : hor A x → hor A' y → hor _ (x ⊗ₑ y)
  push {A A' x} (e : Lab.Gate A A') : hor A x → hor _ (push e x)
  interp {A x y} : hor A x → hor A y → ∀ t ∈ Set.Icc (0 : ℝ) 1, hor _ (interp x y t)
  erase {A} {x : State N.gen A} :
    (∀ ε > (0 : ℝ), ∃ C, ∃ y, hor (A.prod C) y ∧ dist y (x ⊗ₑ 0) ≤ ε) → hor A x
  wave {A} {x : TimeGroup Gal(E/ℚ) → State N.gen A} :
    Horizontal.Wave B N E x → ∀ z, hor A (x z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
