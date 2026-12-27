module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge

/-!
# Bridge labels for the Lie proof

Geometric input for the simultaneous path-column construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand

open BSD.P4.Hol

variable {V : Shape}

/-- Path bridge with long labels. In each patch they become short after
subtracting a patch-dependent term. -/
structure Voyage (V : Shape) (n : ℕ) where
  B : Bridge
  c (σ) : B.Cloud n σ
  lamA (σ) : B.E σ → V → ℤ
  lamB (σ : Bool) : B.J → V → ℤ
  longA (σ) : B.E σ → Sect (V → ℤ)
  longB (σ : Bool) : B.J → Sect (V → ℤ)
  offset (σ) : (c σ).tag → V → ℤ

/-- All quantitative conditions on long and short labels and bridges. -/
structure Voyage.Good {n : ℕ} (v : Voyage V n) (rules : LabelRules V)
    (p : Nat.Primes) (x : V → ℤ) (k : ℕ) (F : Finset (Place ℚ)) : Prop where
  fee : v.B.fee ≤ gate F
  sizeA (σ) : (Fintype.card (v.B.E σ) : ℝ) ≤ Real.exp ((n:ℝ)^3)
  sizeB : (Fintype.card v.B.J : ℝ) ≤ Real.exp ((n:ℝ)^3)
  left (σ i) : rules.left (v.lamA σ i)
  right (σ j) : rules.right x (v.lamB σ j)
  translateA (σ i γ) : rules.translate (mord p n) γ (v.lamA σ i) (v.longA σ i γ)
  translateB (σ j γ) : rules.translate (mord p n) γ (v.lamB σ j) (v.longB σ j γ)
  coarse (σ i j) : ∃ w : V → ℤ, v.lamB σ j - v.lamA σ i = x + (p.val ^ k) • w
  offset (σ t l) : 0 ≤ v.offset σ t l ∧ v.offset σ t l < (mord p n : ℤ)^2
  shortA (σ i γ l) :
    |(v.longA σ i γ l : ℝ) - v.offset σ ((v.c σ).tagA i.val γ) l| ≤ stencil n
  shortB (σ j γ l) :
    |(v.longB σ j γ l : ℝ) - v.offset σ ((v.c σ).tagB j γ) l| ≤ stencil n

/-- For the given motive, there are bridges with the indicated labels. -/
def Routes (rules : LabelRules V) : Prop :=
  ∀ (p : Nat.Primes) (x : V → ℤ), ∀ᶠ k in Filter.atTop,
    ∃ F, ∀ᶠ n in Filter.atTop, ∃ v : Voyage V n, v.Good rules p x k F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand
