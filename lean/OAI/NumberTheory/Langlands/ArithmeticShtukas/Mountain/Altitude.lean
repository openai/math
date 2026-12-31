module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import Mathlib.Tactic.Positivity

/-!
# Prices along the central vertical ray for visibility

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Detect.Signal LatticeModifications.Sweep UpperHalfPlane

/-- Parameterize prices along the positive imaginary axis. -/
def imag (u : ℝ) : ℍ :=
  if h : 0 < u then ⟨⟨0, u⟩, h⟩ else I

@[simp] lemma imag_one : imag 1 = I :=
  dite_eq_left one_pos

lemma imag_im {u : ℝ} (h : 0 < u) : (imag u).im = u := by
  rw [imag, dite_eq_left h]; rfl

lemma imag_re (u : ℝ) : (imag u).re = 0 := by
  unfold imag; split <;> rfl

@[instance_reducible]
def heights (X : Dial) (u : ℝ) : Price X.C.triCat := X.price (imag u)

@[simp] lemma heights_one (X : Dial) : heights X 1 = X.price I :=
  congrArg _ imag_one

/-- Grid for any slot spinning to degree `d`, visibility budget exponent
`g` (raised to 1 if necessary). -/
def standardGrid (d g : ℕ) : Detect.Signal.Grid :=
  let g' := max 1 g
  let b := 1 + (1/128) / (|Price.brody d| + 1)
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  have hs := pow_unbounded_of_one_lt (2 ^ (g'+1)) hb
  { g := g', b := b, s := hs.choose
    base := hb, degree := le_max_left 1 g, growth := hs.choose_spec.le }

@[simp] lemma standardGrid_g (d g : ℕ) : (standardGrid d g).g = max 1 g := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
