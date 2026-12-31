module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility

/-! # Pricing a sensor after a positive block of walks -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

variable {C : TriCat.{0}}

/-- Visibility after N copies of a path; same timing degree `g`, margin `s`,
weight `w`, constant `K` conventions as input visibility (`Glow.Lit`).
The detecting image cost is still only that of **one** copy. -/
def Sun (P : ℝ → Price C) (g : ℕ) (a : Bow C) (w : ℝ) (f : C → ℂ) (s : ℝ)
    (N : ℕ) (K : ℝ) : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ u : ℝ, 1 ≤ u → K * j^g ≤ u → ∀ ⦃p X⦄,
    (P u).Icc (p+s) (p+1-s) X →
      w ^ (j*N) * ‖f ((a^(j*N)).T.obj X)‖ ≤ K * w ^ j * (P u).rk p ((a^j).β.app X)

/-- Visibility after some fixed positive number of copies. -/
def PosLit (P : ℝ → Price C) (g : ℕ) (a : Bow C) (w : ℝ) (f : C → ℂ) (s : ℝ) : Prop :=
  ∃ N K, 0 < N ∧ 0 < K ∧ Sun P g a w f s N K

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
