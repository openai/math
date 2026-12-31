module

public import OAI.NumberTheory.Langlands.Digit.Physical
public import OAI.NumberTheory.Langlands.Digit.Scale
public import OAI.NumberTheory.Langlands.Digit.Round

/-!
# Ordinary digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Filter

variable (p : ℕ) [Fact p.Prime]
variable (D : ℕ → Type) [∀ i, AddCommGroup (D i)]

/-- Raw representatives over an ordinary label. -/
abbrev OShell := (i : ℕ) → DShell p (D i)

variable {p D}

namespace Scale

variable (s : Scale)

/-- Ordinary temperature shift. -/
def delta (h : ℝ) (U : OShell p D) : OShell p D :=
  fun i => Digit.delta (s.n i * h) (U i)

/-- Rounded temperature shift. -/
def rounded (h : ℝ) (U : OShell p D) : OShell p D :=
  fun i u => qshift (roundDepth p (s.n i) h u) (U i u)

/-- Validity and literal temperature bounds, eventually. -/
def Between (h k : ℝ) (U : OShell p D) : Prop :=
  ∀ᶠ i in s.l, IsShell (U i) ∧
    BetweenOn (s.n i * h) (s.n i * k) (U i) (-logP p) 0

variable (p D)

/-- Ordinary geometry. Use `[∀ i, Finite (D i)] [∀ i, PPower p (D i)]` and
`s.FiniteRate D`. -/
@[instance_reducible]
def geom : Geometry (OShell p D) where
  valid U := ∃ h k, s.Between h k U
  std i := (physical p (D i)).std
  delta := s.delta
  gap U V := limUnder s.l fun i =>
    (physical p (D i)).gap (U i) (V i) / ((s.n i : ℝ)^2 * s.M i)
  mass := s.rate D

end Scale

end OAI.NumberTheory.Langlands.Digit
