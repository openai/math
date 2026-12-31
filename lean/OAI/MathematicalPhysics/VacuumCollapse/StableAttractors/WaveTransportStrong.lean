module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbols with additional strong derivatives

Stable through symbolic calculus, since phase differentiation is compatible
with composition and change of quantization. Composition expansion
estimates exploit strong derivatives on both factors.
See `StrongAPI`.

Also sets the `Wave.HF` qualitative propagation regime: `plan` with
(ρ=.9, δ=.8) symbol rates; `bridge` for regularization of rough symbols
at sharp rates (1,0). This matches the strong derivative condition for D=1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace PDO

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Number of vertical derivatives. -/
def vcount (w : List (Letter d)) : ℕ := w.countP Sum.isRight

/-- Symbol of order m, amplitude s, with `r` strong phase derivatives.
A horizontal derivative costs D, vertical costs D/L. -/
def Plan.Strong (P : Plan d) (D : ℋ ℝ) (r : ℕ∞) (m : ℝ) (s : ℋ ℝ) (a : ℋ (Symb d E)) : Prop :=
  ∀ w : List (Letter d), w.length ≤ r →
    P.S (m - vcount w) (s * D ^ w.length) (pds w a)

/-- Time-dependent analogue with `n` time derivatives as for `TS`. -/
structure Plan.TStrong (P : Plan d) (T : Clock) (D : ℋ ℝ) (n r : ℕ∞) (m : ℝ) (s : ℋ ℝ)
    (a : ℋ (ℝ → Symb d E)) : Prop where
  ts : P.TS T n m s a
  strong (j : ℕ) (hj : j ≤ n) (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    P.Strong D r (m + j * T.cost) (s * T.scale ^ j) (dts j a t)

end PDO
end

section
namespace Wave

namespace HF

open PDO

variable {d : ℕ}

/-- Common symbol calculus. Weak derivative rates: x costs .8; ξ gains .9. -/
def rates : Rates d := .iso 0.9 0.8 (by norm_num) (by norm_num) (by norm_num)

/-- Sharp derivative rates. -/
def sharp : Rates d := .iso 1 0 le_rfl zero_lt_one le_rfl

/-- Plan for qualitative propagation. -/
def plan : Plan d := rates.ord

/-- Bridge for rough symbols at the sharp rates. -/
def bridge : Bridge d :=
  { toPlan := plan, sharp := sharp, gap := 0.1
    gap_pos := by norm_num
    gap_le := by
      rintro (_ | _) <;> norm_num [plan, rates, sharp, Rates.ord, Rates.iso, Rates.cost] }

/-- Clock with unit derivative scale. -/
def clock (I : ℋ (Set ℝ)) (h : Ev (IsOpen I)) : Clock :=
  { dom := I, isOpen := h }

/-- Constant clock, whole line. -/
abbrev fullClock : Clock := clock Set.univ (Ev.all isOpen_univ)

end HF
end Wave
end

section
namespace Wave.FastMat
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive

/-- Optional typeclass shortcut (elementwise norm only).
Like `Accelerate.piSpace`: pre-resolve an instance diamond. -/
abbrev space {ι κ : Type} [Fintype ι] [Fintype κ] :
    NormedSpace ℝ (Matrix ι κ ℂ) := inferInstance

attribute [scoped instance 2000] space
end Wave.FastMat
end

namespace Wave.WeylNotation

/-- Weyl composition of matrix symbols. -/
scoped infixl:70 " ⋆ₛ " => PDO.compM (1/2)

/-- Weyl operation on a vector. -/
scoped infixr:70 " ⋆ₒ " => PDO.opM (1/2)

end Wave.WeylNotation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
