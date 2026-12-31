module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nonstationary phase

Positive phase convention, raw oscillatory integral; nonstationary
conditions in symbol calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP

set_option autoImplicit false

open MeasureTheory

variable {ι E F : Type}

/-- Positive sign phasor. -/
def cis (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

/-- Oscillatory integral (raw). -/
def osc [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : E → ℝ) (a : E → F) : F :=
  ∫ x, cis (φ x) • a x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

/-- Coordinate gradient. -/
def grd (φ : E → ℝ) (x : E) : ι → ℝ := fun i => pd i φ x

variable [Fintype ι]

/-- Nonstationary condition: gradient bounded below by `G`, and a
symbol at its own size with cost `B` per derivative. -/
structure Nonstationary (g : Gauge) (n : ℕ) (φ : ℋ (E → ℝ))
    (x : ℋ E) (B G : ℋ ℝ) : Prop where
  uc : UCAt (n+1) φ x
  sep : g.Dom G ‖grd φ x‖
  ctrl : g.Sym n (grd φ) x (fun _ => B) ‖grd φ x‖

/-- Regularized nonstationarity: choose global direction weights
`dᵢ` and floor `D`. Assume at the point that the weighted gradient
is a symbol with costs `cᵢ` and size `R ≍ |D| + ‖d * grd φ x‖`;
and `max(|D|, |cᵢ dᵢ|) ≲ |S R|`.
Then each integration by parts contributes a factor `S`. -/
structure Gain (g : Gauge) (n : ℕ) (φ : ℋ (E → ℝ)) (x : ℋ E) (D : ℋ ℝ)
    (d c : ℋ (ι → ℝ)) (S R : ℋ ℝ) : Prop where
  uc : UCAt (n+1) φ x
  pos : Ev (R ≠ 0)
  sep : g.Dom R (|D| + ‖d * grd φ x‖)
  floor : g.Dom D R
  ctrl (i : ι) : g.Sym n (fun y => d i * pd i φ y) x c R
  base : g.Dom D (S * R)
  cost (i : ι) : g.Dom (c i * d i) (S * R)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem cis_neg (t : ℝ) : cis (-t) = (starRingEnd ℂ) (cis t) := by
  simp [cis, ← Complex.exp_conj]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP
