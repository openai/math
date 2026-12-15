module

public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.Sensor.Curve
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.Cone.Price

/-! The baseline for sensor prices (). -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor MeasureTheory OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

def curve (h T : ℝ) (γ : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) : Curve N where
  H := height h T
  Q := P.floorScore h T i
  level j := P.level h T ⟨i,j,a⟩
  slope j := P.coeffScore h T i j + γ j

variable [Fintype J] [Fintype D] [Finite X]

/-- Stage baseline. Depends on seed parameter and radial measures. -/
def baseCost (h T b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s, A.drift (up (P.off s * (h*T)))) +
  (∑ u : P.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (P.level h T u))) +
  ∑ i, ∑ a, ∫ r, (P.curve h T 0 i a).resid r ∂(μ a.val)

variable [NumberField K] {v : FinPlace K} {κ : ℝ}

/-- Baseline, possibly unbounded through zoom. -/
def baseline (h T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => P.baseCost h T (b k) (fun I => (L.lab k).μ I (L.b k))

end OAI.NumberTheory.Beal.WindowPrice.Mux
