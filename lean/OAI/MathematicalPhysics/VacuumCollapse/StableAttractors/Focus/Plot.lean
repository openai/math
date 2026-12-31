module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tick
public import Mathlib.Analysis.Complex.Exponential

/-!
# Taylor-plot evaluation for focused-wave series
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

/-! ### Taylor plots in two variables -/

def Tick.word (t : Tick) : List (Unit ⊕ Unit) :=
  List.replicate t.n (.inl ()) ++ List.replicate t.δ.toNat (.inr ())

/-- Taylor coefficient of bidegree `t` at origin. -/
def plotCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Tick) (f : ℝ × ℝ → E) : E :=
  (t.n.factorial : ℝ)⁻¹ • pds t.word f 0

def Tick.mono (t : Tick) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ t.n * z.2 ^ t.δ.toNat

/-! ### Evaluation on the circle -/

/-- Phase of the harmonic. -/
def Tone.cis (i : Tone) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * i.k * θ)

namespace Rows

variable {R : Type*}

/-- Row evaluated on the circle, at a single bidegree. -/
def harmonic [AddCommMonoid R] [SMul ℂ R] (t : Tick) (θ : ℝ) (f : Rows R) : R :=
  ∑ i ∈ t.tones, i.cis θ • coef i f

/-- Finite support. -/
def Finite [Zero R] (f : Rows R) : Prop :=
  (Function.support f.data).Finite

/-- Finite series evaluated at a parameter pair and angle. -/
def evalC [AddCommMonoid R] [SMul ℂ R] (z : ℝ × ℝ) (θ : ℝ) (f : Rows R) : R :=
  ∑ᶠ i : Tone, (i.tick.mono z * i.cis θ) • coef i f

def Reality [Star R] (f : Rows R) : Prop :=
  ∀ i : Tone, coef i.opp f = star (coef i f)

/-- Truncation through a tick. -/
def trunc [Zero R] (t : Tick) (f : Rows R) : Rows R :=
  ⟨fun i => if i.tick ≤ t then coef i f else 0⟩

def EqThrough (t : Tick) (f g : Rows R) : Prop :=
  ∀ i : Tone, i.tick ≤ t → coef i f = coef i g

def EqBefore (t : Tick) (f g : Rows R) : Prop :=
  ∀ i : Tone, i.tick < t → coef i f = coef i g

/-- Row evaluated at a spatial point (or index). -/
def atPt {X : Type*} (x : X) (f : Rows (X → R)) : Rows R :=
  Rows.map (· x) f

end Rows
open Rows

/-- The row records the Taylor expansion of the real plot, through the
given bidegree. -/
structure Through (z : Tick) (f : Rows ℂ) (g : ℝ → ℝ × ℝ → ℝ) : Prop where
  reg : ∀ θ, CAt ⊤ (g θ) 0
  eq : ∀ t ≤ z, ∀ θ, Complex.ofReal (plotCoeff t (g θ)) = harmonic t θ f

/-- Real evaluation of a finite sheet. -/
def Sheet.eval (z : ℝ × ℝ) (θ : ℝ) (f : Sheet) (y : X 4) : ℝ :=
  (evalC z θ f y).re

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
