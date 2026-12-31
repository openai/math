module

public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Transfer
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Coarse jets

Working in an ultrapower (`Ul`) and with a coarsening of the natural valuation
(given by `g : Gauge (Ul ℝ)`), say a function is `Good g k f x w` if it is internal and
on the monad of x it has derivatives through order k bounded, in valuation, by w.

This is a convenient language for estimates "up to subexponential error" (for appropriate
coarsening); also for ordinary big-O (take the bottom gauge).
-/

@[expose] public section

open OAI.MathematicalPhysics.NewtonianGravity.Ul
open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable [World] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hyper evaluation of a continuous linear map. -/
@[ultra] def uclm (L : Ul (E →L[ℝ] F)) (x : Ul E) : Ul F :=
  std (fun L : E →L[ℝ] F => fun x => L x) L x

/-- Hyper Fréchet derivative. Only meaningful for internal functions. -/
@[ultra] def ufderiv (f : Ul E → Ul F) (x : Ul E) : Ul (E →L[ℝ] F) :=
  std (fderiv ℝ : (E → F) → E → (E →L[ℝ] F)) (pack f) x

/-- Hyper Fréchet derivative applied to a vector. -/
@[ultra] def ud (f : Ul E → Ul F) (x v : Ul E) : Ul F :=
  uclm (ufderiv f x) v

/-- Order-j iterated Fréchet derivative. -/
@[ultra] def uiterated (j : ℕ) (f : Ul E → Ul F) (x : Ul E) : Ul (E [×j]→L[ℝ] F) :=
  std (fun f : E → F => iteratedFDeriv ℝ j f) (pack f) x

/-- Nontrivial coarsening. -/
def SmallGauge (g : Gauge (Ul ℝ)) : Prop := ∃ ε ≠ 0, ε ≺⟦g⟧ 1

/-- Hyper Cʲ at x (for internal functions). -/
@[ultra] def ucont (j : ℕ) (f : Ul E → Ul F) (x : Ul E) : Prop :=
  std (fun f : E → F => fun x => ContDiffAt ℝ j f x) (pack f) x

/-- Internal and Cʲ at x through all (finite) j ≤ k. -/
structure UCont (k : ℕ∞) (f : Ul E → Ul F) (x : Ul E) : Prop where
  internal : Internal f
  cont : ∀ j : ℕ, j ≤ k → ucont j f x

/-- Jets at x bounded in valuation. -/
structure Jets (g : Gauge (Ul ℝ)) (k : ℕ∞) (f : Ul E → Ul F) (x : Ul E) (w : Ul ℝ) :
    Prop extends UCont k f x where
  bound : ∀ j : ℕ, j ≤ k → un (uiterated j f x) ≼⟦g⟧ w

/-- Jets bounded on a monad. -/
def Good (g : Gauge (Ul ℝ)) (k : ℕ∞) (f : Ul E → Ul F) (x : Ul E) (w : Ul ℝ) : Prop :=
  ∀ ⦃y : Ul E⦄, un (y - x) ≺⟦g⟧ 1 → Jets g k f y w

theorem internal_ufderiv (f : Ul E → Ul F) : Internal (ufderiv f) :=
  internal_app _

theorem internal_uiterated (j : ℕ) (f : Ul E → Ul F) : Internal (uiterated j f) :=
  internal_app _

theorem internal_ud (f : Ul E → Ul F) :
    Internal (fun p : Ul (E × E) => ud f p.fst p.snd) := by
  unfold ud ufderiv
  generalize pack f = F
  transfer
  trivial

end OAI.MathematicalPhysics.NewtonianGravity
