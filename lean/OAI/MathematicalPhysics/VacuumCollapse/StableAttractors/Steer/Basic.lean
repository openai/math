module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Complex.Basic

/-!
# Spatial jets and twists at the ray

Basic definitions for V H4. Aligned coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

/-- Spatial multi-index. -/
@[ext] structure Key where
  v : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Key.deg (k : Key) : ℕ := k.v + k.a + k.b

def Key.word (k : Key) : List (Fin 4) :=
  List.replicate k.v 1 ++ List.replicate k.a 2 ++ List.replicate k.b 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normal Taylor coefficients at the ray; derivatives (no factorial). -/
def jet (o : X 3) (k : Key) (f : X 4 → E) (t : ℝ) : E :=
  pds k.word f (X.cons t o)

/-- Smooth along the ray. -/
def Along (o : X 3) (f : X 4 → E) : Prop := ∀ t, CAt ⊤ f (X.cons t o)

/-- Smooth functions of time (or spacetime) with twist `z`. -/
structure SmoothTw {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [SMul ℂ E] (L : T) (z : ℂ) (f : T → E) : Prop where
  cd : ContDiff ℝ ∞ f
  shift : ∀ t, f (t+L) = z • f t

/-- Twisted at the level of jets. -/
structure JetTw [SMul ℂ E] (o : X 3) (L : ℝ) (z : ℂ) (f : X 4 → E) : Prop where
  along : Along o f
  shift : ∀ k t, jet o k f (t+L) = z • jet o k f t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
