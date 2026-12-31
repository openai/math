module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth periodization in time
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Real

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def clock (P : ℝ) (k : ℤ) (x : V 4) := x 0 / P - k

def weight (P : ℝ) (k : ℤ) (x : V 4) := smoothTransition (3 * clock P k x - 1)

def shift (P : ℝ) (k : ℤ) (x : V 4) := x - tx (k * P) 0

def pair (P : ℝ) (k : ℤ) (x : V 4) (g : V 4 → E) :=
  (1 - weight P k x) • g (shift P k x) + weight P k x • g (shift P (k+1) x)

/-- Smoothly average at most two time translates in `[-P,P]` (`P > 0`). -/
def foldTime (P : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun g x := pair P ⌊x 0 / P⌋ x g
  map_add' g h := by funext x; simp [pair]; rw [add_add_add_comm]
  map_smul' c g := by funext x; simp [pair, smul_comm _ c]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
