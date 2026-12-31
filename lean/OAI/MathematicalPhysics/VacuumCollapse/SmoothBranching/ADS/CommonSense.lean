module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase

/-!
# Two roots

Convention of signed frequencies, following ADS chapters X–Y.
Temporal character `exp(-i t τ)`. `Sense.pos` denotes τ positive.
Root magnitude in coframe components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
inductive Sense
| pos
| neg
deriving Fintype, DecidableEq

namespace Sense

instance : Neg Sense := ⟨fun
  | pos => neg
  | neg => pos⟩

@[simp] theorem neg_neg (s : Sense) : - -s = s := by cases s <;> rfl

def val : Sense → ℝ
  | pos => 1
  | neg => -1

@[simp] theorem val_neg (s : Sense) : (-s).val = -s.val := by
  cases s
  · rfl
  · exact (_root_.neg_neg (1 : ℝ)).symm

@[simp] theorem abs_val (s : Sense) : |s.val| = 1 := by
  cases s <;> simp [val]

end Sense

open Matrix

/--
Root magnitude at sign `s` and spatial covector `ξ`: pairs with time covector
`-s.val * hroot g s ξ`. Assumes time axis and time conormal both timelike.
Here `g` is the metric (not its inverse), in components.
-/
def hroot (g : Mat 4 4) (s : Sense) (ξ : V 3) : ℝ :=
  let x := vecT 0 ξ
  let r := g⁻¹ *ᵥ x
  let a := g⁻¹ 0 0
  let b := r 0
  (Real.sqrt (b ^ 2 - a * (x ⬝ᵥ r)) - s.val * b) / (-a)

def rootCov (g : Mat 4 4) (s : Sense) (ξ : V 3) : V 4 :=
  vecT (-(s.val * hroot g s ξ)) ξ

/-- Corresponding velocity in spacetime, time component normalized to 1. -/
def rootRay (g : Mat 4 4) (s : Sense) (ξ : V 3) : V 4 :=
  let y := g⁻¹ *ᵥ rootCov g s ξ
  (y 0)⁻¹ • y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
