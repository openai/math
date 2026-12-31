module

public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Evaluated entropy geometries

Our arithmetic entropy geometries over places are equipped with
regular states, on which evaluation commutes with the operations
in the geometry. Compare `realization:physical-anchors`. This
specifies just the interactions among states (not yet their
relationship to arithmetic lattices).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab MeasureTheory

structure EvalGood {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (G : Geo K) (μ : Measure Ω) (fiber : Ω → Geo K)
    (reg : ∀ {A}, State G A → Prop)
    (eval : ∀ ω {A}, State G A → State (fiber ω) A) : Prop where
  split_base : Split G
  split_fiber (ω) : Split (fiber ω)
  control_base : Control G
  control_fiber (ω) : Control (fiber ω)
  reg_zero (A) : reg (0 : State G A)
  reg_push {A B} (e : Gate A B) {x} : reg x → reg (push e x)
  reg_tens {A B} {x : State G A} {y : State G B} : reg x → reg y → reg (x ⊗ₑ y)
  reg_interp {A} {x : State G A} {y} (t) : reg x → reg y → reg (interp x y t)
  reg_warm {A} {x : State G A} (t) : reg x → reg (warm x t)
  reg_split {A B : Lab K} {x : State G (A.prod B)} :
    reg x → reg (split x).1 ∧ reg (split x).2
  eval_zero (ω A) : eval ω (0 : State G A) = 0
  eval_push (ω) {A B} (e : Gate A B) {x} :
    reg x → eval ω (push e x) = push e (eval ω x)
  eval_tens (ω) {A B} {x : State G A} {y : State G B} :
    reg x → reg y → eval ω (x ⊗ₑ y) = eval ω x ⊗ₑ eval ω y
  eval_interp (ω) {A} {x : State G A} {y} (t) :
    reg x → reg y → eval ω (interp x y t) = interp (eval ω x) (eval ω y) t
  eval_warm (ω) {A} {x : State G A} (t) :
    reg x → eval ω (warm x t) = warm (eval ω x) t
  eval_split (ω) {A B : Lab K} {x : State G (A.prod B)} :
    reg x → split (eval ω x) = (eval ω (split x).1, eval ω (split x).2)
  dist_continuous {A} {x y : State G A} :
    reg x → reg y → Continuous (fun ω => dist (eval ω x) (eval ω y))
  integral_dist_sq {A} {x y : State G A} :
    reg x → reg y → (∫ ω, dist (eval ω x) (eval ω y) ^ 2 ∂μ) = dist x y ^ 2
  dense_reg (A) : Dense {x : State G A | reg x}
  closed_box (A) (M : ℝ) :
    IsClosed {x : State G A | reg x ∧ ∀ ω, dist (eval ω x) 0 ≤ M}
  dense_eval (ω A) : Dense (eval ω '' {x : State G A | reg x})

end OAI.NumberTheory.Langlands.EN
