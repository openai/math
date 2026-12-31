module

public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.EN.EntropyPull
import OAI.NumberTheory.Langlands.PullControl
import OAI.NumberTheory.Langlands.EN.PullSplit

/-! # Repeating labels in evaluated geometries -/

public section

namespace OAI.NumberTheory.Langlands.EN.EvalGood

open MeasureTheory

variable {K L : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {G : Geo L} {μ : Measure Ω} {fiber : Ω → Geo L}
    {reg : ∀ {A}, State G A → Prop}
    {eval : ∀ ω {A}, State G A → State (fiber ω) A}

/-- Pullback along repetition. -/
theorem pull (h : EvalGood G μ fiber reg eval) (F : KitFun K L) :
    EvalGood (G.pull F) μ (fun ω => (fiber ω).pull F)
      (fun x => reg (repeated x)) (fun ω _ x => eval ω (repeated x)) where
  split_base := letI := h.split_base; inferInstance
  split_fiber ω := letI := h.split_fiber ω; inferInstance
  control_base := letI := h.control_base; inferInstance
  control_fiber ω := letI := h.control_fiber ω; inferInstance
  reg_zero A := h.reg_zero (F A)
  reg_push e _ hx := h.reg_push (F.gate e) hx
  reg_tens hx hy := h.reg_push (F.mul _ _) (h.reg_tens hx hy)
  reg_interp t hx hy := h.reg_interp t hx hy
  reg_warm t hx := h.reg_warm t hx
  reg_split {A B} x hx := by
    have hz : reg (repeated₂ x) := h.reg_push (F.mul _ _).symm hx
    have r := h.reg_split hz
    rwa [split_repeated₂] at r
  eval_zero ω A := h.eval_zero ω (F A)
  eval_push ω _ _ e _ hx := h.eval_push ω (F.gate e) hx
  eval_tens ω _ _ _ _ hx hy := by
    rw [repeated_tens, h.eval_push ω _ (h.reg_tens hx hy), h.eval_tens ω hx hy]
    rfl
  eval_interp ω _ _ _ t hx hy := h.eval_interp ω t hx hy
  eval_warm ω _ _ t hx := h.eval_warm ω t hx
  eval_split ω {A B} x hx := by
    have hz : reg (repeated₂ x) := h.reg_push (F.mul _ _).symm hx
    have r := h.eval_split ω hz
    rw [split_repeated₂, repeated₂, h.eval_push ω _ hx] at r
    let y : State ((fiber ω).pull F) (A.prod B) := eval ω (repeated x)
    exact (split_repeated₂ y).symm.trans r
  dist_continuous hx hy := h.dist_continuous hx hy
  integral_dist_sq hx hy := h.integral_dist_sq hx hy
  dense_reg A := h.dense_reg (F A)
  closed_box A := h.closed_box (F A)
  dense_eval ω A := h.dense_eval ω (F A)

end OAI.NumberTheory.Langlands.EN.EvalGood
