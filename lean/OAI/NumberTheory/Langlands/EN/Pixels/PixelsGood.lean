module

public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.EN.Pixels.PixelsFiber
public import Mathlib.MeasureTheory.Measure.OpenPos
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.MeasureTheory.Langlands.Dense

/-! # Good evaluations -/

public section

namespace OAI.NumberTheory.Langlands.EN.Pixels

open MeasureTheory.Langlands

open Lab _root_.MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
  [μ.IsOpenPosMeasure] {G : Geo K} {H : Ω → Geo K} {A B : Lab K}
  (P : Pixels G μ H)

theorem eval_split (h : P.Nearest) (ω) {x : State G (A.prod B)} (hx : P.Reg x) :
    split (P.eval ω x) = (P.eval ω (split x).1, P.eval ω (split x).2) := by
  obtain ⟨hf,hs⟩ := h.reg_split hx
  refine split_eq_of_min _ _ _ fun a b => ?_
  refine by_dense₂ (P.dense_eval ω _) (P.dense_eval ω _)
    (isClosed_le continuous_const (by fun_prop)) ?_ a b
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  change P.Reg a at ha
  change P.Reg b at hb
  rw [← P.eval_tens ω hf hs, ← P.eval_tens ω ha hb,
    P.dist_eval ω hx (hf.tens hs), P.dist_eval ω hx (ha.tens hb)]
  exact by_ae μ (isClosed_le (P.continuous_dist hx (hf.tens hs))
    (P.continuous_dist hx (ha.tens hb))) (h x a b) ω

theorem split_fiber [Split G] (h : P.Nearest) (ω) : Split (P.fiber ω) where
  grouped x y := by
    refine by_dense₂ (P.dense_eval ω _) (P.dense_eval ω _)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change P.Reg x at hx
    change P.Reg y at hy
    rw [← P.eval_tens ω hx hy, ← P.eval_push ω _ (hx.tens hy),
      P.eval_split h ω ((hx.tens hy).push _), P.eval_split h ω hx, P.eval_split h ω hy,
      Split.grouped]
    exact Prod.ext (P.eval_tens ω (h.reg_split hx).1 (h.reg_split hy).1)
      (P.eval_tens ω (h.reg_split hx).2 (h.reg_split hy).2)

theorem box_iff (x : State G A) (M : ℝ) :
    (P.Reg x ∧ ∀ ω, dist (P.eval ω x) 0 ≤ M) ↔
      (∀ᵐ ω ∂μ, dist (P.image x ω) 0 ≤ M) := by
  constructor
  · rintro ⟨hx,h⟩
    refine .of_forall fun ω => ?_
    rw [← P.image_zero A ω, ← P.dist_eval ω hx (P.reg_zero A), P.eval_zero]
    exact h ω
  · intro h
    have hx : P.Reg x := ⟨M,h⟩
    refine ⟨hx, fun ω => ?_⟩
    rw [← P.eval_zero ω A, P.dist_eval ω hx (P.reg_zero A)]
    refine by_ae μ (isClosed_le (P.continuous_dist hx (P.reg_zero A)) continuous_const) ?_ ω
    simpa only [PixelMap.image_zero]

theorem evalGood [Split G] [Control G] [∀ ω, Control (P.fiber ω)]
    (h : P.Nearest) (hd : P.Thick) :
    EvalGood G μ P.fiber P.Reg (fun ω => P.eval ω) where
  split_base := inferInstance
  split_fiber := P.split_fiber h
  control_base := inferInstance
  control_fiber _ := inferInstance
  reg_zero := P.reg_zero
  reg_push e _ hx := hx.push e
  reg_tens hx hy := hx.tens hy
  reg_interp t hx hy := hx.interp hy t
  reg_warm t hx := hx.warm t
  reg_split := h.reg_split
  eval_zero := P.eval_zero
  eval_push ω := P.eval_push ω
  eval_tens ω := P.eval_tens ω
  eval_interp ω := P.eval_interp ω
  eval_warm ω := P.eval_warm ω
  eval_split ω := P.eval_split h ω
  dist_continuous hx hy := by
    simp_rw [fun ω => P.dist_eval ω hx hy]
    exact P.continuous_dist hx hy
  integral_dist_sq hx hy := by
    simp_rw [fun ω => P.dist_eval ω hx hy]
    exact P.integral_dist_sq ..
  dense_reg := hd
  closed_box A M := by
    simp_rw [P.box_iff]
    exact P.closed_box A M
  dense_eval := P.dense_eval

end OAI.NumberTheory.Langlands.EN.Pixels
