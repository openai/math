module

public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Play.Rel

/-! # Integrating measurements -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting

open EN MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {G : Geo K} {μ : Measure Ω} {fiber : Ω → Geo K}
    {reg : ∀ {A}, State G A → Prop}
    {eval : ∀ ω {A}, State G A → State (fiber ω) A}
    {S : Script K} {p : Nat.Primes}
    {M : Acting S p (State G)}
    {F : ∀ ω, Acting S p (State (fiber ω))}

theorem rel_eval (h : EvalGood G μ fiber reg eval)
    (sample : ∀ i, reg (M.sample i) ∧ ∀ ω, eval ω (M.sample i) = (F ω).sample i)
    (shot : ∀ i t, reg (M.shot i t) ∧ ∀ ω, eval ω (M.shot i t) = (F ω).shot i t) :
    M.stage.Rel (Play.pi (fun ω => (F ω).stage))
      (fun _ x y => reg x ∧ ∀ ω, eval ω x = y ω) where
  anchor A t := ⟨h.reg_warm t (h.reg_zero A), fun ω =>
    (h.eval_warm ω t (h.reg_zero A)).trans (congrArg (fun z => warm z t) (h.eval_zero ω A))⟩
  sample := sample
  shot := shot
  push e _ _ hx := ⟨h.reg_push e hx.1, fun ω =>
    (h.eval_push ω e hx.1).trans (congrArg _ (hx.2 ω))⟩
  tens hx hy := ⟨h.reg_tens hx.1 hy.1, fun ω =>
    (h.eval_tens ω hx.1 hy.1).trans (congrArg₂ _ (hx.2 ω) (hy.2 ω))⟩

theorem goodAt_of_eval [IsProbabilityMeasure μ]
    (h : EvalGood G μ fiber reg eval)
    (hr : M.stage.Rel (Play.pi (fun ω => (F ω).stage))
      (fun _ x y => reg x ∧ ∀ ω, eval ω x = y ω))
    {rate mult c}
    (hf : ∀ ω, (F ω).GoodAt rate mult c) :
    M.GoodAt rate mult c := by
  intro A x y r req
  have hx := hr.eval x
  have hy := hr.eval y
  rw [Play.pi_eval] at hx hy
  rw [← h.integral_dist_sq hx.1 hy.1]
  have e (ω) : dist (eval ω (M.stage.eval x)) (eval ω (M.stage.eval y)) ^ 2 = mult * r := by
    rw [hx.2 ω, hy.2 ω]
    exact hf ω req
  simp_rw [e]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
