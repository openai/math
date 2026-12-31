module

public import OAI.NumberTheory.Langlands.EN.EvalGood
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Extending evaluated embeddings from regular states

Used to identify embeddings of all times on a single evaluated space.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab MeasureTheory

private theorem extend_aux {T X Y : Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (u : T → X) (h : DenseRange u) (f : T → Y) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ x y, dist (f x) (f y) ^ 2 = c * dist (u x) (u y) ^ 2) :
    ∃ g : X → Y, Continuous g ∧ (∀ x, g (u x) = f x) ∧
      ∀ x y, dist (g x) (g y) ^ 2 = c * dist x y ^ 2 := by
  let k : NNReal := ⟨Real.sqrt c, Real.sqrt_nonneg _⟩
  have hk (x y) : dist (f x) (f y) = k * dist (u x) (u y) := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg k.property dist_nonneg)).mp
    rw [hd, mul_pow, show k.val = Real.sqrt c from rfl, Real.sq_sqrt hc]
  have hr : Dense (Set.range u) := h
  let F (x : Set.range u) := f x.property.choose
  have hl : LipschitzWith k F := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hk _ _, x.property.choose_spec, y.property.choose_spec]; exact le_rfl
  have hc : Continuous (hr.extend F) :=
    (hr.uniformContinuous_extend hl.uniformContinuous).continuous
  have he (x) : hr.extend F (u x) = f x := by
    refine (hr.extend_eq hl.continuous ⟨_, x, rfl⟩).trans ?_
    let y : Set.range u := ⟨_, x, rfl⟩
    change f y.property.choose = f x
    rw [← dist_eq_zero, hk, y.property.choose_spec]
    simp [y]
  refine ⟨_,hc,he,?_⟩
  exact h.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun x y => by rw [he, he, hd])

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {G : Geo K} {μ : Measure Ω} {fiber : Ω → Geo K}
    {reg : ∀ {A}, State G A → Prop}
    {eval : ∀ ω {A}, State G A → State (fiber ω) A}

/-- Similarity embedding compatible with the entropy operations. -/
structure GeoSimilar {G H : Geo K} (c : ℝ)
    (f : ∀ {A}, State G A → State H A) : Prop where
  dist_sq {A} (x y : State G A) : dist (f x) (f y) ^ 2 = c * dist x y ^ 2
  zero (A) : f (0 : State G A) = 0
  push {A B} (e : Gate A B) (x) : f (push e x) = push e (f x)
  tens {A B} (x : State G A) (y : State G B) : f (x ⊗ₑ y) = f x ⊗ₑ f y
  warm {A} (x : State G A) (t) : f (warm x t) = warm (f x) t

namespace EvalGood

variable (h : EvalGood G μ fiber reg eval)

include h

/-- At an evaluation, a compatible map on regular states induces an embedding
on all evaluated states. -/
theorem extend (ω) (H : Geo K) (c : ℝ) (hc : 0 ≤ c)
    (f : ∀ {A}, State G A → State H A)
    (hd : ∀ ⦃A⦄ {x y : State G A}, reg x → reg y →
      dist (f x) (f y) ^ 2 = c * dist (eval ω x) (eval ω y) ^ 2)
    (hz : ∀ A, f (0 : State G A) = 0)
    (hp : ∀ {A B} (e : Gate A B) {x}, reg x → f (push e x) = push e (f x))
    (ht : ∀ ⦃A B⦄ {x : State G A} {y : State G B}, reg x → reg y →
      f (x ⊗ₑ y) = f x ⊗ₑ f y)
    (hw : ∀ {A} {x : State G A} (t), reg x → f (warm x t) = warm (f x) t) :
    ∃ g : ∀ {A}, State (fiber ω) A → State H A,
      GeoSimilar c g ∧ ∀ ⦃A⦄ {x : State G A}, reg x → g (eval ω x) = f x := by
  have hr (A) : DenseRange (fun x : {x : State G A // reg x} => eval ω x.val) := by
    exact (h.dense_eval ω A).mono (by rintro _ ⟨x,h,rfl⟩; exact ⟨⟨x,h⟩,rfl⟩)
  choose g ct ge dist_sq using fun A =>
    extend_aux _ (hr A) (fun x => f x.val) c hc (fun x y => hd x.2 y.2)
  have ext {A} {x : State G A} (hx : reg x) : g A (eval ω x) = f x := ge _ ⟨x,hx⟩
  refine ⟨@g, ⟨fun {_} => dist_sq _, ?_, ?_, ?_, ?_⟩, @ext⟩
  · intro A
    rw [← h.eval_zero ω A, ext (h.reg_zero A), hz]
  · intro A B e x
    refine (hr A).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨x,hx⟩
    rw [← h.eval_push ω e hx, ext (h.reg_push e hx), ext hx, hp e hx]
  · intro A B x y
    refine (hr A).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨x,hx⟩
    refine (hr B).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨y,hy⟩
    rw [← h.eval_tens ω hx hy, ext (h.reg_tens hx hy), ext hx, ext hy, ht hx hy]
  · intro A x t
    refine (hr A).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨x,hx⟩
    rw [← h.eval_warm ω t hx, ext (h.reg_warm t hx), ext hx, hw t hx]

end EvalGood
end OAI.NumberTheory.Langlands.EN
