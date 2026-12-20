module
public import OAI.NumberTheory.BSD.C05.Gauss.Tame
public import OAI.NumberTheory.BSD.C05.Gauss.Av

/-!
# av on Slow functions: inequalities and Fubini

Unless stated otherwise, `μ` is implicit. Side conditions `Slow f` are at
the end, solved by `fun_prop` by default but can also be supplied explicitly.

```
example (μ : Measure ℝ) [Tame μ] :
    av μ (fun x => x) ≤ av μ (fun x => |x| + x^2) :=
  av_mono fun x => (le_abs_self x).trans (le_add_of_nonneg_right (sq_nonneg _))
```
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [Tame μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Slow.av_eq {f : X → E} (hf : Slow f) :
    av μ f = ∫ x, f x ∂μ :=
  BSD.av_eq hf.integrable

theorem av_congr_ae {f g : X → E} (h : ∀ᵐ x ∂μ, f x = g x)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av μ f = av μ g := by
  rw [hf.av_eq, hg.av_eq]; exact integral_congr_ae h

section inequalities

variable {f g : X → ℝ}

theorem av_mono (h : ∀ x, f x ≤ g x)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av μ f ≤ av μ g := by
  rw [hf.av_eq, hg.av_eq]
  exact integral_mono hf.integrable hg.integrable h

theorem av_mono' (μ : Measure X) [Tame μ] (f g : X → ℝ) (h : ∀ x, f x ≤ g x)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av μ f ≤ av μ g :=
  av_mono h hf hg

theorem av_nonneg (h : ∀ x, 0 ≤ f x) (hf : Slow f := by fun_prop) :
    0 ≤ av μ f := by
  rw [hf.av_eq]; exact integral_nonneg h

theorem av_sq_nonneg (hf : Slow f := by fun_prop) :
    0 ≤ av μ (fun x => f x ^ 2) :=
  av_nonneg (fun _ => sq_nonneg _) (hf.pow _)

theorem norm_av_le_of_norm_le {f : X → E} (h : ∀ x, ‖f x‖ ≤ g x)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    ‖av μ f‖ ≤ av μ g := by
  rw [hf.av_eq, hg.av_eq]
  exact norm_integral_le_of_norm_le hg.integrable (Filter.Eventually.of_forall h)

theorem norm_av_le {f : X → E} (hf : Slow f := by fun_prop) :
    ‖av μ f‖ ≤ av μ (fun x => ‖f x‖) :=
  norm_av_le_of_norm_le (fun _ => le_rfl) hf hf.norm

theorem abs_av_le (hf : Slow f := by fun_prop) :
    |av μ f| ≤ av μ (fun x => |f x|) :=
  norm_av_le hf

theorem av_cs_general {h : X → ℝ}
    (bound : ∀ x t, 0 ≤ f x * (t * t) + 2 * h x * t + g x)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) (hh : Slow h := by fun_prop) :
    av μ h ^ 2 ≤ av μ f * av μ g := by
  have p : discrim (av μ f) (2 * av μ h) (av μ g) ≤ 0 := by
    apply discrim_le_zero; intro t
    have := av_nonneg (μ := μ) (f := fun x => f x * (t * t) + 2 * h x * t + g x)
      (fun x => bound x t)
    simpa using this
  unfold discrim at p
  linarith

theorem av_mul_sq_le (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av μ (fun x => f x * g x) ^ 2 ≤ av μ (fun x => f x ^ 2) * av μ (fun x => g x ^ 2) :=
  av_cs_general (fun x t => by linarith [sq_nonneg (f x * t + g x)])
    (hf.pow 2) (hg.pow 2) (hf.mul hg)

theorem av_mul_le (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av μ (fun x => f x * g x) ≤ √(av μ (fun x => f x ^ 2)) * √(av μ (fun x => g x ^ 2)) := by
  rw [← Real.sqrt_mul (av_sq_nonneg hf)]
  exact Real.le_sqrt_of_sq_le (av_mul_sq_le hf hg)

variable [IsProbabilityMeasure μ]

theorem av_le {c : ℝ} (h : ∀ x, f x ≤ c) (hf : Slow f := by fun_prop) : av μ f ≤ c := by
  rw [← av_const μ c]
  exact av_mono h hf (Slow.const c)

theorem le_av {c : ℝ} (h : ∀ x, c ≤ f x) (hf : Slow f := by fun_prop) : c ≤ av μ f := by
  rw [← av_const μ c]
  exact av_mono h (Slow.const c) hf

theorem exists_le_av (μ : Measure X) [Tame μ] [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Slow f := by fun_prop) :
    ∃ x, f x ≤ av μ f := by
  rw [hf.av_eq]; exact exists_le_integral hf.integrable

theorem exists_av_le (μ : Measure X) [Tame μ] [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Slow f := by fun_prop) :
    ∃ x, av μ f ≤ f x := by
  simpa using exists_le_av μ (fun x => -f x) hf.neg

theorem sq_av_le (hf : Slow f := by fun_prop) : av μ f ^ 2 ≤ av μ (fun x => f x ^ 2) := by
  simpa using av_mul_sq_le (μ := μ) hf (Slow.const 1)

theorem norm_av_sq_le {f : X → E} (hf : Slow f := by fun_prop) :
    ‖av μ f‖ ^ 2 ≤ av μ (fun x => ‖f x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_av_le hf) 2).trans (sq_av_le hf.norm)

end inequalities

theorem av_indicator {s : Set X} (hs : MeasurableSet s) (f : X → E)
    (hf : Slow f := by fun_prop) :
    av μ (s.indicator f) = av (μ.restrict s) f := by
  let := Tame.borel μ
  rw [(hf.indicator hs).av_eq, hf.av_eq, integral_indicator hs]

section map

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem av_comp {g : Ω → X} (h : MeasurePreserving g ν μ) (f : X → E)
    (hf : Slow f := by fun_prop) :
    av ν (fun x => f (g x)) = av μ f := by
  rw [hf.av_eq, av_eq]
  · exact h.hasLaw.integral_comp hf.integrable.aestronglyMeasurable
  · exact h.integrable_comp_of_integrable hf.integrable

theorem av_identDistrib {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {f : X → Z} {g : Ω → Z}
    (h : IdentDistrib f g μ ν) (u : Z → E)
    (hu : Slow u := by fun_prop) (hf : Slow f := by fun_prop) :
    av μ (fun x => u (f x)) = av ν (fun x => u (g x)) := by
  borelize E
  have h' := h.comp hu.measurable
  rw [(hu.comp hf).av_eq, av_eq]
  · exact h'.integral_eq
  · exact h'.integrable_snd (hu.comp hf).integrable

end map

section fubini

@[fun_prop] theorem slow_av {P : Type*} [PseudoMetricSpace P] {f : P → X → E}
    (hf : Slow (fun z : P × X => f z.1 z.2)) :
    Slow (fun p => av μ (fun x => f p x)) := by
  let := Tame.borel μ
  let := Tame.second μ
  let := Tame.finite (μ := μ)
  have hp (p) : Slow (f p) := hf.comp ((Slow.const p).prodMk Slow.id)
  refine Slow.of_sep_dist 0 (fun p₀ => ?_) (fun s _ => ?_)
  · simp only [dist_zero_right]
    cases isEmpty_or_nonempty X
    · refine (Slow.Bd.const 0).mono (fun p => ?_)
      rw [show f p = fun _ => 0 from funext fun x => isEmptyElim x, av_zero, norm_zero]
    let x₀ := Classical.ofNonempty (α := X)
    obtain ⟨n, hn⟩ := hf.bd_norm (p₀,x₀)
    let u x := (2 + dist x x₀)^n
    refine ((Slow.Bd.const (av μ u)).mul
      (((Slow.Bd.const 2).add Slow.Bd.base).pow n (fun x => by positivity))
      (fun x => by positivity)).mono (fun p => ?_)
    rw [← av_mul_const]
    refine norm_av_le_of_norm_le (fun x => ?_) (hp p) (by unfold u; fun_prop)
    refine (hn (p,x)).trans ?_
    rw [Prod.dist_eq]
    change (2 + max (dist p p₀) (dist x x₀))^n ≤ (2 + dist x x₀)^n * _
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rcases le_total (dist p p₀) (dist x x₀) with h|h
    · rw [max_eq_right h]
      exact le_mul_of_one_le_right (by positivity) (one_le_two.trans (by simp))
    · rw [max_eq_left h]
      exact le_mul_of_one_le_left (by positivity) (one_le_two.trans (by simp))
  · borelize (s : Type _)
    simp_rw [fun p => (hp p).av_eq (μ := μ)]
    have hm : StronglyMeasurable (fun z : s × X => ((z.1 : P), z.2)) :=
      Continuous.stronglyMeasurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right (hf.comp_meas hm)

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {ν : Measure Y} [Tame ν]

theorem av_fubini (f : X × Y → E) (hf : Slow f := by fun_prop) :
    av (μ.prod ν) f = av μ (fun x => av ν (fun y => f (x,y))) := by
  let := Tame.finite (μ := μ)
  let := Tame.finite (μ := ν)
  rw [hf.av_eq, integral_prod _ hf.integrable, (slow_av (by fun_prop)).av_eq]
  congr 1; funext x
  exact (hf.comp ((Slow.const x).prodMk Slow.id)).av_eq.symm

theorem av_fubini_symm (f : X × Y → E) (hf : Slow f := by fun_prop) :
    av (μ.prod ν) f = av ν (fun y => av μ (fun x => f (x,y))) := by
  let := Tame.finite (μ := μ)
  let := Tame.finite (μ := ν)
  rw [hf.av_eq, integral_prod_symm _ hf.integrable, (slow_av (by fun_prop)).av_eq]
  congr 1; funext y
  exact (hf.comp (Slow.id.prodMk (Slow.const y))).av_eq.symm

theorem av_swap (f : X → Y → E)
    (hf : Slow (fun z : X × Y => f z.1 z.2) := by fun_prop) :
    av μ (fun x => av ν (fun y => f x y)) = av ν (fun y => av μ (fun x => f x y)) :=
  (av_fubini _ hf).symm.trans (av_fubini_symm _ hf)

theorem av_av (f : X → Y → E)
    (hf : Slow (fun z : X × Y => f z.1 z.2) := by fun_prop) :
    av μ (fun x => av ν (fun y => f x y)) = av (μ.prod ν) (fun z => f z.1 z.2) :=
  (av_fubini _ hf).symm

end fubini

end OAI.NumberTheory.BSD
