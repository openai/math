module
public import OAI.NumberTheory.BSD.C05.Gauss.Centered

/-!
# Independence and Gaussian rotations
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

theorem identDistrib_of_indep {Ω A B U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → U} {g : Ω → V} {a : A → U} {b : B → V}
    (h : IndepFun f g P) (ha : IdentDistrib f a P μ) (hb : IdentDistrib g b P ν)
    (ma : Measurable a) (mb : Measurable b) :
    IdentDistrib (fun x => (f x, g x)) (fun z => (a z.1, b z.2)) P (μ.prod ν) := by
  refine ⟨ha.aemeasurable_fst.prodMk hb.aemeasurable_fst, by fun_prop, ?_⟩
  rw [h.map_prod_eq_prod_map_map ha.aemeasurable_fst hb.aemeasurable_fst, ha.map_eq, hb.map_eq]
  exact Measure.map_prod_map _ _ ma mb

theorem mp_of_indep {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure A} {ν : Measure B}
    {f : Ω → A} {g : Ω → B}
    (h : IndepFun f g P) (hf : MeasurePreserving f P μ) (hg : MeasurePreserving g P ν) :
    MeasurePreserving (fun x => (f x, g x)) P (μ.prod ν) := by
  refine ⟨hf.measurable.prodMk hg.measurable, ?_⟩
  rw [h.map_prod_eq_prod_map_map hf.measurable.aemeasurable hg.measurable.aemeasurable,
      hf.map_eq, hg.map_eq]

theorem av_indep {Ω A B : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] {P : Measure Ω} [Tame P]
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : Ω → A} {g : Ω → B}
    (h : IndepFun f g P) (u : A → B → V)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop)
    (hu : Slow (fun z : A × B => u z.1 z.2) := by fun_prop) :
    av P (fun x => u (f x) (g x)) = av (P.prod P) (fun z => u (f z.1) (g z.2)) := by
  obtain ⟨_, _, _, _⟩ := (inferInstance : Tame P)
  exact av_identDistrib (identDistrib_of_indep h
    (.refl hf.measurable.aemeasurable) (.refl hg.measurable.aemeasurable)
    hf.measurable hg.measurable) _ hu

theorem mp_pi_pair {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j)) :=
  mp_of_indep
    ((iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)).indepFun h)
    (measurePreserving_eval μ i) (measurePreserving_eval μ j)

/-- Linear combination of two samples. -/
@[expose] def gaussMix (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) : E × E →ₗ[ℝ] E :=
  a • LinearMap.fst ℝ E E + b • LinearMap.snd ℝ E E

theorem gaussMix_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : ℝ) (x : E × E) :
    gaussMix E a b x = a • x.1 + b • x.2 := rfl

section rotate

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ] [Centered μ]

theorem gaussian_neg : MeasurePreserving (fun x => -x) μ μ := by
  refine gaussian_mp (-LinearMap.id) ?_
  intro l
  exact av_congr fun x => by simp

theorem av_mix_cov (a b c d : ℝ) (l r : E →ₗ[ℝ] ℝ) :
    av (μ.prod μ) (fun z => l (a • z.1 + b • z.2) * r (c • z.1 + d • z.2)) =
      (a*c + b*d) * av μ (fun x => l x * r x) := by
  have expand (x y : E) :
      l (a • x + b • y) * r (c • x + d • y) =
        (a*c) * (l x * r x) + (b*d) * (l y * r y)
          + (a*d) * (l x * r y) + (b*c) * (r x * l y) := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  rw [av_fubini _]
  simp only [expand, av_add, av_const, av_const_mul, Centered.linear, mul_zero]
  ring

theorem gaussian_mix {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (fun z => a • z.1 + b • z.2) (μ.prod μ) μ := by
  refine gaussian_mp (gaussMix E a b) ?_
  intro l
  simp only [gaussMix_apply, sq, av_mix_cov]
  rw [show a*a+b*b=1 by simpa [sq] using h, one_mul]

theorem gaussian_mix_pair {a b c d : ℝ} (h₁ : a^2 + b^2 = 1) (h₂ : c^2 + d^2 = 1)
    (h : a*c + b*d = 0) :
    MeasurePreserving (fun z => (a • z.1 + b • z.2, c • z.1 + d • z.2))
      (μ.prod μ) (μ.prod μ) := by
  have hi : IndepFun (gaussMix E a b) (gaussMix E c d) (μ.prod μ) :=
    gaussian_indep _ _ fun l r => by
      simp only [gaussMix_apply, av_mix_cov, h, zero_mul]
  exact mp_of_indep hi (gaussian_mix μ h₁) (gaussian_mix μ h₂)

theorem gaussian_rotate {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (fun z => (a • z.1 - b • z.2, b • z.1 + a • z.2))
      (μ.prod μ) (μ.prod μ) := by
  simpa only [neg_smul, sub_eq_add_neg] using gaussian_mix_pair μ
    (a := a) (b := -b) (c := b) (d := a) (by simpa) (by rwa [add_comm]) (by ring)

theorem gaussian_mix_scaled {a b c : ℝ} (h : a^2 + b^2 = c^2) :
    IdentDistrib (fun z => a • z.1 + b • z.2) (fun x => c • x) (μ.prod μ) μ := by
  refine gaussian_identDistrib (μ := μ.prod μ) (ν := μ) (gaussMix E a b) (c • LinearMap.id) ?_
  intro l
  simp only [gaussMix_apply, sq, av_mix_cov, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, smul_eq_mul]
  rw [← av_const_mul]
  exact av_congr fun x => by rw [← sq a, ← sq b, h]; ring

theorem gaussian_rotate_scaled {a b c : ℝ} (h : a^2 + b^2 = c^2) :
    IdentDistrib (fun z => (a • z.1 - b • z.2, b • z.1 + a • z.2))
      (fun z => (c • z.1, c • z.2)) (μ.prod μ) (μ.prod μ) := by
  have hi : IndepFun (gaussMix E a (-b)) (gaussMix E b a) (μ.prod μ) :=
    gaussian_indep _ _ fun l r => by
      simp only [gaussMix_apply, av_mix_cov]
      ring
  simpa only [gaussMix_apply, neg_smul, sub_eq_add_neg] using
    identDistrib_of_indep hi
      (gaussian_mix_scaled μ (show a^2 + (-b)^2 = c^2 by simpa))
      (gaussian_mix_scaled μ (by rwa [add_comm])) (by fun_prop) (by fun_prop)

end rotate
end OAI.NumberTheory.BSD
