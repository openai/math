module

public import OAI.Analysis.Langlands.QuadraticGaussians

/-!
# Gaussian-polynomials on products

Separation of variables: spanning by pure tensors.
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands

open scoped Real SchwartzMap

variable {ι E F : Type*} [Fintype ι]

section

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma IsRealPoly.mem_span_tensor {p : E → ℂ} (hp : IsRealPoly p)
    (e : E ≃ₗ[ℝ] (ι → F)) :
    p ∈ Submodule.span ℂ
      {f | ∃ g : ι → F → ℂ, (∀ i, IsRealPoly (g i)) ∧ ∀ x, f x = ∏ i, g i (e x i)} := by
  classical
  induction hp using IsRealPoly.induction with
  | const c =>
    rw [show (fun _ : E => c) = c • 1 by ext; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun _ => .const 1, by simp⟩)
  | linear L =>
    let g (i : ι) := L.comp (e.symm.toLinearMap.comp (LinearMap.single ℝ (fun _ => F) i))
    have : ⇑L = ∑ i, fun x => g i (e x i) := by
      ext x
      simp [g, ← map_sum, Finset.univ_sum_single]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨fun j y => if i = j then g i y else 1, fun j => ?_, by simp⟩
    by_cases h : i = j <;> simp [h]
    · exact .linear _
    · exact .const _
  | add _ _ _ _ hp hq => exact Submodule.add_mem _ hp hq
  | mul _ _ _ _ hp hq =>
    have h := Submodule.mul_mem_mul hp hq
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨g, hg, hg'⟩, _, ⟨k, hk, hk'⟩, rfl⟩
    exact ⟨_, fun i => (hg i).mul (hk i), by simp [hg', hk', Finset.prod_mul_distrib]⟩

lemma IsRealPoly.finsetSum {κ : Type*} (s : Finset κ) {f : κ → E → ℂ}
    (h : ∀ i ∈ s, IsRealPoly (f i)) :
    IsRealPoly (fun x => ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact sum_mem h

lemma IsRealPoly.finsetProd {κ : Type*} (s : Finset κ) {f : κ → E → ℂ}
    (h : ∀ i ∈ s, IsRealPoly (f i)) :
    IsRealPoly (fun x => ∏ i ∈ s, f i x) := by
  simp_rw [← Finset.prod_apply]
  exact prod_mem h

lemma IsRealPoly.natPow {p : E → ℂ} (hp : IsRealPoly p) (n : ℕ) :
    IsRealPoly (fun x => p x ^ n) :=
  pow_mem hp n

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : E → ℝ}

lemma IsRealPoly.smulLeftCLM_mem {p : E → ℂ} (hp : IsRealPoly p)
    {f : 𝓢(E, ℂ)} (hf : f ∈ gaussSubmodule q) :
    SchwartzMap.smulLeftCLM ℂ p f ∈ gaussSubmodule q := by
  obtain ⟨u, hu, hu'⟩ := hf
  refine ⟨_, hp.mul hu, fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hp.hasTemperateGrowth, hu', smul_eq_mul, mul_assoc]

lemma IsPosQuad.exists_gauss (hq : IsPosQuad q) {p : E → ℂ} (hp : IsRealPoly p) :
    ∃ f ∈ gaussSubmodule q, ∀ x, f x = p x * (Real.exp (-π * q x) : ℂ) :=
  ⟨_, hp.smulLeftCLM_mem hq.gauss_mem, by
    simp [SchwartzMap.smulLeftCLM_apply_apply hp.hasTemperateGrowth]⟩

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {r : F → ℝ}

lemma IsPosQuad.exists_tensor (hq : IsPosQuad q)
    (L : ι → E →ₗ[ℝ] F) (h : ∀ x, q x = ∑ i, r (L i x))
    {g : ι → 𝓢(F, ℂ)} (hg : ∀ i, g i ∈ gaussSubmodule r) :
    ∃ f ∈ gaussSubmodule q, ∀ x, f x = ∏ i, g i (L i x) := by
  choose p hp he using fun i => (mem_gaussSubmodule _ _).mp (hg i)
  obtain ⟨f, hf, hf'⟩ := hq.exists_gauss
    (.finsetProd Finset.univ fun i _ => (hp i).comp (L i))
  refine ⟨f, hf, fun x => ?_⟩
  simp only [hf', h, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, he, Finset.prod_mul_distrib]

lemma IsPosQuad.exists_tensor₂ (hq : IsPosQuad q)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : G → ℝ}
    (L : E →ₗ[ℝ] F) (M : E →ₗ[ℝ] G) (h : ∀ x, q x = r (L x) + s (M x))
    {f : 𝓢(F, ℂ)} (hf : f ∈ gaussSubmodule r)
    {g : 𝓢(G, ℂ)} (hg : g ∈ gaussSubmodule s) :
    ∃ F ∈ gaussSubmodule q, ∀ x, F x = f (L x) * g (M x) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  obtain ⟨F, hF, hF'⟩ := hq.exists_gauss ((hu.comp L).mul (hv.comp M))
  refine ⟨F, hF, fun x => ?_⟩
  rw [hF', h, mul_add, Real.exp_add, Complex.ofReal_mul, hu', hv', mul_mul_mul_comm]

variable [FiniteDimensional ℝ F]

lemma IsPosQuad.mem_span_tensor (hq : IsPosQuad q) (hr : IsPosQuad r)
    (e : E ≃ₗ[ℝ] (ι → F)) (h : ∀ x, q x = ∑ i, r (e x i))
    {f : 𝓢(E, ℂ)} (hf : f ∈ gaussSubmodule q) :
    let S := Submodule.span ℂ
      {f | f ∈ gaussSubmodule q ∧ ∃ g : ι → 𝓢(F, ℂ), (∀ i, g i ∈ gaussSubmodule r) ∧
        ∀ x, f x = ∏ i, g i (e x i)}
    f ∈ S := by
  intro S
  obtain ⟨p, hp, hp'⟩ := hf
  suffices ∃ F ∈ S, ∀ x, F x = p x * (Real.exp (-π * q x) : ℂ) by
    obtain ⟨F, hF, hF'⟩ := this
    rwa [show f = F by ext; rw [hp', hF']]
  replace hp := hp.mem_span_tensor e
  clear hp' f
  induction hp using Submodule.span_induction with
  | zero => exact ⟨0, S.zero_mem, by simp⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨f, hf, hf'⟩ := ih
    obtain ⟨g, hg, hg'⟩ := ih'
    exact ⟨_, S.add_mem hf hg, by simp [hf', hg', add_mul]⟩
  | smul c _ _ ih =>
    obtain ⟨f, hf, hf'⟩ := ih
    exact ⟨_, S.smul_mem c hf, by simp [hf', mul_assoc]⟩
  | mem p hp =>
    obtain ⟨g, hg, hp⟩ := hp
    choose u hu he using fun i => hr.exists_gauss (hg i)
    obtain ⟨f, hf, hf'⟩ := hq.exists_tensor
      (fun i => (LinearMap.proj i).comp e.toLinearMap) h hu
    refine ⟨f, Submodule.subset_span ⟨hf, u, hu, hf'⟩, fun x => ?_⟩
    simp only [hf', he, Finset.prod_mul_distrib, h, hp, Finset.mul_sum, Real.exp_sum,
      Complex.ofReal_prod]
    rfl

end OAI.Analysis.Langlands
