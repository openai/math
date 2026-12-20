module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Basic

/-!
# Gaussian rotations and mixing
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Std F] [Centered (gauss F)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem gauss_linear (A : E →ₗ[ℝ] V) :
    avg (gauss E) (fun x ↦ A x) = 0 := by rw [avg_linear_id, avg_id, map_zero]

theorem gauss_prod_mul {f : E → ℝ} {g : F → ℝ} (hf : Pleasant f) (hg : Pleasant g) :
    avg (gauss (E × F)) (fun x ↦ f x.1 * g x.2) = avg (gauss E) f * avg (gauss F) g := by
  rw [gauss_fubini (by fun_prop)]
  simp only [avg_const_mul, avg_mul_const]

theorem gauss_fst (F : Type*) [MeasurableSpace F] [Std F] {f : E → V} (hf : Pleasant f) :
    avg (gauss (E × F)) (fun x ↦ f x.1) = avg (gauss E) f :=
  avg_comp measurePreserving_fst f hf

theorem gauss_snd (E : Type*) [MeasurableSpace E] [Std E] {f : F → V} (hf : Pleasant f) :
    avg (gauss (E × F)) (fun x ↦ f x.2) = avg (gauss F) f :=
  avg_comp measurePreserving_snd f hf

/-- Split a linear test variance on independent factors. -/
theorem prod_variance (L : E × F →ₗ[ℝ] ℝ) :
    avg (gauss (E × F)) (fun x ↦ L x ^ 2) =
      avg (gauss E) (fun x ↦ L (x,0) ^ 2) + avg (gauss F) (fun x ↦ L (0,x) ^ 2) := by
  let A := L.comp (LinearMap.inl ℝ E F)
  let B := L.comp (LinearMap.inr ℝ E F)
  have h (x) : L x ^ 2 = A x.1 ^ 2 + B x.2 ^ 2 + 2 * (A x.1 * B x.2) := by
    have : L x = A x.1 + B x.2 := by
      simp [A,B,← map_add]
    rw [this]; ring
  rw [avg_congr h, avg_add, avg_add, avg_const_mul,
    gauss_prod_mul (Pleasant.linear A) (Pleasant.linear B),
    gauss_linear, zero_mul, mul_zero, add_zero]
  exact congrArg₂ (· + ·)
    (gauss_fst F (f := fun x ↦ A x ^ 2) (by fun_prop))
    (gauss_snd E (f := fun x ↦ B x ^ 2) (by fun_prop))

theorem preserving_two {a b c d : ℝ} (h₁ : a^2 + b^2 = 1)
    (h₂ : c^2 + d^2 = 1) (h₃ : a*c + b*d = 0) :
    MeasurePreserving (fun x ↦ (a • x.1 + b • x.2, c • x.1 + d • x.2))
      (gauss (E × E)) (gauss (E × E)) := by
  let L : E × E →ₗ[ℝ] E × E :=
    { toFun x := (a • x.1 + b • x.2, c • x.1 + d • x.2)
      map_add' := by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
      map_smul' := by
        intros; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module }
  refine preserving L ?_; intro A
  rw [show (fun x ↦ A (L x) ^ 2) = (fun x ↦ (A.comp L) x ^ 2) from rfl,
      prod_variance, prod_variance, ← avg_add, ← avg_add]
  apply avg_congr; intro x
  have h (s t : ℝ) : A (s • x, t • x) = s * A (x,0) + t * A (0,x) := by
    rw [show (s • x, t • x) = s • (x, (0 : E)) + t • ((0 : E), x) by ext <;> simp]
    simp only [map_add,map_smul,smul_eq_mul]
  simp only [LinearMap.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, smul_zero,
    add_zero, zero_add, h]
  linear_combination A (x,0)^2*h₁ + A (0,x)^2*h₂ + 2*A (x,0)*A (0,x)*h₃

theorem preserving_hadamard :
    MeasurePreserving (fun x ↦ ((Real.sqrt 2)⁻¹ • (x.1 + x.2),
      (Real.sqrt 2)⁻¹ • (x.1 - x.2))) (gauss (E × E)) (gauss (E × E)) := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; norm_num
  simpa only [smul_add,smul_neg,neg_smul,sub_eq_add_neg] using
    preserving_two (E := E) (c := (Real.sqrt 2)⁻¹) (d := -(Real.sqrt 2)⁻¹)
      h (by rwa [neg_sq]) (by ring)

theorem preserving_rotation {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (fun x ↦ (a • x.1 + b • x.2, -b • x.1 + a • x.2))
      (gauss (E × E)) (gauss (E × E)) :=
  preserving_two h (by rwa [neg_sq,add_comm]) (by ring)

variable {ι : Type*} [Fintype ι]

theorem gauss_eval_mul [DecidableEq ι] (i j : ι) {f g : E → ℝ}
    (hf : Pleasant f) (hg : Pleasant g) :
    avg (gauss (ι → E)) (fun x ↦ f (x i) * g (x j)) =
      if i = j then avg (gauss E) (fun x ↦ f x * g x)
      else avg (gauss E) f * avg (gauss E) g := by
  split
  · subst j; exact gauss_eval i (hf.mul hg)
  · rename_i h
    exact (gauss_eval_pair h (fun x ↦ f x.1 * g x.2) (by fun_prop)).trans
      (gauss_prod_mul hf hg)

/-- Covariance of weighted sums. -/
theorem mix_cov (s t : ι → ℝ) (A B : E →ₗ[ℝ] ℝ) :
    avg (gauss (ι → E)) (fun x ↦ A (∑ i, s i • x i) * B (∑ i, t i • x i)) =
      (s ⬝ᵥ t) * avg (gauss E) (fun x ↦ A x * B x) := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  simp only [Finset.mul_sum, avg_sum]
  apply Finset.sum_congr rfl; intro i _
  have h (j) :
      avg (gauss (ι → E)) (fun x ↦ s i * A (x i) * (t j * B (x j))) =
        if i = j then s i * t j * avg (gauss E) (fun x ↦ A x * B x) else 0 := by
    simp only [mul_mul_mul_comm (s i) _ (t j), avg_const_mul]
    rw [gauss_eval_mul i j (Pleasant.linear A) (Pleasant.linear B), gauss_linear]
    split <;> simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem dot_nonneg (s : ι → ℝ) : 0 ≤ s ⬝ᵥ s :=
  Finset.sum_nonneg (fun _ _ ↦ mul_self_nonneg _)

theorem mix_variance (s : ι → ℝ) (A : E →ₗ[ℝ] ℝ) :
    avg (gauss (ι → E)) (fun x ↦ A (∑ i, s i • x i) ^ 2) =
      avg (gauss E) (fun x ↦ A (Real.sqrt (s ⬝ᵥ s) • x) ^ 2) := by
  simp only [map_smul, smul_eq_mul, mul_pow, Real.sq_sqrt (dot_nonneg s)]
  simp only [sq]
  rw [mix_cov, avg_const_mul]

theorem gauss_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E →ₗ[ℝ] G) (B : F →ₗ[ℝ] G)
    (h : ∀ L : G →ₗ[ℝ] ℝ, avg (gauss E) (fun x ↦ L (A x) ^ 2) =
      avg (gauss F) (fun x ↦ L (B x) ^ 2))
    {f : G → V} (hf : Pleasant f) :
    avg (gauss E) (fun x ↦ f (A x)) =
      avg (gauss F) (fun x ↦ f (B x)) := by
  borelize G
  rw [← avg_map _ A hf, ← avg_map _ B hf, map_eq A B h]

private def mixer (s : ι → ℝ) : (ι → E) →ₗ[ℝ] E where
  toFun x := ∑ i, s i • x i
  map_add' := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm _ c]

theorem avg_mix (s : ι → ℝ) {f : E → V} (hf : Pleasant f) :
    avg (gauss (ι → E)) (fun x ↦ f (∑ i, s i • x i)) =
      avg (gauss E) (fun x ↦ f (Real.sqrt (s ⬝ᵥ s) • x)) :=
  gauss_eq (mixer (E := E) s) (Real.sqrt (s ⬝ᵥ s) • (LinearMap.id : E →ₗ[ℝ] E)) (mix_variance s) hf

theorem avg_mix_pair {s t : ι → ℝ} (hst : s ⬝ᵥ t = 0)
    (f : E × E → V) (hf : Pleasant f) :
    avg (gauss (ι → E)) (fun x ↦ f (∑ i, s i • x i, ∑ i, t i • x i)) =
      avg (gauss (E × E)) (fun x ↦
        f (Real.sqrt (s ⬝ᵥ s) • x.1, Real.sqrt (t ⬝ᵥ t) • x.2)) := by
  let L := ((mixer (E := E) s).prod (mixer t))
  let R : E × E →ₗ[ℝ] E × E :=
    (Real.sqrt (s ⬝ᵥ s) • LinearMap.id).prodMap
      (Real.sqrt (t ⬝ᵥ t) • LinearMap.id)
  refine gauss_eq L R ?_ hf; intro K
  let A := K.comp (LinearMap.inl ℝ E E)
  let B := K.comp (LinearMap.inr ℝ E E)
  have h (a b : E) : K (a,b)^2 = A a ^ 2 + B b ^ 2 + 2 * (A a * B b) := by
    have : K (a,b) = A a + B b := by simp [A,B,← map_add]
    rw [this]; ring
  change avg (gauss (ι → E)) (fun x ↦ K (∑ i, s i • x i, ∑ i, t i • x i) ^ 2) =
    avg (gauss (E × E)) (fun x ↦ (K.comp R) x ^ 2)
  rw [avg_congr (fun _ ↦ h _ _), avg_add, avg_add, avg_const_mul, mix_cov,
      hst, zero_mul, mul_zero, add_zero, mix_variance s, mix_variance t, prod_variance]
  apply congrArg₂ (· + ·)
  · apply avg_congr; intro x
    change K (_,0) ^ 2 = K (_, Real.sqrt (t ⬝ᵥ t) • (0 : E)) ^ 2
    rw [smul_zero]; rfl
  · apply avg_congr; intro x
    change K (0,_) ^ 2 = K (Real.sqrt (s ⬝ᵥ s) • (0 : E), _) ^ 2
    rw [smul_zero]; rfl

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
