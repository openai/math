module

public import OAI.AlgebraicGeometry.Langlands.TateEval
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Coefficient maps on strict Tate algebras
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

open Filter Topology

variable (σ : Type*) {A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B]

section

variable {R : Type*} [CommSemiring R] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Continuous f)

/-- Apply a continuous algebra map to all coefficients. -/
def map : TateAlg σ A →ₐ[R] TateAlg σ B where
  toFun x := mk (fun d => f (coeff d x))
    (by simpa [Function.comp_def] using (hf.tendsto 0).comp x.tendsto_coeff)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  map_one' := by
    classical
    ext d
    simp only [coeff_mk, ← map_one (algebraMap R (TateAlg σ A)),
      ← map_one (algebraMap R (TateAlg σ B)), coeff_algebraMap]
    split <;> simp
  map_mul' := by
    classical
    intros
    ext
    simp [coeff_mul]
  commutes' := by
    classical
    intro r
    ext
    simp only [coeff_mk, coeff_algebraMap]
    split <;> simp

@[simp]
lemma coeff_map (x) (d) : coeff d (map σ f hf x) = f (coeff d x) := rfl

lemma map_monomial (d) (a) :
    map σ f hf (monomial d a) = monomial d (f a) := by
  classical
  ext
  simp only [coeff_map, coeff_monomial]
  split <;> simp

@[simp] lemma map_algebraMap (a) :
    map σ f hf (algebraMap A _ a) = algebraMap B _ (f a) := by
  rw [← monomial_zero, map_monomial, monomial_zero]

@[simp] lemma map_X (i : σ) : map σ f hf (X i) = X i := by
  simpa only [← X_pow_eq_monomial, map_one, pow_one] using
    map_monomial σ f hf (Finsupp.single i 1) 1

@[fun_prop]
lemma continuous_map : Continuous (map σ f hf) := by
  apply continuous_of_continuousAt_zero
  rw [Metric.continuousAt_iff, map_zero]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) _ (half_pos hε)
  simp only [map_zero, dist_zero_right] at h
  refine ⟨δ,hδ, fun {x} hx => ?_⟩
  rw [dist_zero_right] at hx ⊢
  exact (norm_le_iff.mpr fun d => (h ((norm_coeff_le x d).trans_lt hx)).le).trans_lt
    (half_lt_self hε)

end

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K A]
  [NormedAlgebra K B] [CompleteSpace A] [CompleteSpace B]

lemma map_surjective (f : A →ₐ[K] B) (hf : Continuous f) (hs : Function.Surjective f) :
    Function.Surjective (map σ f hf) := by
  let g : A →L[K] B := ⟨f.toLinearMap, hf⟩
  obtain ⟨C,-,hC⟩ := g.exists_preimage_norm_le hs
  intro y
  choose x he hb using fun d => hC (coeff d y)
  have ht : Tendsto x cofinite (𝓝 0) :=
    squeeze_zero_norm hb (by simpa using y.tendsto_coeff.norm.const_mul C)
  exact ⟨mk x ht, ext fun d => he d⟩

end OAI.AlgebraicGeometry.Langlands.TateAlg
