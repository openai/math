module

public import OAI.NumberTheory.BSD.AG.Marks.I
public import OAI.NumberTheory.ShaFiniteness.Green.Number

/-!
# Fields of definition for ordinary sections: linear algebra helpers

The ordinary-variable matrix lines naturally have models over
the Gaussian field (or over ℚ for a real width). This file fixes
the Gaussian field choices and proves elementary linear descent
lemmas to be applied along with the flat base change formula for
sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness IntermediateField

/-- The Gaussian field in ℂ, convenient for having matrix-line models. -/
def gaussField : Amb := ℚ⟮Complex.I⟯

lemma I_mem_gaussField : Complex.I ∈ gaussField := mem_adjoin_simple_self _ _

instance : NumberField gaussField :=
  numberField_adjoin (Set.finite_singleton _) (by simpa using Kalg.I_mem)

variable {F K : Amb}

lemma gaussField_le_iff : gaussField ≤ F ↔ Complex.I ∈ F := adjoin_simple_le_iff

open Classical in
/-- The imaginary unit, or zero if the field does not contain `Complex.I`. -/
def iu (F : Amb) : F := if h : Complex.I ∈ F then ⟨Complex.I, h⟩ else 0

lemma coe_iu (h : Complex.I ∈ F) : (iu F : ℂ) = Complex.I := by simp [iu, h]

lemma iu_sq (h : Complex.I ∈ F) : iu F ^ 2 = -1 := by
  ext
  simp [coe_iu h]

lemma inclusion_iu (h : Complex.I ∈ F) (hFK : F ≤ K) :
    inclusion hFK (iu F) = iu K := Subtype.ext ((coe_iu h).trans (coe_iu (hFK h)).symm)

@[simp] lemma iu_alg : iu alg = Kalg.I := Subtype.ext (coe_iu Kalg.I_mem)

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.ScalarDescent

open TensorProduct Module

variable {k K M V : Type*}
  [Field k] [Field K] [Algebra k K]
  [AddCommGroup M] [Module k M]
  [AddCommGroup V] [Module K V]

/-! If we know a vector space `V` over `K` is a scalar extension of `M` over `k`,
describe the predicate `P` on `V` of coming from `M`. We ask for the actual
equivalence, so that there is no need to discuss diamonds on restricting
scalars to `k`. -/

variable (K) in
/-- There is a scalar projection into values satisfying `q` which extends to
an additive operator on `V`, operating on coefficients relative to any
basis of `P` vectors. This packages the coefficient descent for bases
indexed by arbitrary types later. -/
def Projection (q : K → Prop) (P : V → Prop) : Prop :=
  ∃ f : K → K, f 0 = 0 ∧ f 1 = 1 ∧ (∀ c, q (f c)) ∧
    ∃ g : V →+ V, ∀ ⦃x⦄, P x → ∀ c, g (c • x) = f c • x

variable {q : K → Prop} {P : V → Prop}

section
variable (e : K ⊗[k] M ≃ₗ[K] V)
variable (hP : ∀ x, P x ↔ ∃ y, e (1 ⊗ₜ[k] y) = x)
include hP

lemma span_eq_top : Submodule.span K {x | P x} = ⊤ := by
  refine top_unique ?_
  rintro x -
  obtain ⟨t, rfl⟩ := e.surjective x
  induction t with
  | tmul c y =>
    have hy : P (e (1 ⊗ₜ[k] y)) := (hP _).mpr ⟨y, rfl⟩
    simpa only [← map_smul, smul_tmul', smul_eq_mul, mul_one] using
      (Submodule.span K {x | P x}).smul_mem c (Submodule.subset_span hy)
  | add t u ih₁ ih₂ =>
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂

private lemma transform (f : K →ₗ[k] K) :
    ∃ g : V →+ V, ∀ ⦃x⦄, P x → ∀ c, g (c • x) = f c • x := by
  refine ⟨e.toLinearMap.toAddMonoidHom.comp
    ((f.rTensor M).toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom), ?_⟩
  intro x hx c
  obtain ⟨y, rfl⟩ := (hP _).mp hx
  change e (f.rTensor M (e.symm (c • e (1 ⊗ₜ[k] y)))) = _
  rw [← map_smul e, e.symm_apply_apply, smul_tmul', smul_eq_mul, mul_one,
    LinearMap.rTensor_tmul, ← map_smul e, smul_tmul', smul_eq_mul, mul_one]

lemma projection (hq : ∀ a, q (algebraMap k K a)) : Projection K q P := by
  -- Any projection of K to k induces a projection of V to M, so the
  -- coefficients are fixed by such projections.
  obtain ⟨p, hp⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have h1p : p 1 = 1 := by simpa using DFunLike.congr_fun hp 1
  let f := Algebra.linearMap k K ∘ₗ p
  have h1f : f 1 = 1 := by simp [f, h1p]
  exact ⟨f, map_zero f, h1f, fun _ => hq _, transform e hP f⟩

end

lemma Projection.coeff (h : Projection K q P)
    {ι : Type*} {b : ι → V} (hli : LinearIndependent K b)
    (hb : ∀ i, P (b i)) {s : Finset ι} {c : ι → K} (hs : P (∑ i ∈ s, c i • b i)) :
    ∀ i ∈ s, q (c i) := by
  obtain ⟨f, _, h1f, hf, g, hg⟩ := h
  have ht := hg hs 1
  rw [one_smul, h1f, one_smul, map_sum] at ht
  simp_rw [hg (hb _)] at ht
  intro i hi
  have hcoef : f (c i) = c i := linearIndependent_iff'ₛ.mp hli s (fun j => f (c j)) c ht i hi
  exact hcoef ▸ hf _

lemma Projection.repr (h : Projection K q P) {ι : Type*}
    (b : Basis ι K V) (hb : ∀ i, P (b i))
    {x : V} (hx : P x) (i : ι) :
    q (b.repr x i) := by
  classical
  by_cases hi : b.repr x i = 0
  · obtain ⟨f,h0,_,hf,_⟩ := h
    rw [hi, ← h0]; exact hf _
  · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum] at hx
    exact h.coeff b.linearIndependent hb hx i (Finsupp.mem_support_iff.mpr hi)

end OAI.NumberTheory.BSD.ScalarDescent
