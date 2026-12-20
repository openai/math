module

public import Mathlib.Algebra.Order.Algebra
public import OAI.AlgebraicGeometry.Resolution.Graded.Weight.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.Basic
import OAI.RingTheory.Dimension.FiniteType
import OAI.RingTheory.LogValuation.Center

/-!
# A weighted algebra with marked boundary generators

We start from a graded algebra in its field of fractions together with finitely many
homogeneous generators of both the algebra and a boundary ideal. We assume smoothness
off the boundary. Later we specialize to the case of a positive-characteristic perfect
base field; the aim is to construct a homogeneous ideal resolving the boundary.

Each `x : s.CenteredValuation` has infinitesimal values and is centered on the algebra.
Its depth is the negative of the largest value of a boundary generator, hence zero
away from the boundary.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory.CommonField

noncomputable section

/-- A weighted algebra with marked boundary generators. -/
structure MarkedAlgebra (k K : Type u) [Field k] [Field K] [Algebra k K] where
  A : Subalgebra k K
  [finiteType : Algebra.FiniteType k A]
  [isFractionRing : IsFractionRing A K]
  weight : Weight A
  /-- Algebra generators. -/
  generators : Finset K
  one_mem_generators : 1 ∈ generators
  generator_ne_zero : ∀ {f}, f ∈ generators → f ≠ 0
  generator_homogeneous : ∀ {f}, f ∈ generators → weight.Homogeneous f
  adjoin_generators : Algebra.adjoin k (generators : Set K) = A
  /-- Marked generators of the boundary ideal. -/
  mark : Finset K
  mark_subset : mark ⊆ generators
  mark_nonempty : mark.Nonempty
  smoothOff : SmoothOff A (ringSpan A mark)

namespace MarkedAlgebra

attribute [instance] finiteType isFractionRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (s : MarkedAlgebra k K) {f : K}

/-- The boundary ideal as submodule. -/
def boundary : Submodule k K := ringSpan s.A s.mark

/-- Some nonzero homogeneous ideal resolves the marked boundary. -/
def HasResolvingCenter : Prop :=
  ∃ S : Finset K, (∀ f ∈ S, f ∈ s.A ∧ s.weight.Homogeneous f) ∧
    ringSpan s.A S ≠ 0 ∧ Resolves s.A s.boundary (ringSpan s.A S)

lemma generator_mem (hf : f ∈ s.generators) : f ∈ s.A :=
  s.adjoin_generators ▸ Algebra.subset_adjoin hf

lemma mark_mem (hf : f ∈ s.mark) : f ∈ s.A := s.generator_mem (s.mark_subset hf)
lemma mark_ne_zero (hf : f ∈ s.mark) : f ≠ 0 := s.generator_ne_zero (s.mark_subset hf)
lemma mark_homogeneous (hf : f ∈ s.mark) :
    s.weight.Homogeneous f := s.generator_homogeneous (s.mark_subset hf)

/-- A log valuation of the fraction field centered on `A` with infinitesimal values. -/
structure CenteredValuation where
  valuation : LogValuation K ValueField
  infinitesimal (f : K) (b : ℝ) (hb : 0 < b) : |valuation.value f| < algebraMap ℝ ValueField b
  nonpos : ∀ {f}, f ∈ s.A → valuation.value f ≤ 0

namespace CenteredValuation

variable {s} (x : s.CenteredValuation)

instance trivial : x.valuation.Trivial k where
  eq_zero' c hc := by
    rw [x.valuation.eq_value ((map_ne_zero (algebraMap k K)).mpr hc)]
    have hi := x.nonpos (s.A.algebraMap_mem c⁻¹)
    rw [map_inv₀, x.valuation.value_inv, neg_nonpos] at hi
    rw [le_antisymm (x.nonpos (s.A.algebraMap_mem c)) hi, WithBot.coe_zero]

lemma map_nonpos (hf : f ∈ s.A) : x.valuation f ≤ 0 :=
  (x.valuation.le_value f).trans (WithBot.coe_le_coe.mpr (x.nonpos hf))

/-- Depth into the boundary. -/
def depth : ValueField := -s.mark.sup' s.mark_nonempty x.valuation.value

lemma le_neg_depth (hf : f ∈ s.mark) : x.valuation.value f ≤ -x.depth := by
  rw [depth, neg_neg]
  exact Finset.le_sup' _ hf

lemma exists_eq_neg_depth : ∃ f ∈ s.mark, x.valuation.value f = -x.depth := by
  rw [depth, neg_neg]
  obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_sup' s.mark_nonempty x.valuation.value
  exact ⟨f, hf, he.symm⟩

lemma depth_nonneg : 0 ≤ x.depth := by
  obtain ⟨f, hf, he⟩ := x.exists_eq_neg_depth
  rw [← neg_nonpos, ← he]
  exact x.nonpos (s.mark_mem hf)

lemma depth_infinitesimal (b : ℝ) (hb : 0 < b) : x.depth < algebraMap ℝ ValueField b := by
  obtain ⟨f, -, he⟩ := x.exists_eq_neg_depth
  have h := x.infinitesimal f b hb
  rwa [he, abs_neg, abs_of_nonneg x.depth_nonneg] at h

end CenteredValuation

lemma exists_depth_eq_zero : ∃ x : s.CenteredValuation, x.depth = 0 := by
  let v := s.weight.valuation.map (0 : ValueField →+o ValueField)
  have hv (f : K) : v.value f = 0 := by simp [v]
  have hi (f : K) (b : ℝ) (hb : 0 < b) : |v.value f| < algebraMap ℝ ValueField b := by
    rw [hv, abs_zero]
    exact algebraMap_pos _ hb
  let x : s.CenteredValuation := ⟨v, hi, fun _ => (hv _).le⟩
  obtain ⟨f, -, he⟩ := x.exists_eq_neg_depth
  exact ⟨x, neg_eq_zero.mp (he.symm.trans (hv f))⟩

/-- Infinitesimal valuations dominate every local subalgebra containing the given algebra. -/
theorem exists_dominating [Algebra.EssFiniteType k K] (R : Subalgebra k K)
    [IsLocalRing R] (hR : s.A ≤ R) :
    ∃ x : s.CenteredValuation, ∀ f ∈ R,
      x.valuation.value f ≤ 0 ∧ (x.valuation.value f = 0 → f⁻¹ ∈ R) := by
  obtain ⟨v, hv, hi⟩ := LogValuation.exists_dominating R (enatTrdeg_lt_top k K)
  exact ⟨⟨v, hi, fun hf => (hv _ (hR hf)).1⟩, hv⟩

/-- Depth and constant degrees. -/
def parameters : Set (s.CenteredValuation → ValueField) :=
  insert CenteredValuation.depth (Set.range fun f _ => s.weight.valuation.value f)

lemma depth_mem_parameters : CenteredValuation.depth ∈ s.parameters := .inl rfl

lemma weight_mem_parameters (f : K) : (fun _ => s.weight.valuation.value f) ∈ s.parameters :=
  .inr ⟨f, rfl⟩

end MarkedAlgebra
end
end OAI.AlgebraicGeometry.Resolution.Graded
