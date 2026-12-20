module

public import OAI.AlgebraicGeometry.Resolution.Graded.Weight.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Choosing a real weight

Given an `ℕ^J`-grading on a domain, choose a separating additive degree
`ℕ^J → ℝ`. The map to Hahn series that takes homogeneous elements to
the corresponding monomials extends to a field homomorphism. Read off
the weight data (valuation, leading part, coefficient projections) on
field elements from their series. On the graded ring all the series in
question are finite, and the notion of homogeneous element is unchanged.
-/

open OAI.RingTheory

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

open HahnSeries

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {J : Type u} {A : Subalgebra k K} {P : (J → ℕ) → Submodule k K}

namespace Weight

open OrderDual

variable (J) in
/-- Choose a real weighting separating all the multidegrees. -/
theorem exists_separating_degree [Fintype J] :
    ∃ χ : (J → ℕ) →+ ValueField, Function.Injective χ ∧
      ∀ d, χ d ∈ Set.range (algebraMap ℝ ValueField) := by
  obtain ⟨e, he⟩ : ∃ e : (J → ℚ) →ₗ[ℚ] ℝ, Function.Injective e := by
    apply Module.Free.exists_linearMap_injective_of_lift_rank_lt
    rw [Real.rank_rat_real, Cardinal.lift_continuum, Cardinal.lift_uzero]
    exact (Module.rank_lt_aleph0 _ _).trans Cardinal.aleph0_lt_continuum
  let i : (J → ℕ) →+ (J → ℚ) :=
    { toFun := fun d j => d j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let χ := (algebraMap ℝ ValueField).toAddMonoidHom.comp (e.toAddMonoidHom.comp i)
  refine ⟨χ, ?_, fun d => ⟨e (i d), rfl⟩⟩
  intro a b h
  have hi : i a = i b := he ((algebraMap ℝ ValueField).injective h)
  exact funext fun j => Nat.cast_injective (congrFun hi j : (a j : ℚ) = b j)

@[elab_as_elim]
theorem induction_piece (hP : IsGrading A P) {motive : K → Prop}
    {f : K} (hf : f ∈ A) (piece : ∀ d x, x ∈ P d → motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive f :=
  Submodule.iSup_induction (motive := motive) (x := f) P (hP.iSup.ge hf) piece
    (piece 0 0 (P 0).zero_mem) add

/-- Recovery of an element of `A` by summing sufficiently many coefficients. -/
theorem sum_coeff {χ : (J → ℕ) →+ ValueField} (hP : IsGrading A P)
    (t : K →+ K⟦ValueFieldᵒᵈ⟧)
    (ht : ∀ d f, f ∈ P d → t f = single (toDual (χ d)) f)
    {f : K} (hf : f ∈ A) :
    ∃ s : Finset ValueField, ∑ d ∈ s, (t f).coeff (toDual d) = f := by
  suffices ∃ s₀ : Finset ValueField, ∀ s, s₀ ⊆ s → ∑ d ∈ s, (t f).coeff (toDual d) = f by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs s le_rfl⟩
  refine induction_piece hP hf ?_ ?_
  · intro d f hf
    refine ⟨{χ d}, fun s hs => ?_⟩
    rw [ht d f hf]
    have hm := hs (Finset.mem_singleton_self _)
    simp [coeff_single, hm]
  · intro f g ihf ihg
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨u, hu⟩ := ihg
    refine ⟨s ∪ u, fun v hv => ?_⟩
    simp only [map_add, coeff_add, Finset.sum_add_distrib,
      hs v (Finset.subset_union_left.trans hv), hu v (Finset.subset_union_right.trans hv)]

/-- Build an initial linear map by specifying it on each direct summand. -/
theorem exists_graded_linear_map (hP : IsGrading A P) (χ : (J → ℕ) →+ ValueField) :
    ∃ t : K →ₗ[k] K⟦ValueFieldᵒᵈ⟧, ∀ d f, f ∈ P d →
      t f = single (toDual (χ d)) f := by
  classical
  let σ : (Π₀ d, P d) →ₗ[k] K := DFinsupp.lsum ℕ (fun d => (P d).subtype)
  have hs : LinearMap.ker σ = ⊥ := by
    apply (LinearMap.ker_eq_bot (M := Π₀ d, P d) (M₂ := K)
      (τ₁₂ := RingHom.id k) (f := σ)).2
    exact hP.indep.dfinsupp_lsum_injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (V := Π₀ d, P d) (V' := K) (K := k) σ hs
  let τ (d) : (P d) →ₗ[k] K⟦ValueFieldᵒᵈ⟧ :=
    (single.linearMap (toDual (χ d))).comp (P d).subtype
  refine ⟨(DFinsupp.lsum ℕ τ).comp g, fun d f hf => ?_⟩
  have hgs := LinearMap.congr_fun hg (DFinsupp.single d ⟨f, hf⟩)
  dsimp only [LinearMap.comp_apply, σ, LinearMap.id_apply] at hgs
  rw [DFinsupp.lsum_single, Submodule.subtype_apply, Subtype.coe_mk] at hgs
  rw [LinearMap.comp_apply, hgs, DFinsupp.lsum_single]
  rfl

theorem scalar_piece (hP : IsGrading A P) (a : k) :
    algebraMap k K a ∈ P 0 := by
  simpa only [Algebra.smul_def, mul_one] using (P 0).smul_mem a hP.one

/-- Make the map multiplicative on `A`, and pass to the fraction field. -/
theorem exists_graded_embedding [IsFractionRing A K] (hP : IsGrading A P)
    (χ : (J → ℕ) →+ ValueField) :
    ∃ φ : K →ₐ[k] K⟦ValueFieldᵒᵈ⟧, ∀ d f, f ∈ P d →
      φ f = single (toDual (χ d)) f := by
  obtain ⟨t, ht⟩ := exists_graded_linear_map hP χ
  have hmul (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
      t (f * g) = t f * t g := by
    refine induction_piece hP hf ?_ ?_
    · intro d f hf
      refine induction_piece hP hg ?_ ?_
      · intro e g hg
        rw [ht _ _ hf, ht _ _ hg,
          ht _ _ (hP.mul d e (Submodule.mul_mem_mul hf hg)),
          single_mul_single, map_add]
        rfl
      · intro _ _ ih₁ ih₂
        rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
    · intro _ _ ih₁ ih₂
      rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  let ι : A →+* K⟦ValueFieldᵒᵈ⟧ :=
    { (t.comp A.val.toLinearMap).toAddMonoidHom with
      map_one' := by
        change t 1 = _
        rw [ht _ _ hP.one, map_zero]
        rfl
      map_mul' := fun a b => hmul a b a.property b.property }
  have hi : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, hf⟩ he
    obtain ⟨s, hs⟩ := sum_coeff hP t.toAddMonoidHom ht hf
    change t.toAddMonoidHom f = 0 at he
    rw [he] at hs
    apply Subtype.ext
    simpa using hs.symm
  let i : K →+* K⟦ValueFieldᵒᵈ⟧ := IsFractionRing.lift hi
  have hi' (d f) (hf : f ∈ P d) :
      i f = single (toDual (χ d)) f :=
    (IsFractionRing.lift_algebraMap (K := K) hi
      ⟨f, hP.le _ hf⟩).trans (ht d f hf)
  have hscalar (a : k) :
      i (algebraMap k K a) = algebraMap k K⟦ValueFieldᵒᵈ⟧ a := by
    rw [hi' _ _ (scalar_piece hP a), map_zero, HahnSeries.algebraMap_apply]
    rfl
  exact ⟨{i with commutes' := hscalar}, hi'⟩

/-- A realization of the graded algebra in the Hahn series field of its fraction field.
The injective degree takes real values. Each homogeneous element maps to a single
term with that degree as exponent and the original element as coefficient. -/
structure HahnEmbedding (A : Subalgebra k K) (P : (J → ℕ) → Submodule k K) where
  graded : IsGrading A P
  degree : (J → ℕ) →+ ValueField
  degree_injective : Function.Injective degree
  degree_real : ∀ d, degree d ∈ Set.range (algebraMap ℝ ValueField)
  series : K →ₐ[k] K⟦ValueFieldᵒᵈ⟧
  series_of_mem (d f) : f ∈ P d → series f = single (toDual (degree d)) f

namespace HahnEmbedding

variable (M : HahnEmbedding A P)

def valuation : LogValuation K ValueField where
  toFun f := WithTop.ofDual (M.series f).orderTop
  map_zero' := by rw [map_zero, orderTop_zero]; rfl
  map_one' := by rw [map_one, orderTop_one]; rfl
  map_mul' f g := by rw [map_mul, orderTop_mul]; rfl
  map_add' f g := by
    rw [map_add]
    rcases le_total (M.series f).orderTop (M.series g).orderTop with h | h
    · apply le_max_of_le_left
      apply WithTop.ofDual_le_ofDual_iff.mpr
      exact (min_eq_left h).symm.le.trans min_orderTop_le_orderTop_add
    · apply le_max_of_le_right
      apply WithTop.ofDual_le_ofDual_iff.mpr
      exact (min_eq_right h).symm.le.trans min_orderTop_le_orderTop_add

def lead : K →*₀ K where
  toFun f := (M.series f).leadingCoeff
  map_zero' := by rw [map_zero, leadingCoeff_zero]
  map_one' := by rw [map_one, leadingCoeff_one]
  map_mul' f g := by rw [map_mul, leadingCoeff_mul]

def coeff (d : ValueField) : K →ₗ[k] K :=
  (HahnSeries.coeff.linearMap (toDual d)).comp M.series.toLinearMap

theorem lead_apply (f : K) : M.lead f = (M.series f).leadingCoeff := rfl

theorem coeff_apply (d : ValueField) (f : K) :
    M.coeff d f = (M.series f).coeff (toDual d) := rfl

theorem lead_piece {d} {f : K} (hf : f ∈ P d) : M.lead f = f := by
  rw [M.lead_apply, M.series_of_mem d f hf, leadingCoeff_of_single]

theorem coeff_value (f : K) : M.coeff (M.valuation.value f) f = M.lead f := by
  by_cases hf : f = 0
  · simp [hf]
  have h : M.valuation.value f = ofDual (M.series f).order := by
    apply M.valuation.value_eq
    change WithTop.ofDual _ = _
    rw [← order_eq_orderTop_of_ne_zero ((map_ne_zero M.series).mpr hf)]
    rfl
  rw [h, M.coeff_apply, M.lead_apply, leadingCoeff_eq]
  rfl

theorem coeff_lt {f : K} {d : ValueField} (h : M.valuation f < ↑d) : M.coeff d f = 0 := by
  apply coeff_eq_zero_of_lt_orderTop
  exact (WithTop.ofDual_lt_iff (α := ValueField) (x := ↑d) (y := (M.series f).orderTop)).mp h

/-- If a coefficient on `A` is nonzero, it lies in the unique piece
corresponding to that degree. -/
theorem coeff_piece {d : ValueField} {f : K} (hf : f ∈ A) (hd : M.coeff d f ≠ 0) :
    ∃ a, M.degree a = d ∧ M.coeff d f ∈ P a := by
  by_cases h : d ∈ Set.range M.degree
  · obtain ⟨a, rfl⟩ := h
    refine ⟨a, rfl, ?_⟩
    refine induction_piece M.graded hf ?_ ?_
    · intro b g hg
      rw [M.coeff_apply, M.series_of_mem b g hg, coeff_single]
      split
      next he =>
        have : a = b := M.degree_injective (toDual.injective he)
        exact this.symm ▸ hg
      next => exact (P a).zero_mem
    · intro _ _ ih₁ ih₂
      rw [map_add]
      exact (P a).add_mem ih₁ ih₂
  · exfalso
    apply hd
    refine induction_piece M.graded hf ?_ ?_
    · intro b g hg
      rw [M.coeff_apply, M.series_of_mem b g hg, coeff_single]
      exact ite_eq_right (fun he => h ⟨b, toDual.injective he.symm⟩)
    · intro _ _ ih₁ ih₂
      rw [map_add, ih₁, ih₂, zero_add]

theorem leading_piece {f : K} (hf : f ∈ A) :
    ∃ d, M.degree d = M.valuation.value f ∧ M.lead f ∈ P d := by
  by_cases h : f = 0
  · exact ⟨0, by simp [h], by simp [h]⟩
  rw [← M.coeff_value]
  apply M.coeff_piece hf
  rw [M.coeff_value]
  exact (map_ne_zero M.lead).mpr h

theorem image_lead_of_mem {f : K} (hf : f ∈ A) :
    M.series (M.lead f) = single (toDual (M.valuation.value f)) (M.lead f) := by
  obtain ⟨d, hd, hm⟩ := M.leading_piece hf
  rw [M.series_of_mem d _ hm, hd]

theorem value_real_of_mem {f : K} (hf : f ∈ A) :
    M.valuation.value f ∈ Set.range (algebraMap ℝ ValueField) := by
  obtain ⟨d, hd, _⟩ := M.leading_piece hf
  exact hd ▸ M.degree_real d

theorem real_value_and_series_lead [IsFractionRing A K] (f : K) :
    M.valuation.value f ∈ Set.range (algebraMap ℝ ValueField) ∧
      M.series (M.lead f) = single (toDual (M.valuation.value f)) (M.lead f) := by
  by_cases hf : f = 0
  · have : f ∈ A := hf.symm ▸ A.zero_mem
    exact ⟨M.value_real_of_mem this, M.image_lead_of_mem this⟩
  obtain ⟨b, hb, hb0, hab⟩ : ∃ b ∈ A, b ≠ 0 ∧ f * b ∈ A := by
    obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective A f
    change (a : K) / (b : K) = f at he
    have hb0 : (b : K) ≠ 0 := by
      intro h
      rw [h, div_zero] at he
      exact hf he.symm
    exact ⟨b, b.property, hb0, by rw [← (div_eq_iff hb0).mp he]; exact a.property⟩
  have hv := M.valuation.value_mul hf hb0
  constructor
  · obtain ⟨r, hr⟩ := M.value_real_of_mem hab
    obtain ⟨s, hs⟩ := M.value_real_of_mem hb
    exact ⟨r - s, by rw [map_sub, hr, hs, hv, add_sub_cancel_right]⟩
  · have hn : M.series (M.lead b) ≠ 0 :=
      (map_ne_zero _).mpr ((map_ne_zero _).mpr hb0)
    apply mul_right_cancel₀ hn
    rw [← map_mul, ← map_mul, M.image_lead_of_mem hab,
      map_mul M.lead, hv, M.image_lead_of_mem hb, single_mul_single]
    rfl

def weight [IsFractionRing A K] : Weight A where
  valuation := M.valuation
  lead := M.lead
  coeff := M.coeff
  value_real f := (M.real_value_and_series_lead f).1
  valuation_trivial := by
    constructor
    intro a ha
    change WithTop.ofDual (M.series _).orderTop = _
    rw [M.series_of_mem _ _ (scalar_piece M.graded a), orderTop_single (by exact (map_ne_zero _).mpr ha),
      map_zero]
    rfl
  lead_algebraMap a := M.lead_piece (scalar_piece M.graded a)
  coeff_value := M.coeff_value
  coeff_of_lt := M.coeff_lt
  coeff_lead d f := by
    by_cases h : f = 0
    · simp [h]
    rw [M.coeff_apply, (M.real_value_and_series_lead f).2, coeff_single, M.valuation.eq_value h]
    simp only [WithBot.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  coeff_lead_mul d f g := by
    rw [M.coeff_apply, map_mul M.series, (M.real_value_and_series_lead f).2, coeff_single_mul, M.coeff_apply]
    rfl
  coeff_mem := by
    intro d f hf
    by_cases h : M.coeff d f = 0
    · exact h.symm ▸ A.zero_mem
    obtain ⟨a, _, hm⟩ := M.coeff_piece hf h
    exact M.graded.le _ hm
  coeff_coeff d e f hf := by
    by_cases h : M.coeff e f = 0
    · simp [h]
    obtain ⟨a, ha, hm⟩ := M.coeff_piece hf h
    rw [M.coeff_apply d, M.series_of_mem _ _ hm, ha, coeff_single]
    simp only [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exists_sum_coeff := sum_coeff M.graded M.series.toLinearMap.toAddMonoidHom M.series_of_mem

end HahnEmbedding

end Weight

open Weight in
/-- Realize the multigrading by a weight that separates multidegrees.
The homogeneous elements are preserved exactly. -/
public theorem Weight.exists_of_multigrading [Fintype J] [IsFractionRing A K]
    (hP : IsGrading A P) :
    ∃ W : Weight A, ∀ f, (∃ d, f ∈ P d) ↔ f ∈ A ∧ W.Homogeneous f := by
  obtain ⟨χ, hsep, hreal⟩ := exists_separating_degree J
  obtain ⟨φ, hφ⟩ := exists_graded_embedding hP χ
  let M : HahnEmbedding A P := ⟨hP, χ, hsep, hreal, φ, hφ⟩
  refine ⟨M.weight, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hf⟩
    exact ⟨hP.le _ hf, M.lead_piece hf⟩
  · rintro ⟨hf, he⟩
    change M.lead f = f at he
    obtain ⟨d, _, hm⟩ := M.leading_piece hf
    exact ⟨d, he ▸ hm⟩

/-- Finite homogeneous generators, keeping designated generators. -/
public theorem Weight.exists_homogeneous_generators [Algebra.FiniteType k A] (W : Weight A)
    (m : Finset K) (hm : ∀ f ∈ m, f ∈ A ∧ f ≠ 0 ∧ W.Homogeneous f) :
    ∃ s : Finset K, m ⊆ s ∧ 1 ∈ s ∧ (∀ f ∈ s, f ≠ 0 ∧ W.Homogeneous f) ∧
      Algebra.adjoin k (s : Set K) = A := by
  classical
  obtain ⟨u, hu⟩ : A.FG := A.fg_iff_finiteType.mpr inferInstance
  have hmem (f : u) : (f : K) ∈ A := by
    rw [← hu]
    exact Algebra.subset_adjoin f.property
  choose D hD using fun f : u => W.exists_sum_coeff (hmem f)
  let t (f : u) := ((D f).image (fun d => W.coeff d f)).erase 0
  let s := insert 1 (m ∪ Finset.univ.biUnion t)
  have hs : ∀ x ∈ s, x ∈ A ∧ x ≠ 0 ∧ W.Homogeneous x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hm x hx
    obtain ⟨f, _, hxf⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne, hxf⟩ := Finset.mem_erase.mp hxf
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxf
    exact ⟨W.coeff_mem (hmem f), hne, W.homogeneous_coeff (hmem f)⟩
  refine ⟨s, ?_, Finset.mem_insert_self .., fun f h => (hs f h).2, le_antisymm ?_ ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · exact Algebra.adjoin_le (fun _ h => (hs _ h).1)
  · refine hu.ge.trans (Algebra.adjoin_le ?_)
    intro f hf
    let y : u := ⟨f, hf⟩
    change (y : K) ∈ Algebra.adjoin k (s : Set K)
    rw [← hD y]
    apply sum_mem
    intro d hd
    by_cases h : W.coeff d y = 0
    · rw [h]; exact zero_mem _
    apply Algebra.subset_adjoin
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, ?_⟩
    exact Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩

end OAI.AlgebraicGeometry.Resolution.Graded
