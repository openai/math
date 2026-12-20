module

public import OAI.Analysis.Nonarchimedean.GaussCylinder.Basic
public import OAI.Analysis.Nonarchimedean.Basic
public import OAI.RingTheory.Frobenius.Field
public import OAI.RingTheory.Frobenius.MonomialBound
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.EssentialFiniteness
import OAI.RingTheory.Frobenius.PowerSeries
import OAI.RingTheory.Frobenius.SeparatingBasis
import OAI.RingTheory.Frobenius.Completion
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A dense p-basis for a Gauss cylinder

A p-basis with bounded distortion stays p-independent in the cylinder by
specialization of polynomial norms. The variable adds one independent element.
Over the perfect constants enriched by the scales, a separating transcendence
basis and a primitive element perturbed by a small multiple of the variable
generate a dense field. Newton iteration recovers the primitive element, hence
also the variable. These generators constitute a p-basis of the cylinder.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

noncomputable section

namespace OAI.Analysis.Nonarchimedean.GaussCylinder

universe u

open IntermediateField

variable {K F : Type u} [NormedField K] [NormedField F] [NormedAlgebra K F]
  {τ : ℝ × ℕ → F} (h : GaussCylinder K τ)

local notation "ι" => algebraMap K F
local notation "z" => τ (0, 1)

include h

/-! ## p-independence -/

variable [IsUltrametricDist F]

/-- The variable is not in the closed subfield generated using only exponents
divisible by `p`. Otherwise it could be strictly approximated by a fraction.
Clearing the denominator would contradict orthogonality, since shifting by the
variable gives disjoint support. -/
public theorem variable_notMem_closure {p : ℕ} (hp : 1 < p) :
    z ∉ closure (adjoin K (Set.range fun d ↦ τ (p • d)) : Set F) := by
  intro hm
  let t (d) := τ (p • d)
  have h₀ : t 0 = 1 := by simp [t, h.monomial_zero]
  have hadd a b : t (a + b) = t a * t b := by rw [← h.monomial_add, ← smul_add]
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.mp hm 1 zero_lt_one
  change y ∈ adjoin K (Set.range t) at hy
  obtain ⟨A, hA, B, hB, he⟩ := mem_adjoin_iff_div.mp (neg_mem hy)
  by_cases hb : B = 0
  · simp [hb] at he
    simp [he, h.norm_variable] at hy'
  have he' : B * -y = A := (mul_comm ..).trans ((eq_div_iff hb).mp he)
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hb), ← norm_mul,
    sub_eq_add_neg, mul_add, he', mul_one, add_comm] at hy'
  apply hy'.not_ge
  let L (d : ℝ × ℕ) := p • d
  let R (d : ℝ × ℕ) := p • d + (0, 1)
  have hi : Function.Injective (Sum.elim L R) := by
    have hl : Function.Injective L := nsmul_right_injective (by omega)
    refine hl.sumElim (fun _ _ e ↦ hl (add_right_cancel e)) (fun a b e ↦ ?_)
    have e' : p * a.2 = p * b.2 + 1 := by
      simpa [L, R] using congrArg Prod.snd e
    replace e' := congrArg (· % p) e'
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hp] at e'
    exact Nat.zero_ne_add_one _ e'
  obtain ⟨S, a, rfl⟩ := exists_sum_monomials h₀ hadd hA
  obtain ⟨T, b, rfl⟩ := exists_sum_monomials h₀ hadd hB
  rw [Finset.sum_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j hj
  have bound := h.orthogonal hi (S.disjSum T) (Sum.elim a b) (.inr j)
    (Finset.inr_mem_disjSum.mpr hj)
  have formula d : τ (R d) = t d * z := h.monomial_add _ _
  simp only [Finset.sum_disjSum, Sum.elim_inr, Sum.elim_inl, formula, ← mul_assoc] at bound
  rwa [norm_mul, h.norm_variable, mul_one] at bound

open MvPolynomial in
/-- At least one more p-independent element. `SpecializesPolynomialNorms` gives preservation of the
original quantitative bound. Then add the variable, using `variable_notMem_closure`. -/
public theorem succ_le_pRank {p n : ℕ} [hp : Fact p.Prime] [CharP F p] {x : Fin n → K}
    (hx : IsPIndependent p x) (hb : ∃ a, PMonomialBound p x a) :
    n + 1 ≤ pRank p F := by
  suffices IsPIndependent p (Option.elim' z (ι ∘ x)) by
    simpa using this.card_le_pRank
  apply isPIndependent_option_iff.mpr
  constructor
  · obtain ⟨a, ha⟩ := hb
    refine PMonomialBound.independent (a := a) ?_ (fun i ↦ (map_ne_zero _).mpr (hx.ne_zero i))
    intro c e
    let A : MvPolynomial (Fin n → Fin p) K := X e ^ p * pMonomial (C ∘ x) e
    let B : MvPolynomial (Fin n → Fin p) K := pSum p (C ∘ x) X
    have closed : IsClosed {f : _ → ℝ | f A ≤ a * f B} :=
      isClosed_le (continuous_apply A) (continuous_const.mul (continuous_apply B))
    have bound : ‖aeval c A‖ ≤ a * ‖aeval c B‖ := by
      refine closure_minimal ?_ closed (h.specializes _ c)
      rintro _ ⟨y, rfl⟩
      simpa only [Set.mem_ofPred_eq, A, B, map_mul, map_pow, aeval_X, map_pMonomial, map_pSum,
        Function.comp_apply, aeval_C, Algebra.algebraMap_self_apply] using ha y e
    simpa only [A, B, map_mul, map_pow, aeval_X, map_pMonomial, map_pSum,
      Function.comp_def, aeval_C] using bound
  · intro hm
    let S := adjoin K (Set.range fun d ↦ τ (p • d))
    have le : pField p (Set.range (ι ∘ x)) ≤ S.toSubfield.topologicalClosure := by
      refine pField_le.mpr ⟨fun y ↦ ?_, Set.range_subset_iff.mpr fun i ↦
        subset_closure (S.algebraMap_mem _)⟩
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.pow p)) (h.dense_adjoin y)
      change (adjoin K (Set.range τ)).toSubfield ≤
        S.toSubfield.topologicalClosure.comap (frobenius F p)
      apply adjoin_le_subfield
      · rintro _ ⟨b, rfl⟩
        exact subset_closure (pow_mem (S.algebraMap_mem b) _)
      · rintro _ ⟨d, rfl⟩
        change τ d ^ p ∈ S.toSubfield.topologicalClosure
        rw [h.monomial_pow]
        exact subset_closure (subset_adjoin _ _ (Set.mem_range_self d))
    exact h.variable_notMem_closure hp.out.one_lt (le hm)

/-! ## Rationality -/

omit h in
open Polynomial Metric in
/-- A Krasner-type recovery argument. A Newton update with coefficients
in the base field improves any sufficiently close approximation. -/
lemma mem_of_separable_of_close {B F : Type*} [Field B] [NontriviallyNormedField F] [Algebra B F]
    {x : F} (hx : IsSeparable B x) :
    ∃ ε > (0 : ℝ), ∀ (S : Subfield F), IsClosed (S : Set F) →
      (∀ b, algebraMap B F b ∈ S) → ∀ y ∈ S, ‖y - x‖ < ε → x ∈ S := by
  let P := minpoly B x
  have hx0 : aeval x P = 0 := minpoly.aeval B x
  obtain ⟨a, b, hab⟩ := hx
  let Q := X - b * P
  have hq : aeval x Q = x := by simp [Q, hx0]
  have hq' : aeval x (derivative Q) = 0 := by
    have : aeval x b * aeval x (derivative P) = 1 := by
      simpa [← show P = minpoly B x from rfl, hx0] using congrArg (aeval x) hab
    simp [Q, derivative_mul, hx0, this]
  -- One application of Q cuts the error in half. Thus a closed subfield with
  -- a sufficiently good approximation must have distance zero.
  obtain ⟨ε, hε, hQ⟩ := Metric.eventually_nhds_iff.mp
    ((Q.hasDerivAt_aeval x).isLittleO.bound one_half_pos)
  refine ⟨ε, hε, fun S hS halg y hym hy ↦ ?_⟩
  by_contra hout
  have hnn : (S : Set F).Nonempty := ⟨y, hym⟩
  have hp := (hS.notMem_iff_infDist_pos hnn).mp hout
  have hi : infDist x S < ε := (infDist_lt_iff hnn).mpr
    ⟨y, hym, by rwa [dist_comm, dist_eq_norm]⟩
  obtain ⟨w, hwm, hw⟩ := (infDist_lt_iff hnn).mp (lt_min hi (lt_two_mul_self hp))
  rw [dist_comm, lt_min_iff] at hw
  have hw' := hQ hw.1
  rw [hq, hq', smul_zero, sub_zero, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm (aeval w Q)] at hw'
  have hm : aeval w Q ∈ S := by
    rw [aeval_eq_sum_range]
    apply sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem (halg _) (pow_mem hwm _)
  linarith only [hw.2, hw', infDist_le_dist_of_mem (x := x) (s := (S : Set F)) hm]

omit h in
open Set in
lemma isPSpanning_of_dense_adjoin {C Ω : Type*} [Field C] [NormedField Ω] [CompleteSpace Ω]
    [Algebra C Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing C p]
    {I : Type*} [Finite I] {x : I → Ω}
    (hd : Dense (adjoin C (range x) : Set Ω)) :
    IsPSpanning p x := by
  have hl : (adjoin C (range x)).toSubfield ≤ pField p (range x) := by
    refine adjoin_le_subfield _ _ ?_ subset_pField
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective c
    beta_reduce
    rw [map_pow]
    exact pow_mem_pField ..
  intro a
  refine closure_minimal ?_ (isClosed_range_pSum p x) (hd a)
  exact fun _ ha ↦ mem_pField_range.mp (hl ha)

section

open Set

variable (k : Type u) [Field k] [Algebra k K]

omit [IsUltrametricDist F] in
/-- There is a perfect subfield containing the image of `k` and all scale
monomials. It realizes every positive radius. -/
public theorem exists_perfect_subfield (p : ℕ) [hp : Fact p.Prime] [PerfectRing k p] [CharP F p] :
    ∃ C : Subfield F, (∀ a, ι (algebraMap k K a) ∈ C) ∧ (∀ d, τ (d, 0) ∈ C) ∧
      PerfectRing C p ∧ AllRadii C := by
  let := Algebra.restrictScalars k K F
  let L := adjoin k (range fun d ↦ τ (d, 0))
  have mem d : τ (d, 0) ∈ L := subset_adjoin _ _ (mem_range_self d)
  refine ⟨L.toSubfield, L.algebraMap_mem, mem, ?_, ⟨fun r hr ↦ ?_⟩⟩
  · have le : L.toSubfield ≤ L.toSubfield.map (frobenius F p) := by
      apply adjoin_le_subfield
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective a
        exact ⟨_, L.algebraMap_mem b, (map_pow _ b p).symm⟩
      · rintro _ ⟨d, rfl⟩
        refine ⟨_, mem (d / p), ?_⟩
        have pne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        simp [frobenius_def, h.monomial_pow, Prod.smul_mk, nsmul_eq_mul, mul_div_cancel₀ _ pne]
    refine ⟨(frobenius L.toSubfield p).injective, fun a ↦ ?_⟩
    obtain ⟨b, hb, he⟩ := le a.property
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  · obtain ⟨d, hd⟩ := h.exists_scale hr
    exact ⟨⟨_, mem d⟩, hd⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [CharP F p]

/-- A p-basis of size `n` and bounded distortion on the base field yields
a p-basis of size `n + 1` generating a dense field over the enlarged constants. -/
public theorem exists_dense_pBasis [Algebra.EssFiniteType k K] [CompleteSpace F]
    {n : ℕ} {x : Fin n → K}
    (hx : IsPBasis p x) (hb : ∃ a, PMonomialBound p x a)
    (C : Subfield F) [PerfectRing C p] (hc : ∀ a, ι (algebraMap k K a) ∈ C)
    (hs : ∀ d, τ (d, 0) ∈ C) :
    ∃ y : Fin (n + 1) → F, IsPBasis p y ∧ Dense (adjoin C (range y) : Set F) := by
  let : NontriviallyNormedField F := {
    non_trivial := ⟨τ (1, 0), by rw [h.norm_monomial]; exact Real.one_lt_exp_iff.mpr zero_lt_one⟩ }
  let D := adjoin k (range x)
  have : Module.Finite D K :=
    Dimension.finite_of_isTranscendenceBasis (hx.isTranscendenceBasis k)
  have : Algebra.IsSeparable D K := hx.spanning.isSeparable_adjoin k
  obtain ⟨a, ha⟩ := Field.exists_primitive_element D K
  let := Algebra.restrictScalars D K F
  let i : K →ₐ[D] F := { ι with commutes' := fun _ ↦ rfl }
  have sep : IsSeparable D (ι a) := (Algebra.IsSeparable.isSeparable D a).map i i.injective
  obtain ⟨ε, hε, recov⟩ := mem_of_separable_of_close sep
  obtain ⟨b, hb'⟩ := h.exists_scale (half_pos hε)
  let w := ι a + τ (b, 0) * z
  let y : Fin (n + 1) → F := Fin.cons w (ι ∘ x)
  suffices hd : Dense (adjoin C (range y) : Set F) from
    ⟨y, (isPSpanning_of_dense_adjoin p hd).isPBasis
      (by simpa using h.succ_le_pRank hx.independent hb), hd⟩

  -- Begin recovering K in the closed subfield S.
  let W := adjoin C (range y)
  let S := W.toSubfield.topologicalClosure
  have closed : IsClosed (S : Set F) := W.toSubfield.isClosed_topologicalClosure
  have le : C ≤ S := fun u hu ↦ subset_closure (W.algebraMap_mem ⟨u, hu⟩)
  have hy j : y j ∈ S := subset_closure (subset_adjoin _ _ (mem_range_self j))
  have hw : w ∈ S := hy 0
  have dl : D.toSubfield ≤ S.comap ι := by
    apply adjoin_le_subfield
    · rintro _ ⟨u, rfl⟩; exact le (hc u)
    · rintro _ ⟨j, rfl⟩
      change ι (x j) ∈ S
      simpa only [y, Fin.cons_succ, Function.comp_apply] using hy j.succ
  have ham : ι a ∈ S := by
    refine recov S closed (fun c ↦ dl c.property) w hw ?_
    unfold w
    rw [add_sub_cancel_left, norm_mul, h.norm_variable, hb', mul_one]
    exact half_lt_self hε
  have kl : D⟮a⟯.toSubfield ≤ S.comap ι := by
    apply adjoin_le_subfield
    · rintro _ ⟨c, rfl⟩; exact dl c.property
    · exact singleton_subset_iff.mpr ham
  rw [ha] at kl
  have hz : z ∈ S := by
    simpa only [w, add_sub_cancel_left, mul_div_cancel_left₀ _ (h.monomial_ne_zero _)] using
      div_mem (sub_mem hw ham) (le (hs b))
  have top : (adjoin K (range τ)).toSubfield ≤ S := by
    apply adjoin_le_subfield
    · rintro _ ⟨u, rfl⟩; exact kl (trivial : u ∈ (⊤ : IntermediateField D K))
    · rintro _ ⟨d, rfl⟩
      rw [h.monomial_eq_scale_mul_pow d]
      exact mul_mem (le (hs _)) (pow_mem hz _)
  exact fun u ↦ closure_minimal top closed (h.dense_adjoin u)

end

end OAI.Analysis.Nonarchimedean.GaussCylinder
