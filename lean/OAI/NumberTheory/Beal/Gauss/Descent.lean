module

public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

/-!
## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Weight-descent code adapted from
`OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Descent.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators

variable {A K E X : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem down [Finite X] (i : K →+* A) (T : X → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (j : K →+* E) (k : E →+* A) (U : X → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨E, inferInstance, NumberField.of_module_finite K _, algebraMap _ _,
    E.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩

public theorem finite_conjugates (a : A) :
    (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  obtain ⟨F,_,_,_,k,U,_,h⟩ := down (algebraMap ℚ A) (fun _ : Unit => a)
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, congrArg σ (congrFun h ()).symm⟩

omit [NumberField K] in
public theorem exists_arch (i : K →+* A) [Fintype X] (T : X → A) : ∃ M, Arch i T M := by
  choose b hb using fun x => ((finite_conjugates (T x)).image (‖·‖)).bddAbove
  exact ⟨fun _ => ∑ x, b x, fun σ => le_trans (Finset.sum_le_sum fun x _ =>
    hb x ⟨_,⟨σ,rfl⟩,rfl⟩) (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))⟩

private theorem expect_infinite (f : InfinitePlace K → ℝ) :
    (𝔼 σ, f (.mk σ)) = ∑ v, (Place.inf v).weight * f v := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

variable [Fintype X]

private theorem arch_le (j : K →+* E) (k : E →+* A) {U : X → E} (hn : U ≠ 0)
    {M} (h : Arch (k.comp j) (k ∘ U) M) :
    Price.arch U ≤ 𝔼 σ, M σ := by
  rw [Price.arch, ← expect_infinite (fun v => Real.log (Price.archEu v U)), ← Emb.expect_comp j]
  refine Finset.expect_le_expect fun τ _ => ?_
  rw [Real.log_le_iff_le_exp (Price.archEu_pos _ hn)]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  refine le_trans ?_ (h σ)
  rw [Price.archEu,finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖σ ((k ∘ U) y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (σ (k (U x))))

private lemma weight_above (i : K →+* E) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

public theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    (i : K →+* A) (L : Layout Plane X) {T : X → A}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
    (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ := by
  classical
  obtain ⟨E,_,_,j,k,U,rfl,rfl⟩ := down i T
  have inj : Function.Injective
      (fun z : (Σ v : V, FinPlace.Above j v) => z.2.val) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hun : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hui (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  obtain ⟨P,hP⟩ := ColdPrice.ProductFormulaAt.query (pf k) L hun hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose w hw using fun v : V => Finite.exists_max (fun w =>
    (P ⟨v,w⟩).price.real L (k ∘ U))
  let q (v : V) : H.Sample (k.comp j) t v :=
    ⟨(P ⟨v,w v⟩).av, (P ⟨v,w v⟩).price,
      fun x => ((P ⟨v,w v⟩).av_map (j x)).trans (by
        change (w v).val.abv (j x) ^ t = _
        rw [← FinPlace.abv_comap, (w v).property]),
      (P ⟨v,w v⟩).upper⟩
  let p v : H.Sample (k.comp j) t v :=
    if hv : v ∈ V then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf _) ht v).some
  refine ⟨p, le_trans ?_ (mul_le_mul_of_nonneg_left (arch_le _ _ hun h) ht.le)⟩
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
  rw [← mul_neg, neg_sub, ← weight_above j v, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end OAI.NumberTheory.Beal.Gauss
