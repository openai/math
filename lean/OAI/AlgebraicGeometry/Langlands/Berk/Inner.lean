module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.BoundPoly
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.ArithmeticGeometry.Langlands.NA.Ultra

/-!
# Absolute interior
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open ArithmeticGeometry.Langlands

open Affinoid TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {σ : Type} [Finite σ]

lemma map_mem_inner (f : A →ₐ[K] B) {y : Berk B} (hy : y ∈ inner K B) :
    map f y ∈ inner K A := by
  intro a ha
  simpa using hy (f a) (power_map ha f)

lemma pt_mem_inner (f : A →ₐ[K] K) : pt f ∈ inner K A :=
  fun a _ => ⟨f a, by simp⟩


omit [CompleteSpace K] [Finite σ] in
private lemma mono_lt {z : Berk (TateAlg σ K)} (hz : ∀ i, z (X i) < 1)
    {d : σ →₀ ℕ} (hd : d ≠ 0) {a : K} (ha : ‖a‖ ≤ 1) :
    z (monomial d a) < 1 := by
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ d i := by
    by_contra! h
    exact hd (by ext j; simpa using h j)
  obtain ⟨e,rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
  have he : monomial (Finsupp.single i 1 + e) a = X i ^ 1 * monomial e a := by
    rw [X_pow_eq_monomial, ← ofPoly_monomial, ← ofPoly_monomial, ← ofPoly_monomial,
      ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [he, pow_one, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (apply_nonneg z _) ?_) (hz i)
  exact (z.le_norm _).trans (by simpa)

private lemma approx
    (f : TateAlg σ K →ₐ[K] A) {x : Berk A} (hx : ∀ i, x (f (X i)) < 1)
    (g : TateAlg σ K →ₐ[K] K) (hg : ∀ i, ‖g (X i)‖ < 1)
    (p : TateAlg σ K) (hp : ‖p‖ ≤ 1) :
    ‖algebraMap K _ (g p) - x.val K (f p)‖ < 1 := by
  let F : TateAlg σ K →ₗ[K] x.H K :=
    ((Algebra.ofId K (x.H K)).comp g).toLinearMap - ((x.val K).comp f).toLinearMap
  have hc : Continuous F := (continuous_algebraMap _ _ |>.comp (continuous g)).sub
    ((x.continuous_val K).comp (continuous f))
  change ‖F p‖ < 1
  rw [← dist_zero_right]
  refine (IsUltrametricDist.isClosed_ball 0 1).mem_of_tendsto
    ((hasSum_monomial p).map F hc) (Filter.Eventually.of_forall fun s => ?_)
  rw [Metric.mem_ball, dist_zero_right]
  refine NA.sum_lt zero_lt_one fun d _ => ?_
  change ‖algebraMap K _ (g _) - x.val K (f _)‖ < 1
  by_cases hd : d = 0
  · simp [hd,monomial_zero]
  have h := (p.norm_coeff_le d).trans hp
  apply NA.sub_lt
  · rw [norm_algebraMap']
    exact mono_lt (z := pt g) hg hd h
  · rw [norm_val]
    exact mono_lt (z := map f x) hx hd h

variable [IsAlgClosed K]
open Polynomial hiding X

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma exists_const {L : Type} [NormedField L] [Algebra K L]
    {p : K[X]} (hp : p.Monic) (a : L) (ha : ‖p.eval₂ (algebraMap K L) a‖ < 1) :
    ∃ c : K, ‖a - algebraMap K L c‖ < 1 := by
  by_contra! he
  apply not_le.mpr ha
  rw [(IsAlgClosed.splits p).eq_prod_roots, hp.leadingCoeff, map_one, one_mul]
  induction p.roots using Multiset.induction with
  | empty => simp
  | cons c s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (he c) ih

lemma mem_inner_of_finite
    (f : TateAlg σ K →ₐ[K] A) (hf : f.Finite) {x : Berk A} (hx : ∀ i, x (f (X i)) < 1) :
    x ∈ inner K A := by
  intro a ha
  obtain ⟨p,hp,hb,he⟩ := bound_poly f hf a ha.le
  let g := TateAlg.eval K (fun _ : σ => (0 : K)) (fun _ => .of_norm_le_one (by simp))
  have hg (i) : ‖g (X i)‖ < 1 := by simp [g]
  have hh : ‖(p.map g.toRingHom).eval₂ (algebraMap K _) (x.val K a)‖ < 1 := by
    rw [eval₂_map, ← sub_zero ((p.eval₂ _ (x.val K a))), ← show (x.val K).toRingHom (p.eval₂ f.toRingHom a)
      = 0 by rw [he,map_zero], hom_eval₂, show (x.val K).toRingHom a = x.val K a from rfl,
      eval₂_eq_sum_range, eval₂_eq_sum_range,
      ← Finset.sum_sub_distrib]
    refine NA.sum_lt zero_lt_one fun i _ => ?_
    rw [← sub_mul,norm_mul,norm_pow,norm_val]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (apply_nonneg x _) (ha.le x))) (approx f hx g hg _ (hb i))
  obtain ⟨c,hc⟩ := exists_const (hp.map _) _ hh
  exact ⟨c, by rwa [← x.norm_val K, map_sub, AlgHom.commutes]⟩

lemma mem_inner_of_gen {a : σ → A} (h : Generates (Algebra.ofId K A) a)
    {x : Berk A} (hx : ∀ i, x (a i) < 1) : x ∈ inner K A := by
  obtain ⟨q,qs,-,qa⟩ := h
  exact mem_inner_of_finite q (.of_surjective q qs) (by simpa [qa])


omit [IsAlgClosed K] in
lemma shift_gen
    {a : σ → A} (h : Generates (Algebra.ofId K A) a) (c : σ → K) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Generates (Algebra.ofId K A) (fun i => a i - algebraMap K A (c i)) := by
  let b := fun i => a i - algebraMap K A (c i)
  have hb (i) : PowerBounded (b i) := by
    apply (powerBounded_iff K _).mpr
    intro x
    rw [← x.norm_val K]
    unfold b
    rw [map_sub]
    apply NA.sub_le
    · rw [norm_val]
      exact (h.power i).le x
    · simpa using hc i
  refine ⟨TateAlg.eval K b hb, h.surjective _ (Algebra.ofId _ _) (by ext) ?_,
    (TateAlg.eval K b hb).commutes, TateAlg.eval_X K b hb⟩
  intro i
  refine ⟨X i + algebraMap K _ (c i), .of_norm_le_one (NA.add_le ?_ ?_), by simp [b]⟩
  · simp
  · simpa using hc i

omit [IsAlgClosed K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
private lemma norm_const_le {a : A} (ha : PowerBounded a) {x : Berk A} {c : K}
    (hc : x (a - algebraMap K A c) < 1) : ‖c‖ ≤ 1 := by
  rw [← x.apply_algebraMap K c, ← x.norm_val K, ← sub_sub_cancel a (algebraMap K A c),
    map_sub]
  exact NA.sub_le (by rw [norm_val]; exact ha.le x) (by rw [norm_val]; exact hc.le)


lemma mem_inner_iff {a : σ → A} (h : Generates (Algebra.ofId K A) a)
    (x : Berk A) : x ∈ inner K A ↔ ∀ i, ∃ c : K, x (a i - algebraMap K A c) < 1 := by
  refine ⟨fun hx i => hx _ (h.power i), fun hc => ?_⟩
  choose c hc using hc
  exact mem_inner_of_gen (shift_gen h c (fun i => norm_const_le (h.power i) (hc i))) hc

omit [IsAlgClosed K] in
lemma exists_inner_gen {x : Berk A} (hx : x ∈ inner K A) :
    ∃ (n : ℕ) (a : Fin n → A), Generates (Algebra.ofId K A) a ∧ ∀ i, x (a i) < 1 := by
  obtain ⟨n,a,h⟩ := exists_generates (Algebra.ofId K A)
  choose c hc using fun i => hx _ (h.power i)
  exact ⟨_,_,shift_gen h c (fun i => norm_const_le (h.power i) (hc i)),hc⟩

variable (K A) in
lemma isOpen_inner : IsOpen (inner K A) := by
  obtain ⟨n,a,h⟩ := exists_generates (Algebra.ofId K A)
  have : inner K A = {x | ∀ i, ∃ c : K, x (a i - algebraMap K A c) < 1} :=
    Set.ext (mem_inner_iff h)
  rw [this, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun c => isOpen_lt (Berk.continuous_eval _) continuous_const


lemma map_mem_inner_iff (f : A →ₐ[K] B) (hf : f.Finite) (y : Berk B) :
    map f y ∈ inner K A ↔ y ∈ inner K B := by
  refine ⟨fun hx => ?_, map_mem_inner f⟩
  obtain ⟨n,a,⟨q,qs,-,qa⟩,ha⟩ := exists_inner_gen hx
  exact mem_inner_of_finite (f.comp q) (hf.comp (.of_surjective q qs)) (by simpa [qa] using ha)

lemma mem_inner_gen {f : A →ₐ[K] B} {b : σ → B} (h : Generates f b)
    {y : Berk B} (hy : map f y ∈ inner K A) (hb : ∀ i, y (b i) < 1) : y ∈ inner K B := by
  obtain ⟨n,a,ha,hx⟩ := exists_inner_gen hy
  have hg := h.comp ha
  rw [show f.comp (Algebra.ofId K A) = Algebra.ofId K B by ext] at hg
  refine mem_inner_of_gen hg ?_
  rintro (i|i)
  · exact hx i
  · exact hb i


lemma mem_inner_laurent {f : A →ₐ[K] B} {s t : Finset A} (h : IsDom (laurent s t) f)
    {y : Berk B} (hy : map f y ∈ inner K A) (hy' : map f y ∈ laurentLT s t) :
    y ∈ inner K B := by
  obtain ⟨z,hg,hz⟩ := h.laurent_generates s t
  refine mem_inner_gen hg hy ?_
  rintro (i|i)
  · exact hy'.1 i i.prop
  change y (z i) < 1
  have hi : 1 < y (f i) := hy'.2 i i.prop
  rw [← mul_lt_mul_iff_left₀ (zero_lt_one.trans hi), ← map_mul, hz, map_one, one_mul]
  exact hi

lemma mem_inner_dom {f : A →ₐ[K] B} {U : Set (Berk A)} (h : IsDom U f)
    {y : Berk B} (hy : map f y ∈ inner K A) (hy' : U ∈ nhds (map f y)) :
    y ∈ inner K B := by
  obtain ⟨s,t,hx,hst⟩ := exists_laurent K hy'
  obtain ⟨C,g,hg⟩ := isRegion_laurent K s t
  obtain ⟨l,rfl,-⟩ := h.subdomain hg hst
  obtain ⟨z,hz⟩ := hg.surj (laurentLT_subset s t hx)
  obtain rfl : map l z = y := h.injective hz
  exact map_mem_inner l (mem_inner_laurent hg hy hx)

end OAI.AlgebraicGeometry.Langlands.Berk
