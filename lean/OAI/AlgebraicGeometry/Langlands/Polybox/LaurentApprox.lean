module

public import OAI.AlgebraicGeometry.Langlands.Polybox
import OAI.AlgebraicGeometry.Langlands.Berk.Gauss
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Laurent polynomials on a polybox

Laurent polynomials (no poles along the disk coordinates) are dense.
A Gauss inequality bounds their coefficients. We use it to rule out idempotents.
-/

public section

noncomputable section

open OAI.AlgebraicGeometry.Langlands.Affinoid MvPolynomial

namespace OAI.AlgebraicGeometry.Langlands.Polybox

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {ι : Type} [Finite ι] (P : Polybox K ι)


/-- Normalized coordinate. -/
@[expose] def outer (i : ι) : P.A := (P.upper i)⁻¹ • P.X i

@[expose] def inner (i : P.Ann) : P.A := P.lower i • ↑((P.isUnit i i.prop).unit⁻¹)

lemma inner_mul_X (i : P.Ann) : P.inner i * P.X i = algebraMap K _ (P.lower i) := by
  rw [inner, smul_mul_assoc, show _ * P.X _ = 1 from (P.isUnit i i.prop).unit.inv_mul, Algebra.smul_def, mul_one]

lemma generates : Generates (Algebra.ofId K P.A) (Sum.elim P.outer P.inner) := by
  obtain ⟨z,hz,he⟩ := IsDom.rat_generates P.dom P.domain_ne
  have ze : z = P.inner := by
    funext i
    apply (P.isUnit i i.prop).mul_right_cancel
    rw [P.inner_mul_X, X, he]
    simp
  subst z
  have oe : P.outer = fun i => P.incl (TateAlg.X i) := by funext i; simp [outer,X,tX,P.ne]
  rw [oe]
  convert hz.comp (f := Algebra.ofId K _) (x := TateAlg.X)
      ⟨.id _ _, Function.surjective_id,fun _ => rfl, fun _ => rfl⟩ using 1
  ext

@[expose] def mon (d : ι →₀ ℕ) : P.A := aeval P.X (monomial d (1:K))

@[simp] lemma mon_zero : P.mon 0 = 1 := by simp [mon]
@[simp] lemma mon_single (i) : P.mon (.single i 1) = P.X i := by simp [mon, aeval_monomial]

lemma mon_add (d e) : P.mon (d + e) = P.mon d * P.mon e := by
  classical
  simp only [mon, aeval_monomial, map_one, one_mul]
  exact Finsupp.prod_add_index (by simp) (by simp [pow_add])

@[expose] def laurent : Subalgebra K P.A where
  carrier := {a | ∃ (d : ι →₀ ℕ) (p : MvPolynomial ι K),
    IsUnit (P.mon d) ∧ P.mon d * a = aeval P.X p}
  add_mem' := by
    rintro a b ⟨d,p,hu,h⟩ ⟨e,q,hv,g⟩
    refine ⟨d+e, monomial e 1 * p + monomial d 1 * q, P.mon_add d e ▸ hu.mul hv, ?_⟩
    rw [mon_add,map_add,map_mul,map_mul,← h,← g,← mon,← mon]
    ring
  mul_mem' := by
    rintro a b ⟨d,p,hu,h⟩ ⟨e,q,hv,g⟩
    refine ⟨d+e, p*q, P.mon_add d e ▸ hu.mul hv, ?_⟩
    rw [mon_add,map_mul,← h,← g]
    ring
  algebraMap_mem' c := ⟨0, C c, by simp, by simp⟩

lemma dense_laurent : Dense (P.laurent : Set P.A) := by
  apply P.generates.dense_of_subalgebra _ P.laurent.algebraMap_mem
  rintro (i|i)
  · exact ⟨0,C ((P.upper i)⁻¹) * MvPolynomial.X i, by simp,
      by simp [outer, Algebra.smul_def]⟩
  · exact ⟨.single i 1, C (P.lower i), by simpa using P.isUnit i i.prop,
      by rw [mul_comm]; simp [inner_mul_X]⟩

private lemma exists_gauss (c : ι → K) (hc : P.Mem c) :
    ∃ x : Berk P.A, (∀ i, x (P.X i) = ‖c i‖) ∧ ∀ (p : MvPolynomial ι K),
      x (aeval P.X p) = ‖aeval (fun i => c i • (TateAlg.X i : TateAlg ι K)) p‖ := by
  let t i := c i • (TateAlg.X i : TateAlg ι K)
  let z i := (P.upper i)⁻¹ • t i
  have ht (i) : ‖t i‖ = ‖c i‖ := by simp [t, norm_smul]
  have hz (i) : PowerBounded (z i) := PowerBounded.of_norm_le_one (by
    simp only [z, norm_smul, ht, norm_inv]; exact (inv_mul_le_one₀ (P.pos i)).mpr (hc i).2)
  let f := TateAlg.eval K z hz
  have he (i) : f (P.tX i) = t i := by simp [tX, f, z, P.ne]

  have hd : Berk.map f (Berk.gauss ι K) ∈ P.domain := by
    rw [P.domain_iff]
    simpa only [Berk.map_apply,Berk.gauss_apply,he,ht,Mem] using hc
  obtain ⟨x,hx⟩ := P.dom.surj hd
  have hv (a) : x (P.incl a) = ‖f a‖ := by rw [← Berk.map_apply,hx]; rfl
  refine ⟨x,fun i => by rw [X,hv,he,ht], fun p => ?_⟩
  have e1 : P.incl.comp (aeval P.tX) = aeval P.X := by ext; simp [X]
  have e2 : f.comp (aeval P.tX) = aeval t := by ext; simp [he]
  rw [← e1,AlgHom.comp_apply,hv,← AlgHom.comp_apply,e2]

omit [CompleteSpace K] [Finite ι] in
private lemma scale_coeff (c : ι → K) (p : MvPolynomial ι K) (e : ι →₀ ℕ) :
    TateAlg.coeff e (aeval (fun i => c i • TateAlg.X i) p) =
    p.coeff e * e.prod (fun i n => (c i)^n) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | monomial d a =>
    have he : aeval (fun i => c i • TateAlg.X i) (monomial d a) =
        TateAlg.ofPoly (monomial d (a * d.prod (fun i n => (c i)^n))) := by
      rw [aeval_monomial, monomial_eq]
      simp only [Algebra.smul_def,Finsupp.prod,mul_pow, Finset.prod_mul_distrib,
        map_pow,map_prod,map_mul,TateAlg.ofPoly_X,TateAlg.ofPoly_C,mul_assoc]
    rw [he,TateAlg.coeff_ofPoly, coeff_monomial, coeff_monomial]
    split
    · subst_vars; rfl
    · simp

/-- Gauss inequality. -/
lemma exists_gauss_ineq (c : ι → K) (hc : P.Mem c) :
    ∃ x : Berk P.A, (∀ i, x (P.X i) = ‖c i‖) ∧ ∀ (p : MvPolynomial ι K) (e : ι →₀ ℕ),
      ‖p.coeff e‖ * x (P.mon e) ≤ x (aeval P.X p) := by
  obtain ⟨x,hx,h⟩ := P.exists_gauss c hc
  refine ⟨x,hx,fun p e => ?_⟩
  rw [h]
  convert TateAlg.norm_coeff_le _ e using 1
  rw [scale_coeff]
  simp [mon,aeval_monomial,Finsupp.prod,hx]

private lemma eval_le {c : ι → K} (hc : P.Mem c) (x : Berk P.A)
    (hx : ∀ i, x (P.X i) = ‖c i‖)
    (h : ∀ (p : MvPolynomial ι K) (e : ι →₀ ℕ),
      ‖p.coeff e‖ * x (P.mon e) ≤ x (aeval P.X p)) (a : P.A) :
    ‖P.eval c hc a‖ ≤ x a := by
  refine (isClosed_le (continuous _).norm (show Continuous x from
    (x.continuous_val K).norm.congr (fun _ => x.norm_val ..))).closure_subset_iff.mpr ?_ (P.dense_laurent a)
  rintro b ⟨d,p,hu,he⟩
  have hmon (e : ι →₀ ℕ) : x (P.mon e) = ‖P.eval c hc (P.mon e)‖ := by
    simp [mon,aeval_monomial,Finsupp.prod,hx]
  refine le_of_mul_le_mul_left ?_ ((norm_pos_iff.mpr (hu.map (P.eval c hc)).ne_zero))
  rw [← norm_mul,← map_mul, ← hmon, ← map_mul, he]
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  refine NA.sum_le (apply_nonneg _ _) (fun e _ => ?_)
  apply le_trans _ (h p e)
  simp [mon,aeval_monomial,Finsupp.prod,hx]

variable [IsAlgClosed K]

private lemma coeff_lt (a : P.A) (ha : IsIdempotentElem a) (hne : a ≠ 1)
    (b : P.A) (hb : ‖b-a‖ < 1) (p : MvPolynomial ι K) (d)
    (hu : IsUnit (P.mon d)) (he : P.mon d * b = aeval P.X p) :
    ‖p.coeff d‖ < 1 := by
  have hn : ¬IsUnit a := fun h => hne (h.mul_left_cancel (by rw [ha.eq,mul_one]))
  have : ∃ y : P.A →ₐ[K] K, y a = 0 := by
    simpa only [Affinoid.isUnit_iff K a,not_forall,not_not] using hn
  obtain ⟨y,hy⟩ := this
  obtain ⟨x,hx,h⟩ := P.exists_gauss_ineq _ (P.mem y)
  have hne : 0 < x (1-a) := lt_of_lt_of_le (by simp [hy]) (P.eval_le (P.mem y) x hx h _)
  have hz : x a = 0 := (mul_eq_zero.mp (by rw [← map_mul,ha.mul_one_sub_self,map_zero])).resolve_right hne.ne'
  have hv : x b < 1 := by
    nth_rw 1 [←sub_add_cancel b a]
    exact (x.isNonarchimedean K ..).trans_lt (max_lt ((x.le_norm _).trans_lt hb) (by simp [hz]))
  apply lt_of_mul_lt_mul_right _ (apply_nonneg x (P.mon d))
  refine (h p d).trans_lt ?_
  rw [← he,map_mul,mul_comm 1]
  refine mul_lt_mul_of_pos_left hv ?_
  rw [← x.norm_val K]
  exact norm_pos_iff.mpr (hu.map _).ne_zero

lemma idem (a : P.A) (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  classical
  by_contra! hn
  obtain ⟨b, ⟨d,p,hu,he⟩, hb⟩ := P.dense_laurent.exists_dist_lt a zero_lt_one
  have h := P.coeff_lt a ha hn.2 b (by rwa [dist_comm,dist_eq_norm] at hb) p d hu he
  have h' := P.coeff_lt _ ha.one_sub (by simpa using hn.1) (1-b)
    (by rwa [sub_sub_sub_cancel_left, ← dist_eq_norm]) (monomial d 1 - p) d hu
    (by rw [mul_sub,mul_one,map_sub,he]; rfl)
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial, ite_eq_left rfl] at h'
  have := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h' h)
  simp at this

end OAI.AlgebraicGeometry.Langlands.Polybox
