module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.OuterSpike
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.DRConstant
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# B_st as a polynomial ring

The logarithm λ of [p]/p is transcendental over B_cris.
Hence B_st = B_cris[λ] is a polynomial ring.

Proof: an elementary Galois argument reduces this to λ
not being in Frac(B_cris), shown in OuterSpike.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

namespace Affine

/-! If x transforms by translations in R, ambient invariants are
already in R, and x is algebraic over R, then (in characteristic zero)
x is a fraction of elements in R. This is a variant of a trace argument,
using a minimal-degree relation directly. -/

open Polynomial

variable {R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra R L]

omit [IsDomain R] in
private lemma next {f : R[X]} {n : ℕ} (hf : f.natDegree = n+1) (c : R) :
    (taylor c f).coeff n = (n+1 : ℕ) * f.leadingCoeff * c + f.coeff n := by
  have hc : (1+n).choose n = n+1 := by
    rw [← Nat.choose_symm (Nat.le_add_left ..), Nat.add_sub_cancel_right, Nat.choose_one_right,
      Nat.add_comm]
  have hd : (hasseDeriv n f).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le ..).trans (by omega)
  rw [taylor_coeff, eq_X_add_C_of_natDegree_le_one hd, hasseDeriv_coeff, hasseDeriv_coeff,
    hc, leadingCoeff, hf, Nat.add_comm 1 n, zero_add]
  simp

private lemma minimal {x : L} (h : IsAlgebraic R x) :
    ∃ f : R[X], f ≠ 0 ∧ aeval x f = 0 ∧
      ∀ f' : R[X], aeval x f' = 0 → f'.degree = f.degree →
        C f.leadingCoeff * f' = C f'.leadingCoeff * f := by
  let S := {f : R[X] | f ≠ 0 ∧ aeval x f = 0}
  let wf := InvImage.wf (degree (R := R)) wellFounded_lt
  let f := wf.min S h
  obtain ⟨hf,hx⟩ := wf.min_mem S h
  refine ⟨f,hf,hx,fun f' hx' he => ?_⟩
  change f ≠ 0 at hf
  change aeval x f = 0 at hx
  have hl := leadingCoeff_ne_zero.mpr hf
  have hf' : f' ≠ 0 := by rwa [← degree_ne_bot, he, degree_ne_bot]
  have hl' := leadingCoeff_ne_zero.mpr hf'
  rw [← sub_eq_zero]
  by_contra hn
  apply wf.not_lt_min S ⟨hn,by rw [_root_.map_sub, _root_.map_mul,
    _root_.map_mul, hx', hx, mul_zero, mul_zero, sub_self]⟩
  change degree _ < f.degree
  have he' : (C f.leadingCoeff * f').degree = f.degree := by rw [degree_C_mul hl, he]
  rw [← he']
  exact _root_.Polynomial.degree_sub_lt_left (by rw [he', degree_C_mul hl'])
    (mul_ne_zero (C_ne_zero.mpr hl) hf')
    (by rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C, mul_comm])

omit [IsDomain R] in
private lemma move {x : L} {f : R[X]} (hx : aeval x f = 0)
    (σ : R →+* R) (τ : L →+* L)
    (h : ∀ a, algebraMap _ L (σ a) = τ (algebraMap _ L a))
    {c : R} (hc : τ x = x + algebraMap _ _ c) :
    aeval x (taylor c (f.map σ)) = 0 := by
  have he : (algebraMap _ L).comp σ = τ.comp (algebraMap _ L) := RingHom.ext h
  rw [aeval_def, ← eval_map, map_taylor, map_map, he, ← map_map,
    taylor_eval, ← hc, eval_map_apply, eval_map, ← aeval_def, hx, _root_.map_zero]

variable [CharZero R] [FaithfulSMul R L] (G : Type*) [Group G]
  [MulSemiringAction G R] [MulSemiringAction G L] [SMulDistribClass G R L]

lemma fraction {x : L} (h : IsAlgebraic R x)
    (hm : ∀ g : G, ∃ c : R, g • x = x + algebraMap _ _ c)
    (hfix : ∀ y : L, (∀ g : G, g • y = y) → ∃ a : R, algebraMap _ _ a = y) :
    ∃ a b : R, a ≠ 0 ∧ x * algebraMap _ _ a = algebraMap _ _ b := by
  obtain ⟨f,hf,hx,hmin⟩ := minimal h
  have hinj := FaithfulSMul.algebraMap_injective R L
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le'
    (natDegree_pos_of_aeval_root hf hx (fun _ => (map_eq_zero_iff _ hinj).mp))
  let a := f.leadingCoeff
  let b := f.coeff n
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf
  let i := algebraMap R L
  have hia : i a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hinv (g : G) :
      g • ((n+1 : ℕ) * x + i b / i a) = (n+1 : ℕ) * x + i b / i a := by
    let σ := MulSemiringAction.toRingHom _ R g
    let τ := MulSemiringAction.toRingHom _ L g
    have hiσ : Function.Injective σ := MulAction.injective g
    have he (a) : i (σ a) = τ (i a) := algebraMap.smul' g _ _
    obtain ⟨c,hc⟩ := hm g
    change τ x = x + i c at hc
    have heq := hmin _ (move hx σ τ he hc)
      (by rw [degree_taylor, degree_map_eq_of_injective hiσ])
    have hcoef := congrArg (fun P => P.coeff n) heq
    have hn' : (f.map σ).natDegree = n+1 := by rw [natDegree_map_eq_of_injective hiσ, hn]
    rw [coeff_C_mul, coeff_C_mul, next hn', leadingCoeff_taylor,
      leadingCoeff_map_of_injective hiσ, coeff_map] at hcoef
    change a * ((n+1 : ℕ) * σ a * c + σ b) = σ a * b at hcoef
    change τ _ = _
    rw [_root_.map_add, _root_.map_mul, _root_.map_natCast, map_div₀, hc, mul_add, add_assoc]
    congr 1
    have hh := congrArg i hcoef
    simp only [_root_.map_mul, _root_.map_add, _root_.map_natCast, he] at hh
    have ht : τ (i a) ≠ 0 := (_root_.map_ne_zero _).mpr hia
    rw [add_div_eq_mul_add_div _ _ ht, div_eq_div_iff ht hia,
      mul_right_comm _ (i c), mul_comm _ (i a), hh, mul_comm]

  obtain ⟨z,hz⟩ := hfix _ hinv
  change i z = _ at hz
  refine ⟨(n+1 : ℕ) * a, z * a - b, mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) ha, ?_⟩
  change x * i _ = i _
  rw [_root_.map_sub, _root_.map_mul, _root_.map_natCast, _root_.map_mul,
    hz, add_mul, div_mul_cancel₀ _ hia, add_sub_cancel_right,
    ← mul_assoc, mul_comm x]

end Affine

variable (p : Nat.Primes)

theorem BDR.transcendental_lambda : Transcendental (BCris p) (lambda p) := by
  intro h
  obtain ⟨a,b,ha,he⟩ := Affine.fraction (Gp p) h
    (fun g => ⟨kappa p g • BCris.t p, by rw [smul_lambda, algebraMap.smul, BCris.algebraMap_t]⟩)
    (fun _ hy => by
      obtain ⟨z,rfl⟩ := fixed (base p) hy
      change ∃ a : BCris p, algebraMap _ (BDR p) a = algebraMap ℚ_[p] (BDR p) z
      exact ⟨_, (IsScalarTower.algebraMap_apply ℚ_[p] (BCris p) _ z).symm⟩)
  have := zero_of_lambda_mul_cris (BCris.mem p a) (by rw [he]; exact BCris.mem p b)
  exact ha ((map_eq_zero_iff _ (BCris.inj p)).mp this)

namespace BST

open Polynomial

lemma aeval_injective : Function.Injective (aeval (R := BCris p) (lambda p)) := by
  intro f g h
  apply transcendental_iff_injective.mp (BDR.transcendental_lambda p)
  rw [← algebraMap_lambda, aeval_algebraMap_apply, aeval_algebraMap_apply, h]

lemma transcendental_lambda : Transcendental (BCris p) (lambda p) :=
  transcendental_iff_injective.mpr (aeval_injective p)

/-- B_st as a polynomial ring. -/
@[no_expose] def equivPolynomial : BST p ≃ₐ[BCris p] Polynomial (BCris p) :=
  (AlgEquiv.ofBijective _ ⟨aeval_injective p,aeval_surjective p⟩).symm

lemma equivPolynomial_symm (f : Polynomial (BCris p)) :
    (equivPolynomial p).symm f = aeval (lambda p) f := by rfl

lemma aeval_equivPolynomial (x : BST p) :
    aeval (lambda p) (equivPolynomial p x) = x :=
  (equivPolynomial p).symm_apply_apply x

lemma equivPolynomial_lambda : equivPolynomial p (lambda p) = X := by
  apply aeval_injective p
  rw [aeval_equivPolynomial, aeval_X]

lemma equivPolynomial_cris (x : BCris p) : equivPolynomial p (algebraMap _ _ x) = C x :=
  (equivPolynomial p).commutes x

variable {p} {R : Type*} [CommRing R]

/-- Polynomial evaluation on B_st. -/
@[no_expose] def lift (f : BCris p →+* R) (y : R) : BST p →+* R :=
  (eval₂RingHom f y).comp (equivPolynomial p).toAlgHom.toRingHom

lemma lift_apply (f : BCris p →+* R) (y : R) (x : BST p) :
    lift f y x = eval₂ f y (equivPolynomial p x) := by rfl

lemma lift_cris (f : BCris p →+* R) (y : R) (x : BCris p) :
    lift f y (algebraMap _ _ x) = f x := by
  rw [lift_apply, equivPolynomial_cris, eval₂_C]

lemma lift_lambda (f : BCris p →+* R) (y : R) :
    lift f y (lambda p) = y := by rw [lift_apply, equivPolynomial_lambda, eval₂_X]

lemma lift_qp [Algebra ℚ_[p] R] (f : BCris p →+* R)
    (hf : ∀ z : ℚ_[p], f (algebraMap _ _ z) = algebraMap _ _ z) (y : R) (x : ℚ_[p]) :
    lift f y (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (BCris p), lift_cris, hf]

end BST

/-! ### Algebraic constants -/

open Polynomial

private lemma coeff_eq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [IsDomain B] {x z : B} (hx : Transcendental R x) (hz : IsAlgebraic R z)
    {f g : R[X]} (h : aeval x f = z * aeval x g) (n : ℕ) :
    algebraMap _ _ (f.coeff n) = z * algebraMap _ _ (g.coeff n) := by
  let A := Subalgebra.algebraicClosure R B
  let z' : A := ⟨z,(Subalgebra.mem_algebraicClosure R B).mpr hz⟩
  have he : f.map (algebraMap _ A) = C z' * g.map (algebraMap _ A) := by
    apply transcendental_iff_injective.mp (hx.extendScalars A)
    rw [aeval_map_algebraMap, _root_.map_mul, aeval_C, aeval_map_algebraMap]
    exact h
  have hc := congrArg (fun f => f.coeff n) he
  rw [coeff_map, coeff_C_mul, coeff_map] at hc
  exact congrArg Subtype.val hc

namespace BDR

variable {p} {x y : BDR p}

lemma exists_polynomial (hx : x ∈ st p) :
    ∃ f : Polynomial (BCris p), aeval (lambda p) f = x := by
  rw [mem_st, Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

lemma cris_of_algebraic (hx : IsAlgebraic ℚ_[p] x) (h : x ∈ st p) : x ∈ cris p := by
  obtain ⟨f,hf⟩ := exists_polynomial h
  have hh := coeff_eq (transcendental_lambda p)
    (hx.extendScalars (algebraMap ℚ_[p] (BCris p)).injective)
    (f := f) (g := 1) (by rw [hf,_root_.map_one,mul_one]) 0
  rw [coeff_one_zero, _root_.map_one, mul_one] at hh
  exact (mem_cris_iff p x).mpr ⟨_,hh⟩

lemma fraction_cris_of_algebraic (hx : IsAlgebraic ℚ_[p] x)
    (hy : y ≠ 0) (hy' : y ∈ st p) (h : x*y ∈ st p) :
    ∃ z ≠ 0, z ∈ cris p ∧ x*z ∈ cris p := by
  obtain ⟨f,hf⟩ := exists_polynomial h
  obtain ⟨g,rfl⟩ := exists_polynomial hy'
  have hg : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => hy (by rw [he, _root_.map_zero]))
  have hh := coeff_eq (transcendental_lambda p)
    (hx.extendScalars (algebraMap ℚ_[p] (BCris p)).injective) hf g.natDegree
  exact ⟨_,(map_ne_zero_iff _ (BCris.inj p)).mpr hg, BCris.mem p _,
    (mem_cris_iff p _).mpr ⟨_,hh⟩⟩

lemma fraction_acris_of_algebraic (hx : IsAlgebraic ℚ_[p] x)
    (hy : y ≠ 0) (hy' : y ∈ st p) (h : x*y ∈ st p) :
    ∃ z ≠ 0, z ∈ acris p ∧ x*z ∈ acris p := by
  obtain ⟨z,hz,hz',hxz⟩ := fraction_cris_of_algebraic hx hy hy' h
  obtain ⟨m,hm⟩ := (mem_cris _).mp hz'
  obtain ⟨n,hn⟩ := (mem_cris _).mp hxz
  refine ⟨z*t p^(m+n), mul_ne_zero hz (pow_ne_zero _ (t_ne_zero p)), ?_, ?_⟩
  · rw [pow_add, ← mul_assoc]
    exact (acris p).mul_mem hm ((acris p).pow_mem (t_mem_acris p) n)
  · rw [← mul_assoc, add_comm, pow_add, ← mul_assoc]
    exact (acris p).mul_mem hn ((acris p).pow_mem (t_mem_acris p) m)

end BDR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
