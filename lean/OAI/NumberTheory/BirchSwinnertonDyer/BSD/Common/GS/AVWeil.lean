module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Frobenius on abelian varieties

The output of the classical degree/weight calculation over a finite field
is packaged as AVWeil. We transfer this calculation to realizations,
obtaining the weights, rational characteristic polynomials, mixed traces,
and semisimplicity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial
open scoped ComplexConjugate

namespace BSD.Common.GS

variable {k : Type} [Field k] [Finite k]

abbrev arith (A : GS k) : End A := A.frob

/-- Degree and purity data of a finite-field abelian variety. -/
structure AVWeil (A : GS k) extends AVDegree A where
  ann : ℤ[X]
  monic_ann : ann.Monic
  sep : (ann.map (algebraMap ℤ ℚ)).Separable
  pure : ∀ z : ℂ, aeval z ann = 0 → z * conj z = Nat.card k
  annihilate : aeval A.arith ann = 0
  deg_arith : deg A.arith = (Nat.card k : ℚ) ^ A.dim
  deg_lang : deg A.lang = Nat.card (A.pts k)

namespace AVWeil

lemma sep_comp_linear {P : ℚ[X]} (h : P.Separable) {c : ℚ} (hc : c ≠ 0) :
    (P.comp (C c * X)).Separable := by
  let t := C c * X
  obtain ⟨a,b,e⟩ := h
  refine ⟨a.comp t, b.comp t * C c⁻¹, ?_⟩
  rw [derivative_comp,derivative_C_mul, derivative_X,mul_one, mul_assoc, ← mul_assoc (C _),
    ← map_mul,inv_mul_cancel₀ hc,map_one,one_mul, ← mul_comp,← mul_comp,← add_comp,e,one_comp]

private lemma dvd_vanish {P Q : ℚ[X]} (h : P.Monic) (sep : P.Separable)
    (van : ∀ z : ℂ, aeval z P = 0 → aeval z Q = 0) : P ∣ Q := by
  rw [← Polynomial.map_dvd_map (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective h]
  by_cases e : Q.map (algebraMap ℚ ℂ) = 0
  · rw [e]; exact dvd_zero _
  have ne := (h.map (algebraMap ℚ ℂ)).ne_zero
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots ne
    ((Multiset.le_iff_subset (nodup_roots sep.map)).mpr ?_)
  intro z hz
  rw [mem_roots ne, IsRoot, eval_map_algebraMap] at hz
  rw [mem_roots e, IsRoot, eval_map_algebraMap]
  exact van z hz

variable {A : GS k} (d : AVWeil A)

def annQ : ℚ[X] := d.ann.map (algebraMap ℤ ℚ)

/-- Annihilator of geometric Frobenius. -/
def annGeo : ℚ[X] := d.annQ.comp (C (Nat.card k : ℚ) * X)

lemma sep_annGeo : d.annGeo.Separable :=
  sep_comp_linear d.sep (by exact_mod_cast Nat.card_pos (α := k) |>.ne')

lemma annGeo_roots {z : ℂ} :
    aeval z d.annGeo = 0 ↔ aeval ((Nat.card k : ℂ) * z) d.ann = 0 := by
  rw [annGeo, annQ, aeval_comp, aeval_map_algebraMap, map_mul, aeval_C, map_natCast, aeval_X]

lemma ne_zero : aeval (0:ℂ) d.ann ≠ 0 := fun h =>
  (Nat.cast_ne_zero.mpr Nat.card_pos.ne') ((d.pure _ h).symm.trans (zero_mul _))


lemma annGeo_aeval {R : Type*} [Ring R] [Algebra ℚ R]
    (ρ : End A →+* R) (φ : R) (h : φ * ρ A.arith = 1) :
    aeval φ d.annGeo = 0 := by
  have cp : IsCoprime X d.annQ := by
    rw [irreducible_X.coprime_iff_not_dvd]
    rintro ⟨Q,hQ⟩
    apply d.ne_zero
    rw [← aeval_map_algebraMap ℚ, ← annQ, hQ, map_mul, aeval_X, zero_mul]
  obtain ⟨P,Q,e⟩ := cp
  rw [mul_comm P] at e
  have dvd : d.annQ ∣ d.annGeo.comp P := by
    refine dvd_vanish (d.monic_ann.map _) d.sep (fun z hz => ?_)
    have inv := congrArg (aeval z) e
    rw [map_add,map_mul,map_mul,hz,mul_zero,add_zero,map_one,aeval_X] at inv
    rw [annQ, aeval_map_algebraMap] at hz
    rw [aeval_comp, annGeo_roots, ← d.pure z hz, mul_comm z, mul_assoc, inv, mul_one]
    exact (aeval_algHom_apply Complex.conjAe.toRingHom.toIntAlgHom z _).trans (by rw [hz,map_zero])
  have eq : aeval (ρ A.arith) d.annQ = 0 := by
    rw [annQ, aeval_map_algebraMap]
    exact (aeval_algHom_apply ρ.toIntAlgHom A.arith _).trans (by rw [d.annihilate,map_zero])
  have inv := congrArg (aeval (ρ A.arith)) e
  rw [map_add,map_mul,map_mul,eq,mul_zero,add_zero,map_one,aeval_X] at inv

  obtain ⟨t,ht⟩ := dvd
  rw [left_inv_eq_right_inv h inv, ← aeval_comp, ht, map_mul, eq, zero_mul]

include d in
lemma exists_quasi : ∃ m : ℕ, m ≠ 0 ∧ ∃ b : End A, A.arith * b = m := by
  have ne : d.ann.eval 0 ≠ 0 := fun h => d.ne_zero (by
    rw [← map_zero (algebraMap ℤ ℂ),aeval_algebraMap_apply]
    exact congrArg _ h)
  have iso := isIsogeny_sub_of_annihilator d.annihilate 0 ne
  rw [Int.cast_zero,zero_sub] at iso
  obtain ⟨m,hm,b,-,e⟩ := iso
  refine ⟨m,hm.ne',-b,?_⟩
  change End A at b
  change -A.arith * b = m • (1 : End A) at e
  rwa [neg_mul,neg_mul_eq_mul_neg, nsmul_one] at e

def m : ℕ := d.exists_quasi.choose
def b : End A := d.exists_quasi.choose_spec.2.choose

private lemma aux_charpoly {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (T : Module.End K V) (P : ℚ[X]) {r : ℚ} (hr : r ≠ 0) {D : ℕ}
    (hd : Module.finrank K V = D)
    (h : ((algebraMap ℚ K) r • T).charpoly = P.map (algebraMap ℚ K)) :
    T.charpoly = (C (r^D)⁻¹ * P.comp (C r * X)).map (algebraMap ℚ K) := by
  refine Polynomial.funext fun x => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X,
    ← h, eval_mul, eval_comp, eval_mul, eval_C, eval_C, eval_X, LinearMap.eval_charpoly,
    LinearMap.eval_charpoly]
  let c := algebraMap ℚ K r
  let f := algebraMap K (Module.End K V)
  have e : f (c * x) = c • f x := by rw [Algebra.smul_def, map_mul]
  rw [e, ← smul_sub, LinearMap.det_smul, hd, map_inv₀, map_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hr))]

/-- Common characteristic polynomial of x times geometric Frobenius to the n. -/
def mixedPoly (x : End A) (n : ℕ) : ℚ[X] :=
  C (((d.m : ℚ)^n)^(2*A.dim))⁻¹ * (d.poly (x * d.b^n)).comp (C ((d.m : ℚ)^n) * X)

section Realization

variable [A.IsAV] {p : Nat.Primes} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [Module.Finite ℚ_[p] V] {ρ : End A →+* Module.End ℚ_[p] V} (g : IsRealization ρ)
  {φ : Module.End ℚ_[p] V} (h : φ * ρ A.arith = 1)
include g h

lemma charpoly_mixed (x : End A) (n : ℕ) :
    (ρ x * φ^n).charpoly = (d.mixedPoly x n).map (algebraMap ℚ ℚ_[p]) := by
  have ne : d.m ≠ 0 := d.exists_quasi.choose_spec.1
  have u : A.arith * d.b = d.m := d.exists_quasi.choose_spec.2.choose_spec
  have e : ρ d.b = (d.m : ℚ_[p]) • φ := by
    rw [← one_mul (ρ d.b), ← h, mul_assoc, ← map_mul, u, map_natCast,
      Nat.cast_commute _ φ |>.eq.symm, Algebra.smul_def,map_natCast]
  unfold mixedPoly
  apply aux_charpoly _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr ne)) g.finrank
  rw [← g.charpoly d.toAVDegree, map_mul ρ, map_pow ρ, e, smul_pow, mul_smul_comm,
    map_pow, map_natCast]


lemma charpoly : φ.charpoly = (d.mixedPoly 1 1).map (algebraMap ℚ ℚ_[p]) := by
  simpa only [map_one,one_mul,pow_one] using d.charpoly_mixed g h 1 1

lemma trace_mixed (x : End A) (n : ℕ) :
    LinearMap.trace ℚ_[p] V (ρ x * φ^n) =
      algebraMap ℚ ℚ_[p] (-(d.mixedPoly x n).nextCoeff) := by
  rw [LinearMap.trace_eq_matrix_trace _ (Module.finBasis ℚ_[p] V),
    Matrix.trace_eq_neg_charpoly_nextCoeff,LinearMap.charpoly_toMatrix,
    d.charpoly_mixed g h, nextCoeff_map_eq,map_neg]

lemma eval_one :
    (d.mixedPoly 1 1).eval 1 = Nat.card (A.pts k) / (Nat.card k : ℚ) ^ A.dim := by
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    ← d.deg_lang, ← d.deg_arith]
  apply (algebraMap ℚ ℚ_[p]).injective
  rw [map_mul, ← Polynomial.eval_map_apply, ← d.charpoly g h, map_one, LinearMap.eval_charpoly,
    map_one, ← g.det d.toAVDegree, ← g.det d.toAVDegree, ← map_mul, sub_mul, h,
    one_mul, ← map_one ρ, ← map_sub ρ]
  rfl

include d in
lemma det : LinearMap.det φ = ((Nat.card k : ℚ_[p]) ^ A.dim)⁻¹ := by
  have e := congrArg LinearMap.det h
  rw [map_mul, map_one,g.det d.toAVDegree,d.deg_arith,map_pow,map_natCast] at e
  exact eq_inv_of_mul_eq_one_left e

omit g h in
lemma transfer_root {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
    {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W] (T : Module.End K W)
    {L : Type*} [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (P Q : R[X]) (hP : T.charpoly = P.map (algebraMap R K))
    (hQ : aeval T (Q.map (algebraMap R K)) = 0)
    {x : L} (hx : aeval x P = 0) : aeval x Q = 0 := by
  have eig : Module.End.HasEigenvalue (T.baseChange L) x := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
      hP, IsRoot, eval_map_algebraMap, aeval_map_algebraMap]
    exact hx
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  let q := Q.map (algebraMap R K)
  have zero : aeval (T.baseChange L) (q.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Module.End.baseChangeHom K L W) T q).trans
      ((congrArg _ hQ).trans (map_zero _))
  have e := DFunLike.congr_fun zero v
  rw [Module.End.aeval_apply_of_hasEigenvector hv, LinearMap.zero_apply, eval_map_algebraMap] at e
  rw [← aeval_map_algebraMap K]
  exact (smul_eq_zero.mp e).resolve_right hv.2

omit g [A.IsAV] [Module.Finite ℚ_[p] V] in
lemma aeval_annGeo : aeval φ (d.annGeo.map (algebraMap ℚ ℚ_[p])) = 0 := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ ℚ_[p])
  have : IsScalarTower ℚ ℚ_[p] V := ⟨fun x y z => by rw [Algebra.smul_def,mul_smul]; rfl⟩
  rw [aeval_map_algebraMap]
  exact d.annGeo_aeval ρ φ h

lemma weight {z : ℂ} (hz : aeval z (d.mixedPoly 1 1) = 0) :
    ‖z‖ = (Real.sqrt (Nat.card k))⁻¹ ∧ IsIntegral ℤ ((Nat.card k : ℂ)*z) := by
  let := padicComplex p
  have e := d.annGeo_roots.mp (transfer_root φ _ _ (d.charpoly g h) (d.aeval_annGeo h) hz)
  refine ⟨?_,d.ann,d.monic_ann,e⟩
  have a := d.pure _ e
  rw [Complex.mul_conj'] at a
  have b : ‖(Nat.card k : ℂ) * z‖ ^ 2 = (Nat.card k : ℝ) := by exact_mod_cast a
  rw [norm_mul, Complex.norm_natCast,mul_pow] at b
  have pos : 0 < (Nat.card k : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [inv_pow, Real.sq_sqrt pos.le]
  apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
  rw [b]
  field_simp


end Realization

end AVWeil
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
