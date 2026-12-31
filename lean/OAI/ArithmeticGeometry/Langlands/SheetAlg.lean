module

public import OAI.ArithmeticGeometry.Langlands.AinfMixedCompleteness
public import OAI.ArithmeticGeometry.Langlands.OrderFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nakayama

/-!
# Splitting into local factors

A semilocal ring adically complete along an ideal whose quotient has
dimension zero admits idempotents isolating individual maximal ideals.
Applies to the global Ainf order by mixed completeness and freeness.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands

section complete
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [Fintype ι]

private theorem congr_map {N : Type*} [AddCommGroup N] [Module R N]
    {I : Ideal R} {x y : M} (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) (f : M →ₗ[R] N) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] := by
  refine (h.map f).mono ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

theorem isAdicComplete_of_basis (b : Module.Basis ι R M)
    (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete I M where
  haus' x hx := by
    have h (i : ι) : b.coord i x = 0 :=
      IsHausdorff.haus (I := I) inferInstance _ (fun n ↦ by
        simpa using congr_map (hx n) (b.coord i))
    apply b.repr.injective
    ext i
    rw [map_zero]
    exact h i
  prec' x hx := by
    have h (i : ι) : ∃ y, ∀ n : ℕ,
        b.coord i (x n) ≡ y [SMOD I^n • (⊤ : Submodule R R)] :=
      IsPrecomplete.prec inferInstance (fun h ↦ congr_map (hx h) _)
    choose y hy using h
    refine ⟨∑ i, y i • b i, fun n ↦ ?_⟩
    rw [← b.sum_repr (x n)]
    exact SModEq.sum (fun i _ ↦ congr_map (hy i n) (LinearMap.toSpanSingleton R M (b i)))

end complete

section Idem
open Polynomial
variable {R : Type*} [CommRing R]

private theorem lift_idem (I : Ideal R) [HenselianRing R I] (a : R) (h : a*(a-1) ∈ I) :
    ∃ e, IsIdempotentElem e ∧ e-a ∈ I := by
  let f : R[X] := X * (X - 1)
  have hm : f.Monic := monic_X.mul (by simpa using monic_X_sub_C (1 : R))
  have hf : f.eval a ∈ I := by simpa [f] using h
  have hd : f.derivative.eval a = (a-1)+a := by simp [f]
  have hsq : f.derivative.eval a * f.derivative.eval a - 1 ∈ I := by
    rw [hd]
    convert Ideal.mul_mem_left I 4 h using 1
    ring_nf
  have hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I (f.derivative.eval a), ?_⟩
    rwa [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
  obtain ⟨e,he,he'⟩ := HenselianRing.is_henselian f hm a hf hu
  refine ⟨e, ?_, he'⟩
  simpa [IsRoot, f, mul_sub, sub_eq_zero, IsIdempotentElem] using he

private theorem isolated_idem (I : Ideal R) [IsAdicComplete I R]
    [Finite (MaximalSpectrum R)]
    (dim : ∀ J : Ideal R, I ≤ J → J.IsPrime → J.IsMaximal)
    (P : Ideal R) [P.IsMaximal] :
    ∃ e, IsIdempotentElem e ∧ ∀ J : Ideal R, J.IsMaximal → (e ∉ J ↔ J = P) := by
  classical
  let crt := Ideal.quotientInfRingEquivPiQuotient
    (MaximalSpectrum.asIdeal (R := R))
    (fun _ _ h ↦ Ideal.isCoprime_of_isMaximal (fun h' ↦ h (MaximalSpectrum.ext h')))
  obtain ⟨x,hx⟩ := crt.surjective (fun j ↦ if j.asIdeal = P then 1 else 0)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha (J : Ideal R) (hJ : J.IsMaximal) :
      Ideal.Quotient.mk J a = if J = P then 1 else 0 :=
    congrFun hx ⟨J,hJ⟩
  have hr : a-a^2 ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      ha J (dim J hJ.1 hJ.2)]
    split <;> simp
  obtain ⟨n,hn⟩ := hr
  let b := 1 - (1 - a^(n+1))^(n+1)
  have hb : IsIdempotentElem (Ideal.Quotient.mk I b) := by
    simp only [b, map_sub, map_one, map_pow]
    apply isIdempotentElem_one_sub_one_sub_pow_pow
    rw [← map_pow, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
    exact Ideal.mul_mem_right _ _ hn
  have hb' : b*(b-1) ∈ I := by
    rw [mul_sub, mul_one, ← Ideal.Quotient.eq, map_mul]
    exact hb
  obtain ⟨e,he,h⟩ := lift_idem I b hb'
  refine ⟨e, he, fun J hJ ↦ ?_⟩
  have hj : Ideal.jacobson ⊥ ≤ J := sInf_le (show ⊥ ≤ J ∧ J.IsMaximal from ⟨bot_le,hJ⟩)
  have hh : Ideal.Quotient.mk J e = Ideal.Quotient.mk J b :=
    Ideal.Quotient.eq.mpr (hj (HenselianRing.jac (I := I) h))
  rw [← Ideal.Quotient.eq_zero_iff_mem, hh]
  simp only [b, map_sub, map_one, map_pow, ha J hJ]
  split <;> simp [*]

end Idem

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p

theorem box_mem_maximal (a : A) :
    a ∈ IsLocalRing.maximalIdeal A ↔ ‖WittVector.constantCoeff a‖ < 1 := by
  change ¬IsUnit a ↔ _
  rw [box_isUnit_iff, unitBall.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right (WittVector.constantCoeff a).property)).symm

theorem boxRect_radical_ge :
    IsLocalRing.maximalIdeal A ≤ (boxRect p 1 1).radical := by
  intro a ha
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (pRad_pos p 1) ((box_mem_maximal p a).mp ha)
  refine ⟨n,?_⟩
  rw [mem_boxRect_one_iff p zero_le_one, map_pow, norm_pow_eq, Rat.cast_one]
  exact hn.le

variable (K : Type) [Field K] [NumberField K]
local notation "T" => AinfOrder p K

instance : IsAdicComplete (boxRect p 1 1) T :=
  isAdicComplete_of_basis (Module.finBasis A T) _

theorem order_isolated (P : Ideal T) [P.IsMaximal] :
    ∃ e, IsIdempotentElem e ∧ ∀ J : Ideal T, J.IsMaximal → (e ∉ J ↔ J = P) := by
  let I := (boxRect p 1 1).map (algebraMap A T)
  have : IsAdicComplete I T := (IsAdicComplete.map_algebraMap_iff _ _).mpr inferInstance
  apply isolated_idem I
  intro J h hJ
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
  let Q := J.comap (algebraMap A T)
  have hQ : Q.IsPrime := inferInstance
  have hle : IsLocalRing.maximalIdeal A ≤ Q := by
    rw [← hQ.radical]
    exact le_trans (boxRect_radical_ge p) (Ideal.radical_mono
      (Ideal.map_le_iff_le_comap.mp h))
  have he := Ideal.IsMaximal.eq_of_le inferInstance hQ.ne_top hle
  exact show Q.IsMaximal from he ▸ inferInstance

end OAI.ArithmeticGeometry.Langlands

/-!
# The monogenic Eisenstein criterion

For a finite torsionfree local algebra over Ainf, given a parameter whose e-th
power is associated to p, assume the reduction modulo the base maximal ideal
and this parameter is generated by constants. Then there is a monic Eisenstein
presentation.

This uses Nakayama to lift spanning. Independence is more elementary: an
element of Ainf divisible by the parameter lies over (p); thus coefficients
of a low-degree relation are multiples of p by successive cancellation.
Iterate using p-torsionfreeness and separatedness.
-/

namespace OAI.ArithmeticGeometry.Langlands

open Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {B : Type} [CommRing B] [Algebra (AinfC p) B]

structure EisensteinSetup (p : ℕ) [Fact p.Prime]
    {B : Type} [CommRing B] [Algebra (AinfC p) B] (x : B) (e : ℕ) : Prop where
  pos : 0 < e
  reg : IsRegular (p : B)
  inj : Function.Injective (algebraMap (AinfC p) B)
  power : Associated (p : B) (x ^ e)
  span_mod (b : B) : ∃ a : AinfC p, ∃ c : B,
    b - (algebraMap _ _ a + x * c) ∈ (IsLocalRing.maximalIdeal (AinfC p)).map (algebraMap _ _)

namespace EisensteinSetup

variable {x : B} {e : ℕ} (h : EisensteinSetup p x e)

include h

local notation "m" => IsLocalRing.maximalIdeal A

private theorem approx (n : ℕ) (b : B) :
    ∃ P : A[X], P.degree < n ∧ ∃ c : B,
      b - (aeval x P + x ^ n * c) ∈ (m).map (algebraMap _ _) := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp, b, by simp⟩
  | succ n ih =>
    obtain ⟨a,c,hc⟩ := h.span_mod b
    obtain ⟨P,hP,d,hd⟩ := ih c
    refine ⟨C a + X * P, ?_, d, ?_⟩
    · compute_degree!
      constructor
      · omega
      rw [Nat.cast_add, Nat.cast_one, add_comm 1]
      exact WithBot.add_lt_add_right (by simp) hP
    · rw [map_add, aeval_C, map_mul, aeval_X, pow_succ]
      convert Ideal.add_mem _ hc (Ideal.mul_mem_left _ x hd) using 1
      ring_nf

variable [Module.Finite (AinfC p) B]

theorem represent (b : B) : ∃ P : A[X], P.degree < e ∧ aeval x P = b := by
  let N := (degreeLT A e).map (aeval x).toLinearMap
  have hN : ⊤ ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (I := m) (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]) ?_
    intro b _
    obtain ⟨P,hP,c,hc⟩ := h.approx e b
    rw [Submodule.mem_sup, Ideal.smul_top_eq_map]
    refine ⟨aeval x P, ⟨P, mem_degreeLT.mpr hP, rfl⟩, b - aeval x P, ?_, by abel⟩
    have hp : (p : B) ∈ (m).map (algebraMap A B) := by
      rw [← map_natCast (algebraMap A B)]
      exact Ideal.mem_map_of_mem _ (show (p : A) ∈ m from (boxP_prime p).not_isUnit)
    have hxe := Ideal.mem_of_dvd _ h.power.dvd hp
    change _ ∈ (m).map _
    rw [← sub_add_sub_cancel _ (aeval x P + x^e*c), add_sub_cancel_left]
    exact Ideal.add_mem _ hc (Ideal.mul_mem_right _ _ hxe)
  obtain ⟨P,hP,hPb⟩ := hN (show b ∈ (⊤ : Submodule A B) from trivial)
  exact ⟨P,mem_degreeLT.mp hP,hPb⟩

theorem dvd_const {a : A} (ha : x ∣ algebraMap _ _ a) : (p : A) ∣ a := by
  let P : Ideal A := Ideal.span {(p : A)}
  have : P.IsPrime := (Ideal.span_singleton_prime (boxP_ne_zero p)).mpr (boxP_prime p)
  have hker : Ideal.comap (algebraMap A B) ⊥ ≤ P := by
    intro t ht
    have : t = 0 := h.inj (by rw [map_zero]; exact ht)
    exact this ▸ Ideal.zero_mem P
  obtain ⟨Q,-,hQ,hQP⟩ := P.exists_ideal_over_prime_of_isIntegral _ hker
  have hp : (p : B) ∈ Q := by
    rw [← map_natCast (algebraMap A B), ← Ideal.mem_under, hQP]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  have hx := hQ.mem_of_pow_mem e (Ideal.mem_of_dvd _ h.power.dvd hp)
  apply Ideal.mem_span_singleton.mp
  change a ∈ P
  rw [← hQP, Ideal.mem_comap]
  exact Ideal.mem_of_dvd _ ha hx

omit [Module.Finite (AinfC p) B] in
theorem dvd_p : x ∣ (p : B) :=
  (dvd_pow_self _ h.pos.ne').trans h.power.symm.dvd

omit [Module.Finite (AinfC p) B] in
theorem regular : IsRegular x := by
  obtain ⟨b,hb⟩ := h.dvd_p
  have : IsRegular (x*b) := hb ▸ h.reg
  exact (isRegular_mul_iff.mp this).1

omit h [Module.Finite (AinfC p) B] in
private theorem split (P : A[X]) :
    algebraMap A B (P.coeff 0) = aeval x P - aeval x P.divX * x := by
  have he := congrArg (aeval x) (divX_mul_X_add P)
  rw [map_add, map_mul, aeval_X, aeval_C] at he
  rw [← he, add_sub_cancel_left]

theorem dvd_coeff (P : A[X]) {i : ℕ} (hi : i < e)
    (hP : x^(i+1) ∣ aeval x P) : (p : A) ∣ P.coeff i := by
  suffices step : ∀ (i : ℕ) (P : A[X]), x^(i+1) ∣ aeval x P → (p : A) ∣ P.coeff 0 by
    induction i generalizing P with
    | zero => exact step _ _ hP
    | succ i ih =>
      have h0 : x^(i+1+1) ∣ algebraMap A B (P.coeff 0) := by
        refine (pow_dvd_pow x hi).trans (h.power.symm.dvd.trans ?_)
        rw [← map_natCast (algebraMap A B)]
        exact map_dvd _ (step _ _ hP)
      rw [split (x := x), dvd_sub_right hP] at h0
      rw [← coeff_divX]
      apply ih _ (by omega)
      obtain ⟨b,hb⟩ := h0
      refine ⟨b,h.regular.2 ?_⟩
      beta_reduce
      rw [hb, pow_succ x (i+1), mul_right_comm]
  intro i P hP
  apply h.dvd_const
  rw [split (x := x)]
  exact dvd_sub ((dvd_pow_self _ (by omega)).trans hP) (dvd_mul_left ..)

theorem low_ker (P : A[X]) (hdeg : P.degree < e) (hP : aeval x P = 0) : P = 0 := by
  ext1 i
  rw [coeff_zero]
  apply box_p_sep
  intro n
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hdiv : C (p : A) ∣ P := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      rcases lt_or_ge j e with hj | hj
      · exact h.dvd_coeff _ hj (hP ▸ dvd_zero _)
      · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast hj))]
        exact dvd_zero _
    obtain ⟨Q,rfl⟩ := hdiv
    rw [degree_C_mul (boxP_ne_zero p)] at hdeg
    rw [map_mul, aeval_C, map_natCast, ← mul_zero (p : B)] at hP
    rw [coeff_C_mul, pow_succ']
    exact mul_dvd_mul_left _ (ih Q hdeg (h.reg.1 hP))

theorem unit_const (P : A[X]) (hP : IsUnit (aeval x P)) : IsUnit (P.eval 0) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hP
  obtain ⟨Q,-,rfl⟩ := h.represent b
  have hd := h.dvd_coeff (P*Q-1) h.pos (by simp [hb])
  have hcoef : (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by simp [coeff_mul]
  rw [coeff_sub, hcoef, coeff_one_zero] at hd
  have hm := Ideal.mem_of_dvd m hd (show (p : A) ∈ m from (boxP_prime p).not_isUnit)
  by_contra hne
  rw [← coeff_zero_eq_eval_zero] at hne
  have hm' := Ideal.mul_mem_right (Q.coeff 0) m (show P.coeff 0 ∈ m from hne)
  have : (1 : A) ∈ m := by simpa using Ideal.sub_mem m hm' hm
  exact (show ¬ IsUnit (1 : A) from this) isUnit_one

theorem presentation :
    ∃ E : A[X], E.Monic ∧ E.natDegree = e ∧
      (∃ U : A[X], IsUnit (U.eval 0) ∧ E = X^e + (p : A[X]) * U) ∧
      ∀ P : A[X], aeval x P = 0 ↔ E ∣ P := by
  obtain ⟨u,hu⟩ := h.power
  obtain ⟨U,hU,hU'⟩ := h.represent (-(u : B))
  let E := (X : A[X])^e + C (p : A) * U
  have hd : (C (p : A) * U).degree < (X^e : A[X]).degree := by
    rwa [degree_C_mul (boxP_ne_zero p), degree_X_pow]
  have hm : E.Monic := (monic_X_pow e).add_of_left hd
  have he : E.degree = e := (degree_add_eq_left_of_degree_lt hd).trans (degree_X_pow e)
  have hroot : aeval x E = 0 := by
    unfold E
    rw [map_add, map_pow, map_mul, aeval_X, aeval_C,
      map_natCast, hU', mul_neg, hu, add_neg_cancel]
  refine ⟨E,hm,natDegree_eq_of_degree_eq_some he,⟨U,
    h.unit_const U (hU'.symm ▸ u.isUnit.neg), by unfold E; rw [map_natCast]⟩,fun P ↦ ?_⟩
  constructor
  · intro hP
    rw [← modByMonic_eq_zero_iff_dvd hm]
    apply h.low_ker
    · rw [← he]; exact degree_modByMonic_lt _ hm
    · rwa [aeval_modByMonic_eq_self_of_root hroot]
  · rintro ⟨Q,rfl⟩
    rw [map_mul,hroot,zero_mul]

end EisensteinSetup
end OAI.ArithmeticGeometry.Langlands
