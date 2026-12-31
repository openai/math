module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Solver
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-!
# Lifting in integral algebras over strictly Henselian rings
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open Polynomial IsLocalRing Filter

variable {R B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]

local notation "mB" => Ideal.map (algebraMap R B) (maximalIdeal R)

lemma lift_zero [StrictLocal R] [Algebra.IsIntegral R B] (p : B[X]) (u : B)
    (h0 : p.coeff 0 ∈ mB)
    (h1 : p.coeff 1 * u - 1 ∈ mB) :
    ∃ x ∈ mB, p.eval x = 0 := by
  classical
  -- Choose a finite subalgebra witnessing the assumptions
  let A (s : Finset B) := Algebra.adjoin R (s : Set B)
  have inc (b : B) : ∀ᶠ s in atTop, b ∈ A s :=
    (eventually_ge_atTop ({b} : Finset B)).mono fun s hs =>
      Algebra.subset_adjoin (hs (Finset.mem_singleton_self b))
  have small (b : B) (hb : b ∈ mB) : ∀ᶠ s in atTop, b ∈ maximalIdeal R • (A s).toSubmodule :=
    Small.eventually (fun b _ => inc b) (Small.map_iff.mp hb)
  have coeff : ∀ᶠ s in atTop, ∀ b ∈ p.coeffs, b ∈ A s :=
    (eventually_all_finset _).mpr fun b _ => inc b
  obtain ⟨s, ⟨hs0, hs1⟩, hsu, hsc⟩ :=
    (((small _ h0).and (small _ h1)).and ((inc u).and coeff)).exists
  have fg : (A s).toSubmodule.FG :=
    fg_adjoin_of_finite (Finset.finite_toSet s) fun _ _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨n, d, hd⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  have hdi (i) : d i ∈ A s :=
    show d i ∈ (A s).toSubmodule from hd ▸ Submodule.subset_span ⟨i, rfl⟩
  have hcoeff (n) : p.coeff n ∈ A s := by
    by_cases hc : p.coeff n = 0
    · exact hc.symm ▸ zero_mem _
    · exact hsc _ (coeff_mem_coeffs hc)
  obtain ⟨x, hx, hx'⟩ := solve_poly p d (fun i => u * d i) _ hd.symm hs0
    (fun i => by
      rw [← mul_assoc, ← sub_one_mul]
      exact Small.mul hs1 (fun z hz => (A s).mul_mem hz (hdi i)))
    (fun n _ k => (A s).mul_mem (hcoeff n) (prod_mem fun i _ => mul_mem hsu (hdi _)))
  exact ⟨_, Small.map_iff.mpr (sum_mem fun i _ =>
    Submodule.smul_mem_smul (hx i) Submodule.mem_top), hx'⟩

public lemma lift_integral [StrictLocal R] [Algebra.IsIntegral R B]
    (p : B[X]) (a u : B)
    (h0 : p.eval a ∈ mB)
    (h1 : p.derivative.eval a * u - 1 ∈ mB) :
    ∃ x : B, x - a ∈ mB ∧ p.eval x = 0 := by
  obtain ⟨x, hx, hx'⟩ := lift_zero (R := R) (taylor a p) u
    (by rwa [taylor_coeff_zero]) (by rwa [taylor_coeff_one])
  exact ⟨x + a, by rwa [add_sub_cancel_right], by rwa [← taylor_eval]⟩

public lemma lift_idempotent [StrictLocal R] [Algebra.IsIntegral R B]
    (a : B) (ha : a * a - a ∈ mB) :
    ∃ x : B, x - a ∈ mB ∧ IsIdempotentElem x := by
  have hu : (a + a - 1) * (a + a - 1) - 1 ∈ mB := by
    rw [show (a + a - 1) * (a + a - 1) - 1 = 4 * (a * a - a) by ring]
    exact Ideal.mul_mem_left _ _ ha
  obtain ⟨x, hx, hx'⟩ := lift_integral (R := R) (X * X - X) a (a + a - 1)
    (by simpa using ha) (by simpa [derivative_mul] using hu)
  exact ⟨x, hx, by simpa [sub_eq_zero, IsIdempotentElem] using hx'⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

/-!
## Integral local extensions of strictly Henselian rings are strictly Henselian
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open Polynomial IsLocalRing

lemma sep_ext (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosed k]
    [Algebra.IsIntegral k K] : IsSepClosed K := by
  let L := SeparableClosure K
  let : Algebra k L := Algebra.compHom L (algebraMap k K)
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral k L := Algebra.IsIntegral.trans K
  have := IsPurelyInseparable.tower_top k K L
  apply IsSepClosed.of_exists_root
  intro p _ hp hs
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero (algebraMap K L) p
    (degree_pos_of_irreducible hp).ne' hs
  obtain ⟨x, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K L x
  exact ⟨x, (algebraMap K L).injective (by rwa [map_zero, ← eval₂_at_apply])⟩

lemma newton {B : Type} [CommRing B] [IsLocalRing B] (I : Ideal B) (p : B[X])
    (n : ℕ) (a : B) (hn : (p.eval a)^(n+1) ∈ I) (ha : p.eval a ∈ maximalIdeal B)
    (hu : IsUnit (p.derivative.eval a)) :
    ∃ b, residue B b = residue B a ∧ p.eval b ∈ I ∧ IsUnit (p.derivative.eval b) := by
  induction n generalizing a with
  | zero => exact ⟨a, rfl, by simpa using hn, hu⟩
  | succ n ih =>
    obtain ⟨u, he⟩ := isUnit_iff_exists_inv.mp hu
    let c := a + -(u * p.eval a)
    have hc : residue B c = residue B a := by
      simp [c, (residue_eq_zero_iff _).mpr ha]
    have hv : p.eval a ^ 2 ∣ p.eval c := by
      obtain ⟨d, hd⟩ := exists_mul_sq_add_linear_part_eq_eval_add p a (-(u * p.eval a))
      refine ⟨d * u^2, ?_⟩
      unfold c
      rw [← hd, mul_neg, ← mul_assoc, he]
      ring
    have hm : p.eval c ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, ← eval₂_at_apply, hc, eval₂_at_apply, residue_eq_zero_iff]
      exact ha
    have hu' : IsUnit (p.derivative.eval c) := by
      rwa [← isUnit_map_iff (residue B), ← eval₂_at_apply, hc, eval₂_at_apply, isUnit_map_iff]
    rw [← hc]
    refine ih c (I.mem_of_dvd ?_ hn) hm hu'
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd hv _)
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)

variable {R B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
variable [Algebra.IsIntegral R B]
local notation "mB" => Ideal.map (algebraMap R B) (maximalIdeal R)

/-- Maximal ideals in an integral extension of a local ring. -/
public lemma max_iff (I : Ideal B) [I.IsPrime] : I.IsMaximal ↔ mB ≤ I := by
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    exact (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) I)).ge
  · intro h
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R)
    change (I.comap (algebraMap R B)).IsMaximal
    rw [← (maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.ne_top inferInstance) h]
    infer_instance

variable [IsLocalRing B]

public lemma radical_eq : Ideal.radical mB = maximalIdeal B := by
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ?_) (le_sInf ?_)
  · exact ⟨(max_iff _).mp inferInstance, inferInstance⟩
  · rintro I ⟨h, hI⟩
    exact (eq_maximalIdeal ((max_iff _).mpr h)).ge

include R

lemma sep_integral [StrictLocal R] : IsSepClosed (ResidueField B) := by
  have : IsLocalHom (algebraMap R B) := ⟨fun a => by
    contrapose
    exact fun h => Ideal.map_le_iff_le_comap.mp
      ((max_iff (R := R) (maximalIdeal B)).mp inferInstance) h⟩
  have : Algebra.IsIntegral R (ResidueField B) :=
    Algebra.IsIntegral.of_surjective (IsScalarTower.toAlgHom R B _) residue_surjective
  have : Algebra.IsIntegral (ResidueField R) (ResidueField B) :=
    Algebra.IsIntegral.tower_top R
  have := sep R
  exact sep_ext (ResidueField R) _

variable (R B) in
public lemma integral [StrictLocal R] : StrictLocal B where
  sep := sep_integral (R := R)
  hensel := {
    is_henselian p _ a ha hu := by
      obtain ⟨n, hn⟩ : p.eval a ∈ Ideal.radical mB := by rwa [radical_eq]
      obtain ⟨b, hb, hb', hv⟩ := newton mB p n a
        (by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn) ha hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hv
      obtain ⟨x, hx, hx'⟩ := lift_integral p b u hb' (by rw [hu, sub_self]; exact zero_mem _)
      refine ⟨x, hx', ?_⟩
      rw [← residue_eq_zero_iff, map_sub, ← hb, ← map_sub, residue_eq_zero_iff]
      exact (max_iff _).mp inferInstance hx }

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

/-!
## Clopens in integral extensions
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open IsLocalRing PrimeSpectrum

variable (R : Type) {B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B]

local notation "I" => Ideal.map (algebraMap R B) (maximalIdeal R)
local notation "π" => Ideal.Quotient.mk I

lemma range_closed (x : PrimeSpectrum B) :
    x ∈ Set.range (comap π) ↔ x.asIdeal.IsMaximal := by
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    mem_zeroLocus, max_iff (R := R)]
  exact Iff.rfl

lemma clopen (s : B) :
    IsClopen (basicOpen (π s) : Set (PrimeSpectrum (B ⧸ I))) := by
  refine ⟨isClosed_of_stableUnderSpecialization_of_isConstructible ?_
    isConstructible_basicOpen, (basicOpen _).isOpen⟩
  intro x y hxy hx
  have : x = y := by
    apply comap_injective_of_surjective π Ideal.Quotient.mk_surjective
    have hmax := (range_closed R (comap π x)).mp ⟨_, rfl⟩
    apply PrimeSpectrum.ext
    exact hmax.eq_of_le (comap π y).isPrime.ne_top
      (Ideal.comap_mono ((le_iff_specializes _ _).mpr hxy))
  rwa [← this]

variable [StrictLocal R]

include R

lemma clopen_lift (s : B) :
    ∃ e : B, IsIdempotentElem e ∧
      ∀ P : Ideal B, P.IsMaximal → (s ∈ P ↔ e ∈ P) := by
  obtain ⟨a, ha, ha'⟩ := exists_idempotent_basicOpen_eq_of_isClopen (clopen R s)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨e, he, he'⟩ := lift_idempotent (R := R) a
    (Ideal.Quotient.eq.mp (by rw [map_mul]; exact ha))
  rw [← Ideal.Quotient.eq.mpr he] at ha'
  refine ⟨e, he', fun P hP => ?_⟩
  obtain ⟨x, hx⟩ := (range_closed R ⟨P, inferInstance⟩).mpr hP
  rw [← show (comap π x).asIdeal = P by rw [hx]]
  change π s ∈ x.asIdeal ↔ π e ∈ x.asIdeal
  rw [← not_iff_not, ← mem_basicOpen, ← mem_basicOpen]
  exact Set.ext_iff.mp ha' x

/-- Principal clopen cutting out the given basic open on maximal ideals. -/
public lemma clopen_cut (s : B) :
    ∃ e : B, IsIdempotentElem e ∧ s ∣ e ∧
      ∀ P : Ideal B, P.IsMaximal → (s ∈ P ↔ e ∈ P) := by
  obtain ⟨e, he, h⟩ := clopen_lift R s
  suffices hc : IsCoprime s (1 - e) from
    ⟨e, he, hc.dvd_of_dvd_mul_left (by rw [he.one_sub_mul_self]; exact dvd_zero _), h⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at hle
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa using add_mem hle.2 ((h P hP).mp hle.1)))

variable (B) in
public lemma domain_local [IsDomain B] : IsLocalRing B := by
  apply of_unique_max_ideal
  obtain ⟨P, hP⟩ := Ideal.exists_maximal B
  refine ⟨P, hP, fun Q hQ => hQ.eq_of_le hP.ne_top ?_⟩
  intro s hs
  obtain ⟨e, he, -, h⟩ := clopen_cut R s
  rw [h P hP]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl|rfl
  · exact zero_mem _
  · exact (hQ.ne_top ((Ideal.eq_top_iff_one _).mpr ((h Q hQ).mp hs))).elim

variable (P : Ideal B) [P.IsMaximal] (S : Type) [CommRing S] [Algebra B S]
include P

public lemma loc_surj [IsLocalization.AtPrime S P] :
    Function.Surjective (algebraMap B S) := by
  intro z
  obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj P.primeCompl z
  change z * algebraMap B S s = algebraMap B S b at h
  obtain ⟨e, he, ⟨t, het⟩, heP⟩ := clopen_cut R (s : B)
  have he' : e ∉ P := mt (heP P inferInstance).mpr s.property
  have hu := IsLocalization.map_units S (⟨e, he'⟩ : P.primeCompl)
  have he1 : algebraMap B S e = 1 := hu.mul_left_cancel
    (show algebraMap B S e * _ = _ by rw [← map_mul, he, mul_one])
  exact ⟨b * t, by rw [map_mul, ← h, mul_assoc, ← map_mul, ← het, he1, mul_one]⟩

public lemma loc_strict [IsLocalization.AtPrime S P] [IsLocalRing S] :
    StrictLocal S := by
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Algebra.IsIntegral.of_surjective (IsScalarTower.toAlgHom R B S) (loc_surj R P S)
  exact integral R S

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
