module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Stone
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Nat (Primes)
open Filter Brand Patch
open scoped PowerSeries

variable {p : Primes}
local notation "Z" => ℤ_[p]
local notation "R" => Λ p

/-! ## Weierstrass slopes -/

open IsLocalRing Polynomial

private lemma residue_zero (x : R) :
    PowerSeries.map (residue Z) x = 0 ↔ (p.val : R) ∣ x := by
  rw [← map_natCast (PowerSeries.C («R» := Z)), Brand.C_dvd]
  simp [PowerSeries.ext_iff,residue_eq_zero_iff,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma shape {x : R} (hx : x ≠ 0) :
    ∃ (μ : ℕ) (P : Z[X]), Distinguished P ∧ Associated ((p.val : R) ^ μ * (P : R)) x := by
  obtain ⟨μ,y,hy,rfl⟩ := vertical_factor p hx
  obtain ⟨P,u,h⟩ := y.exists_isWeierstrassFactorization (mt (residue_zero _).mp hy)
  refine ⟨μ,P,h.isDistinguishedAt,.mul_mul (.refl _) ⟨h.isUnit.unit,h.eq_mul.symm⟩⟩

private lemma distinguished_mod {P : Z[X]} (h : Distinguished P) :
    (p.val : R) ∣ (P : R) - PowerSeries.X ^ P.natDegree := by
  rw [← residue_zero,map_sub,← polynomial_map_coe,map_pow,PowerSeries.map_X]
  rw [show P.map (residue Z) = X ^ P.natDegree from h.map_eq_X_pow]
  simp

section
variable {j : ℕ} {O : Type} [CommRing O] [IsDomain O]

-- Cf. Mathlib's associated_zeta_sub_one_pow_prime for rings of integers.
private lemma ramification (hj : 0 < j) {ζ : O} (hz : IsPrimitiveRoot ζ (p.val ^ j)) :
    Associated ((ζ-1) ^ Nat.totient (p.val ^ j)) (p.val : O) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have pos := pow_pos p.prop.pos (n+1)
  rw [← eval_one_cyclotomic_prime_pow n,cyclotomic_eq_prod_X_sub_primitiveRoots hz,
    eval_prod,← hz.card_primitiveRoots,← Finset.prod_const]
  apply Associated.prod
  intro x hx
  obtain ⟨i,_,hi,rfl⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots pos).mp hx)
  rw [eval_sub,eval_X,eval_C,← neg_sub (ζ ^ i)]
  exact (hz.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

omit [CommRing O] [IsDomain O] in
private lemma valuation_eq {a b : Z} (h : Associated a b) : a.valuation = b.valuation := by
  obtain ⟨u,rfl⟩ := h
  by_cases ha : a = 0
  · simp [ha]
  have t := PadicInt.valuation_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv,PadicInt.valuation_one] at t
  rw [PadicInt.valuation_mul ha (Units.ne_zero u)]
  omega

variable [Algebra ℤ_[p] O] [TopologicalSpace O] [Tight O]
  {f : Λ p →ₐ[ℤ_[p]] O}
local notation "π" => f PowerSeries.X
local notation "e" => Nat.totient (p.val ^ j)

omit [IsDomain O] in
private lemma leading {P : Z[X]} (h : Distinguished P)
    (he : P.natDegree < e) (hπ : Associated (π ^ e) (p.val : O)) :
    Associated (π ^ P.natDegree) (f (P : R)) := by
  have div := map_dvd f (distinguished_mod h)
  rw [map_natCast,map_sub,map_pow] at div
  obtain ⟨x,hx⟩ := ((pow_dvd_pow π he).trans hπ.dvd).trans div
  rw [pow_succ,mul_assoc] at hx
  rw [sub_eq_iff_eq_add.mp hx,← mul_add_one]
  have nπ : π ∈ maximalIdeal O :=
    fun u => Tight.prime_mem O p.val (hπ.isUnit (u.pow _))
  have : -(π * x) ∈ maximalIdeal O := neg_mem (Ideal.mul_mem_right _ _ nπ)
  have u : IsUnit (π * x + 1) :=
    (isUnit_or_isUnit_of_add_one (a := -(π * x)) (by abel)).resolve_left this
  exact ⟨u.unit,rfl⟩

private lemma affine [Module.Free ℤ_[p] O]
    (hj : 0 < j) (hf : Stone p j f)
    {x : R} {μ : ℕ} {P : Z[X]} (h : Distinguished P)
    (hx : Associated ((p.val : R) ^ μ * (P : R)) x) (he : P.natDegree < e) :
    f x ≠ 0 ∧ (Algebra.norm Z (f x)).valuation = e * μ + P.natDegree := by
  have hπ := ramification hj hf.prim
  rw [map_add,map_one,add_sub_cancel_left] at hπ
  have ha : Associated (π ^ (e * μ + P.natDegree)) (f x) := by
    refine Associated.trans ?_ (hx.map f)
    rw [map_mul,map_pow,map_natCast,pow_add,pow_mul]
    exact hπ.pow_pow.mul_mul (leading h he hπ)
  constructor
  · exact ha.ne_zero_iff.mp (pow_ne_zero _ fun hzero => by
      rw [hzero, zero_pow (by omega)] at hπ
      have hp : (p.val : O) ≠ 0 := by
        rw [← map_natCast (algebraMap Z O)]
        simpa only [map_zero] using (FaithfulSMul.algebraMap_injective Z O).ne
          (Nat.cast_ne_zero.mpr p.prop.ne_zero)
      exact (hπ.ne_zero_iff.mpr hp) rfl)
  let d := e * μ + P.natDegree
  have hb : Associated ((p.val : O)^d) ((f x)^e) := by
    refine Associated.trans hπ.symm.pow_pow ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact ha.pow_pow
  rw [← map_natCast (algebraMap Z O), ← map_pow] at hb
  have eq := valuation_eq (hb.symm.map (Algebra.norm Z))
  rw [map_pow,Algebra.norm_algebraMap,hf.finrank, PadicInt.valuation_pow,
    PadicInt.valuation_pow, PadicInt.valuation_pow, PadicInt.valuation_p,mul_one] at eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) eq

end

private lemma smaller {d j : ℕ} (big : d < j) :
    d < Nat.totient (p.val ^ j) := by
  rw [Nat.totient_prime_pow p.prop (by omega)]
  exact big.trans_le ((show j ≤ p.val ^ (j - 1) by
    have := Nat.lt_pow_self (n := j-1) p.prop.one_lt
    omega).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt p.prop.one_lt)))

lemma survives {x : R} (hx : x ≠ 0) :
    ∀ᶠ j in atTop, ∀ {O : Type} [CommRing O] [Algebra Z O] [TopologicalSpace O] [Tight O]
        [IsDomain O] [Module.Free Z O] {f : R →ₐ[Z] O},
      Stone p j f → f x ≠ 0 := by
  obtain ⟨μ,P,h,hx'⟩ := shape hx
  filter_upwards [eventually_gt_atTop P.natDegree] with j big
  intro O _ _ _ _ _ _ f hf
  exact (affine (by omega) hf h hx' (smaller big)).1

/-! ## Putting both tests together -/

variable {T : Type} [Fintype T]

/-- For arbitrarily large j the specializations (at primitive
pʲ-th roots) are nonzero with product of unit norm. We record
the equation without normalizing valuation: sum of valuations
of norms = degree × sum of valuations of the denominator. -/
@[expose] def NormTest (x : T → R) (b : Z) : Prop :=
  ∃ᶠ j in atTop, ∃ (O : Type) (_ : CommRing O) (_ : Algebra Z O)
    (_ : TopologicalSpace O) (_ : Tight O) (_ : IsDomain O)
    (_ : Module.Free Z O) (f : R →ₐ[Z] O),
    Stone p j f ∧ (∀ t, f (x t) ≠ 0) ∧
      ∑ t, (Algebra.norm Z (f (x t))).valuation =
        Nat.totient (p.val ^ j) * (Fintype.card T * b.valuation)

private lemma NormTest.vertical {x : T → R} {b : Z} (n : NormTest x b)
    (t : T) : ∃ k : ℕ, Associated ((p.val : R) ^ k) (x t) := by
  unfold NormTest at n
  have ne (i : T) : x i ≠ 0 := by
    obtain ⟨j,O,_,_,_,_,_,_,f,_,h,_⟩ := n.exists
    exact fun e => h i (by rw [e,map_zero])
  choose μ P dist hx using fun i => shape (ne i)
  let d := ∑ i, (P i).natDegree
  have le i : (P i).natDegree ≤ d := Finset.single_le_sum
    (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨j,⟨O,_,_,_,_,_,_,f,hf,_,eq⟩,big⟩ := (n.and_eventually (eventually_gt_atTop d)).exists
  have hj : 0 < j := by omega
  have hd : d < Nat.totient (p.val ^ j) := smaller big
  simp_rw [fun i => (affine hj hf (dist i) (hx i) ((le i).trans_lt hd)).2] at eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at eq
  have zero : d = 0 := Nat.eq_zero_of_dvd_of_lt (by
    rw [Nat.dvd_add_iff_right (dvd_mul_right (Nat.totient _) (∑ i, μ i)),eq]
    exact dvd_mul_right _ _) hd
  have one : P t = 1 :=
    eq_one_of_monic_natDegree_zero (dist t).monic (by have := le t; omega)
  exact ⟨μ t, by simpa [one] using hx t⟩

theorem NormTest.pinch {x : T → R} {b : Z} (n : NormTest x b)
    (t : T) (w : R →+* Z) (hw : Associated b (w (x t))) :
    Associated (algebraMap Z R b) (x t) := by
  obtain ⟨k,h⟩ := n.vertical t
  have pow := (hw.trans (h.symm.map w)).map (algebraMap Z R)
  simp only [map_pow,map_natCast] at pow
  exact pow.trans h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
