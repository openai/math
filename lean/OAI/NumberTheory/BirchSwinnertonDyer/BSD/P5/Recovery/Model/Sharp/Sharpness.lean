module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Ambiguity via dihedral twists on a cubic
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-! ## The two behaviors of the cubic trace -/

section

namespace CM
open Nat (Primes)
open Finset

variable (p : Primes)

/-- The deviation of the point count from p+1 (at odd primes). -/
def dev : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x^3 - x)

lemma dev_zero (hp : p.val ≠ 2) (inert : ZMod.χ₄ p.val = -1) : dev p = 0 := by
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]),ZMod.card,inert]
  have : dev p = -dev p := by
    unfold dev
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
    rw [Equiv.neg_apply,show (-x)^3 - -x = -1 * (x^3-x) by ring, map_mul, hneg]
    ring
  omega

private lemma sum_pow (i : ℕ) (hh : 0 < i) :
    ∑ x : ZMod p, x^i = if p.val - 1 ∣ i then -1 else 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0,zero_pow hh.ne',zero_add]
  calc
    _ = ∑ x : (ZMod p)ˣ, (x : ZMod p)^i :=
      (Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ ↦ rfl)).symm
    _ = _ := by rw [FiniteField.sum_pow_units,ZMod.card]

private lemma dev_cast (hp : p.val ≠ 2) (k : ℕ) (hk : p.val / 2 = k) :
    (dev p : ZMod p) = ∑ i ∈ range (k+1), (∑ x : ZMod p, x^(k+2*i)) *
      (-1)^(k-i) * k.choose i := by
  rw [dev, Int.cast_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [quadraticChar_eq_pow_of_char_ne_two' (by rwa [ZMod.ringChar_zmod_n]),
      ZMod.card,hk,show x^3-x = x * (x^2 + -1) by ring,mul_pow,add_pow,mul_sum]
  simp [pow_add,pow_mul,mul_assoc]

lemma dev_ne (split : ZMod.χ₄ p.val = 1) : dev p ≠ 0 := by
  have h : p.val % 4 = 1 := by
    have : ∀ j : ZMod 4, ZMod.χ₄ j = 1 → j.val = 1 := by decide
    simpa [ZMod.val_natCast] using this _ split
  have h2 := p.prop.two_le
  have hp : p.val ≠ 2 := by omega
  let j := p.val / 4
  have jp : 4*j+1 = p.val := by omega
  have choose : ((2*j).choose j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have : p.val ≤ 2*j := p.prop.dvd_factorial.mp (by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2*j)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    omega
  suffices (dev p : ZMod p) ≠ 0 from fun e ↦ this (by rw [e,Int.cast_zero])
  rw [dev_cast p hp (2*j) (by omega), sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [sum_pow p _ (by omega), ite_eq_left (by rw [show 2*j+2*j = p.val-1 by omega])]
    exact mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _ (by simp))) choose
  · intro i hi ne
    rw [mem_range] at hi
    have nd : ¬ p.val - 1 ∣ 2*j + 2*i := by
      rintro ⟨t,ht⟩
      match t with
      | 0 | 1 => simp at ht; omega
      | t+2 =>
        rw [mul_add] at ht
        omega
    rw [sum_pow p _ (by omega), ite_eq_right nd, zero_mul, zero_mul]

end CM

end

/-! ## Cubic twist source -/

section

namespace CM

open Common Comparator.Elliptic WeierstrassCurve _root_.CategoryTheory CategoryTheory Filter
open Nat (Primes)

def W (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0,0,0,-1,0⟩

lemma disc (R : Type) [CommRing R] : (W R).Δ = 2^6 := by
  simp [W, Δ, b₂,b₄,b₆,b₈]
  ring

instance : (W ℚ).IsElliptic := by constructor; rw [disc]; norm_num

@[simp] lemma map_W {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (W R).map f = W S := by ext <;> simp [W]

def E := Cubic.ec (W ℚ)

variable (p : Primes)


lemma poly (h : ((W ℚ).baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    E.eulerPoly p = count (W (ZMod p)) := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (FaithfulSMul.algebraMap_injective _ _)
  rw [EC.map_eulerPoly]
  symm
  apply count_inflate (W ℚ) E.toAV (.refl _) p
  refine ⟨W ℤ_[p],1,by simp [baseChange], by simpa [baseChange] using h, ?_⟩
  rw [count_map ((W ℤ_[p]).map _) PadicInt.residueField, map_W, map_W]

lemma delta (hp : p.val ≠ 2) : (W (ZMod p)).Δ ≠ 0 := by
  rw [disc]
  apply pow_ne_zero
  have nd : ¬ p.val ∣ 2 := by rwa [Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two]
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp nd

lemma count_eq (hp : p.val ≠ 2) :
    (Nat.card (W (ZMod p)).toAffine.Point : ℤ) = dev p + p.val + 1 := by
  let : (W (ZMod p)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (delta p hp)⟩
  have eqn (x y) : (W (ZMod p)).toAffine.Equation x y ↔ y^2 = x^3 - x := by
    simp [Affine.equation_iff,W,sub_eq_add_neg]
  let f : {z : ZMod p × ZMod p // (W (ZMod p)).toAffine.Equation z.1 z.2} ≃
      (Σ x : ZMod p, {y : ZMod p // y^2 = x^3-x}) :=
    ⟨fun ⟨⟨x,y⟩,h⟩ ↦ ⟨x,y,(eqn x y).mp h⟩,
     fun ⟨x,y,h⟩ ↦ ⟨(x,y),(eqn x y).mpr h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr ((W _).toAffine.pointEquiv.trans f.optionCongr),
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  push_cast
  have fiber (a : ZMod p) :
      (Fintype.card {y // y^2 = a} : ℤ) = quadraticChar (ZMod p) a + 1 := by
    rw [← quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n]), Set.toFinset_card]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  simp [fiber, Finset.sum_add_distrib, ZMod.card, dev]

open Polynomial in
lemma ap (hp : p.val ≠ 2) (h : ((W ℚ).baseChange ℚ_[p]).IsMinimal ℤ_[p]) :
    E.ap p = -dev p := by
  have e := congrArg (·.coeff 1) (poly p h)
  simp only [count,ite_eq_left (delta p hp),count_eq p hp,EC.eulerPoly,Nat.card_eq_fintype_card,
    ZMod.card,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow] at e
  simp at e
  linarith

theorem curve :
    ∃ C : EC ℚ, ∀ᶠ p : Primes in cofinite,
      C.ap p ≠ 0 ↔ gaussChar (ratPlace p).arithFrob = 1 := by
  refine ⟨E,?_⟩
  filter_upwards [eventually_minimal (W ℚ),eventually_cofinite_ne (⟨2,Nat.prime_two⟩ : Primes)]
    with p hm hp₂
  have hp : p.val ≠ 2 := Subtype.val_injective.ne hp₂
  rw [ap p hp hm, Ne,neg_eq_zero]
  have e : (gaussChar (ratPlace p).arithFrob).val = ZMod.χ₄ p.val := gaussChar_arithFrob _ hp
  constructor
  · intro hd
    refine (Int.units_eq_one_or _).resolve_right fun h ↦ hd (dev_zero p hp ?_)
    rw [← e,h]
    rfl
  · intro h
    exact dev_ne p (by rw [← e,h]; rfl)

end CM

end

/-! ## Twists on Tate modules -/

section

open Common P6.Twill Filter BSDSpec BSDSpec.Recovery
open Nat (Primes)
open scoped Kronecker

section

def fr (p : Primes) : GalAbs ℚ := (ratPlace p).arithFrob⁻¹

def readEuler (T : Target) (p : Primes) (z : ℂ) : ℂ :=
  (toC (T.P p)).eval z

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Euler polynomial read from a matrix for the action of geometric Frobenius. -/
def fromMatrix (p : Primes) (z : ℂ) (M : Matrix I I ℂ) : ℂ :=
  (1 - ((p.val : ℂ)*z) • M).det

end

variable (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ]

def base (A : AV ℚ) (g : GalAbs ℚ) : Matrix A.cofShape A.cofShape ℂ :=
  (A.cof.act ℓ g).map ((algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]))

open _root_.Matrix Matrix Polynomial

lemma base_charpoly (A : AV ℚ) :
    ∀ᶠ p : Primes in cofinite, A.euler (ratPlace p) = (base ℓ A (fr p)).charpoly := by
  have good : ∀ᶠ p : Primes in cofinite, A.GoodAt (ratPlace p) := A.eventually_goodAt
  filter_upwards [good,eventually_cofinite_ne ℓ] with p hp h
  rw [A.eulerCompatible.eq_map_frobPoly _ ℓ h.symm,
    frobPoly_unramified _ _ _ (A.unram_ρV _ hp _ h.symm), FPlace.frob_true]
  let M := (A.cof.act ℓ (fr p)).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let e := CRep.repEquivOfIso (A.vpCofIso ℓ)
  have e' : e.toLinearEquiv.conj (Matrix.toLin' M) = A.ρV ℓ (fr p) := e.conj_apply_self (fr p)
  change (A.ρV ℓ (fr p)).charpoly.map _ = (M.map (algebraMap ℚ_[ℓ] ℂ)).charpoly
  rw [← e',LinearEquiv.charpoly_conj, Matrix.charpoly_toLin', Matrix.charpoly_map M]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma reverse_eval (M : Matrix I I ℂ) (p : Primes) (z : ℂ) :
    (M.charpoly.reverse.comp (C (p.val : ℂ) * X)).eval z = fromMatrix p z M := by
  rw [eval_comp,eval_mul,eval_C,eval_X,Matrix.reverse_charpoly,Matrix.charpolyRev,
    ← coe_evalRingHom, RingHom.map_det]
  unfold fromMatrix
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> exact _root_.mul_comm _ _

lemma transfer (U : Matrix I I ℂ) (V : Matrix J J ℂ)
    (D : Matrix J I ℂ) (F : Matrix I J ℂ)
    (h₁ : F * D = 1) (h₂ : D * F = 1) (h : D * U = V * D)
    (p : Primes) (z : ℂ) :
    fromMatrix p z U = fromMatrix p z V := by
  have e : U = F * (V * D) := by rw [← h, ← Matrix.mul_assoc,h₁,Matrix.one_mul]
  rw [fromMatrix,fromMatrix,e,← Matrix.mul_smul,
     det_one_sub_mul_comm,Matrix.smul_mul,Matrix.mul_assoc,h₂,Matrix.mul_one]

lemma realize (A : AV ℚ) :
    ∃ T : Target, T.g = A.dim ∧
      ∀ᶠ p in cofinite, ∀ z, readEuler T p z = fromMatrix p z (base ℓ A (fr p)) := by
  obtain ⟨T,hT⟩ := exists_target _ A.spec_isAV
  have e : T.av.av = A :=
    let g (x : {B : Abelian.Points ℚ // B.IsAV}) := x.property.av
    congrArg g (Subtype.ext hT : (⟨_,T.av⟩ : {B : Abelian.Points ℚ // B.IsAV}) =
      ⟨_,A.spec_isAV⟩)
  refine ⟨T,by rw [T.g_av,e], ?_⟩
  filter_upwards [base_charpoly ℓ A] with p hp z
  rw [readEuler,T.toC_eq,e,hp,reverse_eval]

lemma card_cof (A : AV ℚ) : Fintype.card A.cofShape = 2 * A.dim := by
  obtain ⟨q⟩ := (inferInstance : Nonempty Primes)
  rw [← Module.finrank_fintype_fun_eq_card ℤ_[q],
    (A.tateCofEquiv q).finrank_eq,A.finrank_Tp]

lemma card_weave (E : EC ℚ) (ρ : GalAbs ℚ →ₜ* Matrix I I ℤ)
    (A : AV ℚ) (w : Weave E A ρ.toMonoidHom) :
    A.dim = Fintype.card I := by
  have e := (w.frame ℂ).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_cof,
    Fintype.card_prod, card_cof E.toAV, E.dim_eq_one] at e
  omega

lemma twist (E : EC ℚ) (ρ : GalAbs ℚ →ₜ* Matrix I I ℤ) :
    ∃ T : Target, T.g = Fintype.card I ∧
      ∀ᶠ p in cofinite, ∀ z, readEuler T p z = fromMatrix p z
        ((ρ (fr p)).castInt ℂ ⊗ₖ base ℓ E.toAV (fr p)) := by
  obtain ⟨A,⟨w⟩⟩ := Weave.exists_twist E ρ.toMonoidHom ρ.continuous
  obtain ⟨T,hT,r⟩ := realize ℓ A
  refine ⟨T,hT.trans (card_weave E ρ A w), ?_⟩
  filter_upwards [r] with p hp z
  rw [hp]
  refine transfer _ _ _ _ (w.FD_cast ℂ) (w.DF_cast ℂ) ?_ _ _
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let tensorZ := tensor E ℓ ρ.toMonoidHom (fr p)
  have e : tensorZ.map i = (ρ (fr p)).castInt ℂ ⊗ₖ base ℓ E.toAV (fr p) := by
    rw [← Weave.cast_map i]
    ext
    exact _root_.map_mul i _ _
  rw [← e, ← Weave.cast_map i]
  rw [show base ℓ A _ = ((A.cof.act ℓ (fr p)).map i) by rfl]
  rw [← Matrix.map_mul,← Matrix.map_mul,w.twist_D]

lemma elliptic (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ z, fromMatrix p z (base ℓ E.toAV (fr p)) =
      1 - (E.ap p : ℂ) * z + p.val * z^2 := by
  filter_upwards [base_charpoly ℓ E.toAV, E.degree_eventually] with p hp hd z
  rw [← reverse_eval, ← hp, ← E.map_eulerPoly, EC.eulerPoly,EC.detCoeff,ite_eq_left hd]
  simp

/-- A common family of matrices from an elliptic curve to read all its
integral representation twists of a given shape. -/
theorem matrices (E : EC ℚ) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (M : Primes → Matrix S S ℂ),
      (∀ᶠ p in cofinite, ∀ z, fromMatrix p z (M p) =
        1 - (E.ap p : ℂ) * z + p.val * z^2) ∧
      ∀ ρ : GalAbs ℚ →ₜ* Matrix I I ℤ, ∃ T : Target, T.g = Fintype.card I ∧
        ∀ᶠ p in cofinite, ∀ z, readEuler T p z = fromMatrix p z
          ((ρ (fr p)).map (Int.castRingHom ℂ) ⊗ₖ M p) := by
  obtain ⟨ℓ⟩ := (inferInstance : Nonempty Primes)
  let := padicComplex ℓ
  exact ⟨_,inferInstance,inferInstance,_,elliptic ℓ E, twist ℓ E⟩

lemma raw (T : Target) (p : Primes) :
    (T.raw p : ℂ) = (p.val : ℂ)^T.g * readEuler T p (p.val : ℂ)⁻¹ := by
  rw [Target.raw,Target.scale,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,readEuler,toC,eval_map]
  have e := hom_eval₂ (T.P p) (Int.castRingHom ℚ) (Rat.castHom ℂ) ((p.val : ℚ)⁻¹)
  rw [map_inv₀, map_natCast, Subsingleton.elim ((Rat.castHom ℂ).comp _) (Int.castRingHom ℂ)] at e
  exact congrArg _ e

end

/-! ## When the readings differ -/

section

open Common _root_.Matrix Matrix Filter BSDSpec.Recovery
open Nat (Primes)
open scoped Kronecker

section Algebra

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (p : Primes) (M : Matrix J J ℂ)

lemma center (z s : ℂ) :
    fromMatrix p z ((s • (1 : Matrix I I ℂ)) ⊗ₖ M) =
      fromMatrix p (s*z) M ^ Fintype.card I := by
  have h : 1 - ((p.val : ℂ)*z) • ((s • (1 : Matrix I I ℂ)) ⊗ₖ M) =
      (1 : Matrix I I ℂ) ⊗ₖ (1 - ((p.val : ℂ)*(s*z)) • M) := by
    rw [← one_kronecker_one]
    ext
    simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [fromMatrix,h,det_kronecker,det_one,one_pow,one_mul,fromMatrix]

def valM : Matrix I I ℤ →+* Matrix I I ℂ := (Int.castRingHom ℂ).mapMatrix

lemma change_sign (D X : Matrix I I ℤ) (h : D * X = -(X * D)) (u : IsUnit D) (z : ℂ) :
    fromMatrix p z (valM X ⊗ₖ M) = fromMatrix p z (valM (-X) ⊗ₖ M) := by
  rcases u with ⟨U,rfl⟩
  apply transfer _ _ (valM U.val ⊗ₖ 1) (valM U⁻¹.val ⊗ₖ 1)
  · rw [← mul_kronecker_mul,← map_mul,Units.inv_mul,map_one,one_mul,one_kronecker_one]
  · rw [← mul_kronecker_mul,← map_mul,Units.mul_inv,map_one,one_mul,one_kronecker_one]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,← map_mul,← map_mul,h,
      Matrix.neg_mul,one_mul,mul_one]

/-- At a scalar matrix the entire polynomial and raw count are
powers from the elliptic curve, with the corresponding sign. -/
lemma center_read (E : EC ℚ)
    (hell : ∀ z, fromMatrix p z M = 1 - E.ap p * z + p.val * z^2)
    (s : ℤˣ) (T : Target) (hg : T.g = Fintype.card I)
    (ht : ∀ z, readEuler T p z =
      fromMatrix p z (valM ((s : ℤ) • (1 : Matrix I I ℤ)) ⊗ₖ M)) :
    (∀ z, readEuler T p z =
      (1 - ((s : ℤ) * E.ap p : ℂ) * z + p.val * z^2) ^ (Fintype.card I)) ∧
      T.raw p = (p.val + 1 - (s : ℤ) * (E.ap p : ℚ)) ^ (Fintype.card I) := by
  have hsq : ((s : ℤ) : ℂ)^2 = 1 := by
    rcases Int.units_eq_one_or s with rfl|rfl <;> norm_num
  have poly (z) := calc
    readEuler T p z = fromMatrix p ((s : ℤ) * z) M ^ Fintype.card I := by
      rw [ht,map_zsmul,map_one,← Int.cast_smul_eq_zsmul ℂ, center]
    _ = (1 - ((s : ℤ) * E.ap p : ℂ) * z + p.val * z^2) ^ Fintype.card I := by
      rw [hell,mul_pow,hsq]; ring
  refine ⟨poly, ?_⟩
  apply_fun (fun x : ℚ ↦ (x : ℂ))
  · have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    push_cast
    rw [raw,hg,poly,← mul_pow]
    congr 1
    field_simp
    ring
  · exact Rat.cast_injective

lemma positive (E : EC ℚ) (s : ℤˣ) : 0 < p.val + 1 - (s : ℤ) * (E.ap p : ℚ) := by
  have ha : (E.ap p : ℚ)^2 < 4*p.val := by exact_mod_cast E.ap_sq_lt p
  rcases Int.units_eq_one_or s with rfl|rfl
  · push_cast; nlinarith [sq_nonneg ((E.ap p : ℚ) - 2)]
  · simp; nlinarith [sq_nonneg ((E.ap p : ℚ) + 2)]

end Algebra

namespace Pack

variable {m : ℕ} (P : Pack m)

def twist : G →ₜ* Matrix P.I P.I ℤ where
  toFun g := (P.psi g : ℤ) • P.rep (P.f g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul,map_mul,map_mul,Units.val_mul,
    Matrix.smul_mul,Matrix.mul_smul,mul_smul]
  continuous_toFun := (Units.continuous_val.comp P.psi.continuous).smul
    (P.rep.continuous.comp P.f.continuous)

lemma at_prime (p : Primes) (E : EC ℚ) (g : G)
    {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ)
    (hell : ∀ z, fromMatrix p z M = 1 - E.ap p * z + p.val * z^2)
    (T U : Target) (hg : T.g = Fintype.card P.I) (hf : U.g = Fintype.card P.I)
    (ht : ∀ z, readEuler T p z = fromMatrix p z (valM (P.rep (P.f g)) ⊗ₖ M))
    (hu : ∀ z, readEuler U p z = fromMatrix p z (valM (P.twist g) ⊗ₖ M)) :
    ((E.ap p ≠ 0 ∧ P.psi g = -1 ∧ P.tag (P.f g) = 1) ∧ T.raw p ≠ U.raw p) ∨
    (¬ (E.ap p ≠ 0 ∧ P.psi g = -1 ∧ P.tag (P.f g) = 1) ∧
      ∀ z, readEuler T p z = readEuler U p z) := by
  have tw : P.twist g = (P.psi g : ℤ) • P.rep (P.f g) := rfl
  rcases Int.units_eq_one_or (P.psi g) with hψ|hψ
  · have e : P.twist g = P.rep (P.f g) := by simp [tw,hψ]
    exact .inr ⟨fun h ↦ (by decide : (1 : ℤˣ) ≠ -1) (hψ.symm.trans h.2.1),
      fun z ↦ by rw [ht,hu,e]⟩
  have e : P.twist g = -P.rep (P.f g) := by simp [tw,hψ]
  by_cases h : P.tag (P.f g) = 1
  · obtain ⟨s,hs⟩ := P.scalar _ h
    rw [hs] at ht
    have hs' : P.twist g = ((-s : ℤˣ) : ℤ) • (1 : Matrix P.I P.I ℤ) := by
      rw [e,hs,Units.val_neg,neg_smul]
    rw [hs'] at hu
    obtain ⟨pt,rt⟩ := center_read p M E hell s T hg ht
    obtain ⟨pu,ru⟩ := center_read p M E hell (-s) U hf hu
    by_cases ha : E.ap p = 0
    · exact .inr ⟨fun h ↦ h.1 ha, fun z ↦ by rw [pt,pu,ha]; simp⟩
    refine .inl ⟨⟨ha,hψ,h⟩, ?_⟩
    have ne : Fintype.card P.I ≠ 0 := by rw [P.card]; positivity
    rw [rt,ru,Ne,pow_left_inj₀ (positive p E s).le (positive p E (-s)).le ne,
      sub_right_inj,Units.val_neg,Int.cast_neg,neg_mul]
    exact fun t ↦ mul_ne_zero (Int.cast_ne_zero.mpr s.ne_zero)
      (Int.cast_ne_zero.mpr ha) (eq_zero_of_neg_eq t.symm)
  · obtain ⟨c,hc⟩ := P.anti _ h
    exact .inr ⟨fun t ↦ h t.2.2, fun z ↦ by
      rw [ht,hu,e]; exact change_sign p M _ _ hc ((Group.isUnit c).map P.rep) z⟩

theorem pair (E : EC ℚ) :
    ∃ T U : Target, T.g = 2^m ∧ U.g = 2^m ∧ ∀ᶠ p : Primes in cofinite,
      T.raw p ≠ U.raw p ↔
      E.ap p ≠ 0 ∧ P.psi (fr p) = -1 ∧ P.tag (P.f (fr p)) = 1 := by
  obtain ⟨S,hfin,hdec,M,hM,h⟩ := matrices E P.I
  obtain ⟨T,hg,ht⟩ := h (P.rep.comp P.f)
  obtain ⟨U,hf,hu⟩ := h P.twist
  refine ⟨T,U,hg.trans P.card,hf.trans P.card,?_⟩
  filter_upwards [hM,ht,hu] with p hm hT hU
  rcases P.at_prime p E _ (M p) hm T U hg hf hT hU with a|a
  · exact iff_of_true a.2 a.1
  · refine iff_of_false (not_not_intro ?_) a.1
    apply Rat.cast_injective (α := ℂ)
    rw [raw,raw,a.2,hg,hf]

end Pack

end

/-! ## Density of the dihedral trace disagreement -/

section

open BSDSpec BSDSpec.Recovery BSDSpec.Recovery.Model
open Nat (Primes)
open Common Filter MeasureTheory

lemma singleton {H : Type} [CommGroup H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    (v : G →ₜ* H) (hv : Function.Surjective v)
    (y : H) (s : Set Primes)
    (h : ∀ᶠ p in cofinite, p ∈ s ↔ v (fr p) = y) :
    HasPrimeDensity s (1/(Nat.card H : ℝ)) := by
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have e := quotient_weight μ v hv {y⁻¹}
  rw [Set.ncard_singleton,Nat.cast_one] at e
  rw [← e]
  refine hasPrimeDensity_of_clopen μ ((isClopen_discrete _).preimage v.continuous) ?_
  filter_upwards [h] with p hp g
  rw [hp, fr, Set.mem_preimage,Set.mem_singleton_iff,map_mul,map_mul,map_inv,map_inv,
      mul_comm (v g),mul_inv_cancel_right,inv_eq_iff_eq_inv]

namespace Pack

variable {m : ℕ} (P : Pack m)

def mark : G →ₜ* ((ℤˣ × ℤˣ) × P.A) :=
  (kappa.prod P.psi).prod (P.tag.comp P.f)

lemma mark_onto : Function.Surjective P.mark :=
  (Function.surjective_id.prodMap P.full).comp P.onto

lemma volume :
    1/(Nat.card ((ℤˣ × ℤˣ) × P.A) : ℝ) = 2 * delta (2^m) := by
  have two : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_prod,Nat.card_prod,two,P.size,delta]
  push_cast
  have ge : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  rw [max_eq_right ge, show (4:ℝ)^m = (2^m)^2 by rw [← pow_right_comm]; norm_num]
  ring

include P in
lemma density : ∃ T U : Target, T.g = 2^m ∧ U.g = 2^m ∧
    HasPrimeDensity {p | T.raw p ≠ U.raw p} (2 * delta (2^m)) := by
  have : Finite P.A := Nat.finite_of_card_ne_zero (by rw [P.size]; positivity)
  obtain ⟨E,he⟩ := CM.curve
  obtain ⟨T,U,ht,hu,h⟩ := P.pair E
  rw [← P.volume]
  refine ⟨T,U,ht,hu,singleton _ P.mark_onto ((1,-1),1) _ ?_⟩
  filter_upwards [he,h] with p hp hx
  rw [hx,hp]
  change _ ↔ ((gaussChar (fr p),P.psi (fr p)),P.tag (P.f (fr p))) = _
  rw [Prod.mk.injEq,Prod.mk.injEq,and_assoc,fr,map_inv gaussChar,inv_eq_one]

end Pack

public theorem result : Sharpness := by
  intro m
  obtain ⟨P⟩ := Pack.nonempty m
  obtain ⟨T,U,ht,hu,h⟩ := P.density
  refine ⟨T,U,?_,ht,hu,h,ambiguous_of_density T U _ h⟩
  have ne : 2 * delta (2^m) ≠ 0 := by unfold delta; positivity
  obtain ⟨p,hp⟩ := (h.infinite ne).nonempty
  intro iso
  apply hp
  rw [Target.raw,Target.raw,Target.scale,Target.scale,ht,hu,T.P_congr U iso]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp
