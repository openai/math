module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Choosing a good projection shear

In characteristic zero, under the hypotheses of `ShearInput`, we can
choose a quadratic shear making F monic in t up to a unit. On a basic
open through the origin, the transformed F is separable and coprime
to the transformed G.

Main result
`ShearInput.exists_good`: usable for projection of smooth charts
(`shearInput_of_simple`) and for constructing Artin neighborhoods
(`shearInput_of_away`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Plate.Retro

variable {k : Type} [Field k] {ι : Type}
local notation "A" => MvPolynomial ι k
local notation "B" => Polynomial (MvPolynomial ι k)
local notation "𝕔" => MvPolynomial.C
local notation "𝕩" => MvPolynomial.X

variable {R : Type} [CommRing R]

section

lemma bi_ext {f g : B →+* R} (hc : ∀ r, f (C (𝕔 r)) = g (C (𝕔 r)))
    (hx : ∀ i, f (C (𝕩 i)) = g (C (𝕩 i))) (ht : f X = g X) : f = g :=
  ringHom_ext' (MvPolynomial.ringHom_ext hc hx) ht

variable (a : ι → k) (b : k) (v : ι → k)

/-- Substitute t ← b+t, x ← a+vt², with indeterminate v. -/
def curve : B →+* B :=
  eval₂RingHom (MvPolynomial.eval₂Hom (C.comp 𝕔) (fun i => C (𝕔 (a i)) + C (𝕩 i) * X ^ 2))
    (C (𝕔 b) + X)

@[simp] lemma curve_C (r) : curve a b (C (𝕔 r)) = C (𝕔 r) := by simp [curve]

@[simp] lemma curve_x (i) :
    curve a b (C (𝕩 i)) = C (𝕔 (a i)) + C (𝕩 i) * X ^ 2 := by simp [curve]

@[simp] lemma curve_X : curve a b X = C (𝕔 b) + X := by simp [curve]

def shearHom : B →+* B :=
  eval₂RingHom (MvPolynomial.eval₂Hom (C.comp 𝕔) fun i =>
    C (𝕔 (a i)) + C (𝕩 i) + C (𝕔 (v i)) * X ^ 2)
    (C (𝕔 b) + X)

def unshearHom : B →+* B :=
  eval₂RingHom (MvPolynomial.eval₂Hom (C.comp 𝕔) fun i =>
    C (𝕩 i) - C (𝕔 (a i)) - C (𝕔 (v i)) * (X - C (𝕔 b)) ^ 2)
    (X - C (𝕔 b))

/-- Triangular change of variables. -/
def shear : B ≃+* B :=
  RingEquiv.ofRingHom (shearHom a b v) (unshearHom a b v)
    (by apply bi_ext <;> simp [shearHom, unshearHom, eval₂_pow]; intros; ring)
    (by apply bi_ext <;> simp [shearHom, unshearHom, eval₂_pow]; intros; ring)

@[simp] lemma shear_C (r) : shear a b v (C (𝕔 r)) = C (𝕔 r) := by simp [shear, shearHom]
@[simp] lemma shear_x (i) :
    shear a b v (C (𝕩 i)) = C (𝕔 (a i)) + C (𝕩 i) + C (𝕔 (v i)) * X ^ 2 := by
  simp [shear, shearHom]
@[simp] lemma shear_X : shear a b v X = C (𝕔 b) + X := by simp [shear, shearHom]

lemma shear_origin (F : B) :
    (shear a b v F).map (MvPolynomial.eval 0) = (curve a b F).map (MvPolynomial.eval v) := by
  have e : (mapRingHom (MvPolynomial.eval 0)).comp (shear a b v).toRingHom =
      (mapRingHom (MvPolynomial.eval v)).comp (curve a b) := by
    apply bi_ext <;> simp
  exact DFunLike.congr_fun e F

/-- Clearing degree after reciprocation. -/
private lemma reverse_cross {D L : Type} [CommRing D] [Field L] (f g : D[X])
    (s t : D →+* L) (z : L) (hz : z ≠ 0)
    (e : f.eval₂ s z⁻¹ = g.eval₂ t z⁻¹) :
    f.reverse.eval₂ s z * z ^ g.natDegree = g.reverse.eval₂ t z * z ^ f.natDegree := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  rw [← eval₂_reverse_mul_pow, ← eval₂_reverse_mul_pow t, invOf_eq_inv, inv_inv, inv_pow,
    inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv] at e
  exact (div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz)).mp e

private def infinityMap : A →+* B :=
  MvPolynomial.eval₂Hom (C.comp 𝕔) (fun i => C (𝕔 (v i)) + C (𝕩 i) * X ^ 2)

private lemma infinity_eval {L : Type} [Field L] (i : B →+* L) (hi : i X ≠ 0) (F : B) :
    (shear a b v F).eval₂ (i.comp C) (i X)⁻¹ =
      (curve a b F).eval₂ (i.comp (infinityMap v)) (i X)⁻¹ := by
  have e : (eval₂RingHom (i.comp C) (i X)⁻¹).comp (shear a b v).toRingHom =
      (eval₂RingHom (i.comp (infinityMap v)) (i X)⁻¹).comp (curve a b) := by
    apply bi_ext <;> simp [infinityMap, eval₂_pow]
    intro j
    rw [add_mul, mul_assoc _ (i X ^ 2), mul_inv_cancel₀ (pow_ne_zero _ hi)]
    ring
  exact DFunLike.congr_fun e F

private lemma infinity_id (F : B) :
    (shear a b v F).reverse * X ^ (curve a b F).natDegree =
      (curve a b F).reverse.eval₂ (infinityMap v) X * X ^ (shear a b v F).natDegree := by
  have self (g : B) : g.eval₂ C X = g := by simp
  let i := algebraMap B (FractionRing B)
  have inj : Function.Injective i := IsFractionRing.injective _ _
  have hi : i X ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
  rw [← self (shear a b v F).reverse]
  apply inj
  rw [map_mul, map_mul, hom_eval₂, hom_eval₂, map_pow, map_pow]
  exact reverse_cross _ _ _ _ _ hi (infinity_eval a b v i hi F)

private lemma coeff_infinity (F : B) :
    (F.reverse.eval₂ (infinityMap v) X).coeff 0 =
      𝕔 (MvPolynomial.eval v F.leadingCoeff) := by
  have e : (evalRingHom 0).comp (infinityMap v) = MvPolynomial.C.comp (MvPolynomial.eval v) := by
    apply MvPolynomial.ringHom_ext <;> simp [infinityMap]
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom 0 _ = _
  rw [hom_eval₂, e, coe_evalRingHom, eval_X, ← map_zero (MvPolynomial.C.comp (MvPolynomial.eval v)),
    eval₂_at_apply, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  rfl

lemma curve_injective : Function.Injective (curve a b) := by
  refine (injective_iff_map_eq_zero _).mpr fun F h => ?_
  have e := infinity_id a b 0 F
  rw [h, natDegree_zero, pow_zero, mul_one, reverse_zero, eval₂_zero, zero_mul, reverse_eq_zero] at e
  exact (map_eq_zero_iff _ (shear a b 0).injective).mp e

private lemma coeff_zero_compare {D : Type} [CommRing D] [IsDomain D] {f g : D[X]} {n m : ℕ}
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) (e : f * X ^ n = g * X ^ m) : f = g := by
  have eq := congrArg natTrailingDegree e
  rw [natTrailingDegree_mul_X_pow (by rintro rfl; simp at hf),
      natTrailingDegree_mul_X_pow (by rintro rfl; simp at hg),
      natTrailingDegree_eq_zero.mpr (.inr hf), natTrailingDegree_eq_zero.mpr (.inr hg),
      zero_add,zero_add] at eq
  subst m
  exact mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) e

lemma shear_leadingCoeff {F : B}
    (h : MvPolynomial.eval v (curve a b F).leadingCoeff ≠ 0) :
    (shear a b v F).leadingCoeff = 𝕔 (MvPolynomial.eval v (curve a b F).leadingCoeff) := by
  have e := infinity_id a b v F
  have h₁ : (shear a b v F).reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse, leadingCoeff_ne_zero, map_ne_zero_iff _ (shear a b v).injective]
    rintro rfl; simp at h
  have h₂ : ((curve a b F).reverse.eval₂ (infinityMap v) X).coeff 0 ≠ 0 := by
    rw [coeff_infinity]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr h
  rw [← coeff_zero_reverse, coeff_zero_compare h₁ h₂ e, coeff_infinity]

lemma bi_induction {P : B → Prop} (hc : ∀ r, P (C (𝕔 r))) (hx : ∀ i, P (C (𝕩 i)))
    (ht : P X) (ha : ∀ p q, P p → P q → P (p + q)) (hm : ∀ p q, P p → P q → P (p * q))
    (F : B) : P F := by
  induction F using Polynomial.induction_on with
  | C p =>
    induction p using MvPolynomial.induction_on with
    | C _ => apply hc
    | add _ _ hp hq => rw [map_add]; exact ha _ _ hp hq
    | mul_X _ _ hp => rw [map_mul]; exact hm _ _ hp (hx _)
  | add _ _ hp hq => exact ha _ _ hp hq
  | monomial _ _ ih => rw [pow_succ, ← mul_assoc]; exact hm _ _ ih ht

def atPair : B →+* k := eval₂RingHom (MvPolynomial.eval a) b

lemma curve_zero (F : B) : evalRingHom 0 (curve a b F) = 𝕔 (atPair a b F) := by
  have e : (evalRingHom 0).comp (curve a b) = MvPolynomial.C.comp (atPair a b) := by
    apply bi_ext <;> simp [atPair]
  exact DFunLike.congr_fun e F

lemma curve_derivative_zero (F : B) :
    evalRingHom 0 (derivative (curve a b F)) = 𝕔 (atPair a b (derivative F)) := by
  induction F using bi_induction with
  | ha _ _ h k => simp only [map_add,h,k]
  | hm _ _ h k => simp only [map_mul,derivative_mul,map_add,h,k,curve_zero]
  | _ => simp

lemma shear_atPair (F : B) : atPair 0 0 (shear a b v F) = atPair a b F := by
  have e : (atPair 0 0).comp (shear a b v).toRingHom = atPair a b := by
    apply bi_ext <;> simp [atPair]
  exact DFunLike.congr_fun e F

section

variable {S : Type} [CommRing S] {f : R →+* S} {q : S}

private def clearable (f : R →+* S) (hq : Prime q) : Subring S where
  carrier := { z | ∃ c d, ¬q ∣ f d ∧ f c = z * f d }
  zero_mem' := ⟨0,1,by simpa using hq.not_dvd_one,by simp⟩
  one_mem' := ⟨1,1,by simpa using hq.not_dvd_one,by simp⟩
  add_mem' := by
    rintro _ _ ⟨c,d,h,e⟩ ⟨c',d',h',e'⟩
    exact ⟨c*d'+c'*d,d*d',by rw [map_mul,hq.dvd_mul]; simp [h,h'],
      by rw [map_add,map_mul,map_mul,map_mul,e,e']; ring⟩
  neg_mem' := by
    rintro _ ⟨c,d,h,e⟩
    exact ⟨-c,d,h,by rw [map_neg,e,neg_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨c,d,h,e⟩ ⟨c',d',h',e'⟩
    exact ⟨c*c',d*d',by rw [map_mul,hq.dvd_mul]; simp [h,h'],
      by rw [map_mul,map_mul,e,e']; ring⟩

private lemma clearable_map (hq : Prime q) (x : R) : f x ∈ clearable f hq :=
  ⟨x,1,by simpa using hq.not_dvd_one,by simp⟩

private lemma clearable_of_mul {hq : Prime q} {z w : S} (hw : ¬q ∣ w)
    (h : w ∈ clearable f hq) (h' : z*w ∈ clearable f hq) :
    z ∈ clearable f hq :=
  let ⟨c,d,hd,e⟩ := h
  let ⟨c',d',hd',e'⟩ := h'
  ⟨c' * d,c * d',by rw [map_mul,e,hq.dvd_mul,hq.dvd_mul]; simp [hw,hd,hd'],
    by rw [map_mul,map_mul,e,e']; ring⟩

private lemma find_prime [UniqueFactorizationMonoid R] (hq : Prime q)
    {x : R} (hx : x ≠ 0) (h : q ∣ f x) :
    ∃ p, Prime p ∧ p ∣ x ∧ q ∣ f p := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hu => exact (hq.not_dvd_one (h.trans ((hu.map f).dvd))).elim
  | h₃ a p ha hp ih =>
    rw [map_mul,hq.dvd_mul] at h
    rcases h with h|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    obtain ⟨r,hr,d,e⟩ := ih ha h
    exact ⟨r,hr,d.trans (dvd_mul_left _ _),e⟩

private lemma lift_prime [UniqueFactorizationMonoid R] [IsDomain S]
    (hq : Prime q) (inj : Function.Injective f) (clear : ∀ z, z ∈ clearable f hq) :
    ∃ p, Prime p ∧ ∀ (n : ℕ) (x : R), q ^ n ∣ f x → p ^ n ∣ x := by
  obtain ⟨a,b,hb,e⟩ := clear q
  have : f a ≠ 0 := by
    rw [e]
    exact mul_ne_zero hq.ne_zero fun h => hb (by rw [h]; exact dvd_zero _)
  obtain ⟨p,hp,ha,h⟩ := find_prime hq ((map_ne_zero_iff _ inj).mp this)
    (show q ∣ f a from ⟨_,e⟩)
  refine ⟨p,hp, fun n x hx => ?_⟩
  obtain ⟨z,hz⟩ := hx
  obtain ⟨c,d,hd,e'⟩ := clear z
  have : ¬ p ∣ b ^ n * d := by
    intro w
    have t := h.trans (map_dvd f w)
    rw [map_mul,map_pow,hq.dvd_mul] at t
    exact hb (hq.dvd_of_dvd_pow (t.resolve_right hd))
  apply hp.pow_dvd_of_dvd_mul_right n this
  apply (pow_dvd_pow_of_dvd ha n).trans
  refine ⟨c,inj ?_⟩
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,hz,e,e',mul_pow]
  ring

end

lemma curve_prime {q : B} (hq : Prime q) (hX : ¬q ∣ X) :
    ∃ p, Prime p ∧ ∀ (n : ℕ) (F : B), q ^ n ∣ curve a b F → p ^ n ∣ F := by
  let S := clearable (curve a b) hq
  have hc (r : k) : C (𝕔 r) ∈ S := by
    rw [← curve_C a b r]; apply clearable_map
  have shift (r : k) (z : B) (h : C (𝕔 r) + z ∈ S) : z ∈ S := by
    simpa using (show C (𝕔 r) + z - C (𝕔 r) ∈ S from S.sub_mem h (hc r))
  have ht : X ∈ S :=
    shift b X (by rw [← curve_X a b]; apply clearable_map)
  apply lift_prime hq (curve_injective a b)
  intro z
  induction z using bi_induction with
  | hc _ => apply hc
  | hx i =>
    apply clearable_of_mul (fun d => hX (hq.dvd_of_dvd_pow d)) (S.pow_mem ht 2)
    apply shift (a i)
    rw [← curve_x a b i]; apply clearable_map
  | ht => exact ht
  | ha _ _ h k => exact S.add_mem h k
  | hm _ _ h k => exact S.mul_mem h k

lemma fract_prime [IsDomain R] [UniqueFactorizationMonoid R]
    {q : (FractionRing R)[X]} (hq : Prime q) :
    ∃ p, Prime p ∧ ∀ (n : ℕ) (F : R[X]),
      q ^ n ∣ F.map (algebraMap R (FractionRing R)) → p ^ n ∣ F := by
  let j := algebraMap R (FractionRing R)
  have inj := IsFractionRing.injective R (FractionRing R)
  let S := clearable (mapRingHom j) hq
  have ht : X ∈ S := by
    rw [← map_X j]; exact clearable_map (f := mapRingHom j) hq X
  refine lift_prime (f := mapRingHom j) hq (map_injective _ inj) ?_
  intro z
  induction z using Polynomial.induction_on with
  | C x =>
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
    have hb' : j b ≠ 0 := (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero hb)
    refine ⟨C a,C b,?_,?_⟩
    · change ¬q ∣ (C b).map j
      rw [map_C]
      intro h
      exact hq.not_dvd_one (h.trans (((isUnit_iff_ne_zero.mpr hb').map C).dvd))
    · change (C a).map j = C (j a / j b) * (C b).map j
      rw [map_C,map_C,← map_mul,div_mul_cancel₀ _ hb']
  | add _ _ h k => exact S.add_mem h k
  | monomial _ _ h => rw [pow_succ, ← mul_assoc]; exact S.mul_mem h ht

end

private lemma poly_factor [IsDomain R] [UniqueFactorizationMonoid R] {F : R[X]}
    (h : ¬ IsUnit F) : ∃ p, Prime p ∧ p ∣ F := by
  by_cases hz : F = 0
  · exact ⟨X,prime_X,by rw [hz]; exact dvd_zero _⟩
  obtain ⟨p,hp,d⟩ := WfDvdMonoid.exists_irreducible_factor h hz
  exact ⟨p,hp.prime,d⟩

lemma fract_good [IsDomain R] [UniqueFactorizationMonoid R] [CharZero R] (F G : R[X])
    (hs : ∀ p, Prime p → ¬p ^ 2 ∣ F)
    (hc : ∀ p, Prime p → p ∣ F → ¬p ∣ G) :
    let j := algebraMap R (FractionRing R)
    (F.map j).Separable ∧ IsCoprime (F.map j) (G.map j) := by
  intro j
  constructor
  · rw [PerfectField.separable_iff_squarefree]
    intro x hx
    by_contra hn
    obtain ⟨q,hq,d⟩ := poly_factor hn
    obtain ⟨p,hp,h⟩ := fract_prime hq
    exact hs p hp (h _ _ (by rw [pow_two]; exact (mul_dvd_mul d d).trans hx))
  · apply IsRelPrime.isCoprime
    intro x hx hx'
    by_contra hn
    obtain ⟨q,hq,d⟩ := poly_factor hn
    obtain ⟨p,hp,h⟩ := fract_prime hq
    specialize h 1
    simp only [pow_one] at h
    exact hc p hp (h _ (d.trans hx)) (h _ (d.trans hx'))

structure ShearInput (a : ι → k) (b : k) (F G : B) : Prop where
  sq : Squarefree F
  rel : IsRelPrime F G
  simple : atPair a b F = 0 → atPair a b (derivative F) ≠ 0
  nonzero : atPair a b G ≠ 0

namespace ShearInput

variable {a : ι → k} {b : k} {F G : Polynomial (MvPolynomial ι k)}

private lemma curve_X_dvd (d : X ∣ curve a b F) : atPair a b F = 0 := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero] at d
  apply (map_eq_zero_iff _ (MvPolynomial.C_injective ι k)).mp
  rw [← curve_zero]
  exact d

lemma curve_sq (h : ShearInput a b F G) (q : B) (hq : Prime q) :
    ¬q ^ 2 ∣ curve a b F := by
  intro d
  by_cases ht : q ∣ X
  · have hq' := hq.irreducible.dvd_symm prime_X.irreducible ht
    have d' := (pow_dvd_pow_of_dvd hq' 2).trans d
    apply h.simple (curve_X_dvd ((dvd_pow_self _ two_ne_zero).trans d'))
    obtain ⟨U,e⟩ := d'
    apply (map_eq_zero_iff _ (MvPolynomial.C_injective ι k)).mp
    rw [← curve_derivative_zero,e]
    simp
  obtain ⟨p,hp,hw⟩ := curve_prime a b hq ht
  exact hp.not_isUnit (h.sq p (by rw [← pow_two]; exact hw _ _ d))

lemma curve_rel (h : ShearInput a b F G) (q : B) (hq : Prime q)
    (d : q ∣ curve a b F) : ¬q ∣ curve a b G := by
  intro d'
  by_cases ht : q ∣ X
  · exact h.nonzero (curve_X_dvd ((hq.irreducible.dvd_symm prime_X.irreducible ht).trans d'))
  obtain ⟨p,hp,hw⟩ := curve_prime a b hq ht
  specialize hw 1
  simp only [pow_one] at hw
  exact hp.not_isUnit (h.rel (hw _ d) (hw _ d'))

end ShearInput

lemma spread_coprime (φ : R →+* k) (F G : R[X])
    (hl : φ F.leadingCoeff ≠ 0) (hc : IsCoprime (F.map φ) (G.map φ)) :
    ∃ d, φ d ≠ 0 ∧ ∀ {S : Type} [CommRing S] (ψ : R →+* S),
      IsUnit (ψ d) → IsCoprime (F.map ψ) (G.map ψ) := by
  refine ⟨resultant F G F.natDegree (G.natDegree + 1), ?_, ?_⟩
  · obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le
      (show (G.map φ).natDegree ≤ G.natDegree + 1 from natDegree_map_le.trans (Nat.le_succ _))
    rw [← resultant_map_map, e, resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_map]
    apply mul_ne_zero (pow_ne_zero _ hl)
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ hl]
    exact resultant_ne_zero _ _ hc
  · intro S _ ψ hu
    obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant
      F G le_rfl (Nat.le_succ _) (.inr (Nat.succ_ne_zero _))
    replace e := congrArg (mapRingHom ψ) e
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul] at e
    simp only [coe_mapRingHom,map_C] at e
    obtain ⟨u,hu⟩ := hu.map C
    rw [← hu] at e
    refine ⟨(u⁻¹ : S[X]ˣ) * p.map ψ,(u⁻¹ : S[X]ˣ) * q.map ψ, ?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,mul_comm (p.map ψ),mul_comm (q.map ψ),e,Units.inv_mul]

lemma spread_separable (φ : R →+* k) (F : R[X])
    (hl : φ F.leadingCoeff ≠ 0) (hs : (F.map φ).Separable) :
    ∃ d, φ d ≠ 0 ∧ ∀ {S : Type} [CommRing S] (ψ : R →+* S),
      IsUnit (ψ d) → (F.map ψ).Separable := by
  obtain ⟨d,hd,h⟩ := spread_coprime φ F (derivative F) hl (by rw [← derivative_map]; exact hs)
  exact ⟨d,hd,fun ψ hu => by rw [Separable, derivative_map]; exact h ψ hu⟩

lemma spread_both (φ : R →+* k) (F G : R[X])
    (hl : φ F.leadingCoeff ≠ 0) (hs : (F.map φ).Separable) (hc : IsCoprime (F.map φ) (G.map φ)) :
    ∃ d, φ d ≠ 0 ∧ ∀ {S : Type} [CommRing S] (ψ : R →+* S),
      IsUnit (ψ d) → (F.map ψ).Separable ∧ IsCoprime (F.map ψ) (G.map ψ) := by
  obtain ⟨c,hc,h⟩ := spread_coprime φ F G hl hc
  obtain ⟨d,hd,h'⟩ := spread_separable φ F hl hs
  refine ⟨d*c, by rw [map_mul]; exact mul_ne_zero hd hc, ?_⟩
  intro S _ ψ hu
  rw [map_mul,IsUnit.mul_iff] at hu
  exact ⟨h' ψ hu.1,h ψ hu.2⟩

section
variable [CharZero k]

lemma ShearInput.exists_good {a : ι → k} {b : k} {F G : B} (h : ShearInput a b F G) :
    ∃ (v : ι → k) (P : B) (d : A), Associated (shear a b v F) P ∧ P.Monic ∧ MvPolynomial.eval 0 d ≠ 0 ∧
      ∀ {S : Type} [CommRing S] (ψ : A →+* S), IsUnit (ψ d) →
        (P.map ψ).Separable ∧ IsCoprime (P.map ψ) ((shear a b v G).map ψ) := by
  have hl : (curve a b F).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (curve_injective a b)).mpr h.sq.ne_zero)
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have : CharZero A := ⟨fun m n h => by
    simpa using congrArg (MvPolynomial.eval 0) h⟩
  obtain ⟨hs,hc⟩ := fract_good _ _ h.curve_sq h.curve_rel
  obtain ⟨d,hd,hg⟩ := spread_both (algebraMap A (FractionRing A)) (curve a b F) (curve a b G)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hl) hs hc
  have dn : d ≠ 0 := fun e => hd (by rw [e,map_zero])
  obtain ⟨v,hv⟩ : ∃ v, MvPolynomial.eval v ((curve a b F).leadingCoeff * d) ≠ 0 := by
    by_contra! e
    exact mul_ne_zero hl dn (MvPolynomial.funext fun v => by rw [e,map_zero])
  rw [map_mul,mul_ne_zero_iff] at hv
  obtain ⟨gs,gc⟩ := hg _ (isUnit_iff_ne_zero.mpr hv.2)
  rw [← shear_origin] at gs gc
  rw [← shear_origin] at gc
  have hu : IsUnit (shear a b v F).leadingCoeff := by
    rw [shear_leadingCoeff a b v hv.1]
    exact (isUnit_iff_ne_zero.mpr hv.1).map _
  obtain ⟨c,hc',hb⟩ := spread_both _ _ _ (hu.map (MvPolynomial.eval 0)).ne_zero gs gc
  obtain ⟨u,eu⟩ := hu
  let P := C (u⁻¹ : Aˣ).val * shear a b v F
  have e : Associated (shear a b v F) P :=
    ⟨Units.map C.toMonoidHom u⁻¹, mul_comm _ _⟩
  refine ⟨v,P,c,e,monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← eu]; exact u.inv_val),hc',?_⟩
  intro S _ ψ hψ
  obtain ⟨ps,pc⟩ := hb ψ hψ
  have d := (e.symm.map (mapRingHom ψ)).dvd
  exact ⟨ps.of_dvd d,pc.of_isCoprime_of_dvd_left d⟩

end

private lemma factor_zero [UniqueFactorizationMonoid R] (x : R →+* k)
    {f : R} (hn : f ≠ 0) (hx : x f = 0) :
    ∃ p, Irreducible p ∧ p ∣ f ∧ x p = 0 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ f hu => exact ((hu.map x).ne_zero hx).elim
  | h₃ a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at hx
    rcases hx with h|h
    · exact ⟨p,hp.irreducible,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,d,e⟩ := ih ha h
    exact ⟨q,hq,d.trans (dvd_mul_left _ _),e⟩

lemma shearInput_of_simple {a : ι → k} {b : k} (f g : B) (hf : atPair a b f = 0)
    (hd : atPair a b (derivative f) ≠ 0) (hg : atPair a b g ≠ 0) :
    ∃ F U, f = F * U ∧ atPair a b F = 0 ∧ ShearInput a b F (U * g) := by
  have ne : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨F,hF,⟨U,rfl⟩,e⟩ := factor_zero _ ne hf
  rw [derivative_mul,map_add,map_mul,map_mul,e,zero_mul,add_zero,mul_ne_zero_iff] at hd
  have h : atPair a b (U*g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd.2 hg
  refine ⟨_,_,rfl,e,hF.squarefree,hF.isRelPrime_iff_not_dvd.mpr ?_,fun _ => hd.1,h⟩
  rintro ⟨_,eq⟩; exact h (by rw [eq,map_mul,e,zero_mul])

lemma shearInput_of_away {a : ι → k} {b : k} (f : B) (hf : atPair a b f ≠ 0) :
    ∃ F, ShearInput a b F 1 ∧ ∀ {S : Type} [CommRing S] (x : B →+* S),
      IsUnit (x f) ↔ IsUnit (x F) := by
  have ne : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨F,n,hs,d,d'⟩ := exists_squarefree_dvd_pow_of_ne_zero ne
  have hF := isUnit_of_dvd_unit (map_dvd (atPair a b) d) (isUnit_iff_ne_zero.mpr hf)
  refine ⟨F, ⟨hs,isRelPrime_one_right,fun h => (hF.ne_zero h).elim,by simp⟩, ?_⟩
  intro S _ x
  exact ⟨isUnit_of_dvd_unit (map_dvd x d),
    fun h => isUnit_of_dvd_unit (map_dvd x d') (by rw [map_pow]; exact h.pow n)⟩

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
