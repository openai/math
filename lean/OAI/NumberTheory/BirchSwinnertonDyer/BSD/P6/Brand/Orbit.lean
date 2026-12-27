module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.Algebra.CharP.Lemmas

/-!
# Evaluating at torsion points

In any target ℤp-algebra we can evaluate X at x where
1+x is p-power torsion. This follows from the more general
distinguished polynomial division.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open IsLocalRing Polynomial

variable {p : Nat.Primes} {R : Type*} [CommRing R]
variable {P : Polynomial ℤ_[p.val]}

abbrev Distinguished (P : Polynomial ℤ_[p.val]) :=
  P.IsDistinguishedAt (maximalIdeal _)

private lemma compare_mk (h : Distinguished P) (Q : Polynomial ℤ_[p.val]) :
    h.algEquivQuotient (Ideal.Quotient.mk _ Q) =
      Ideal.Quotient.mk _ (Q : Λ p) := by
  simp

lemma polynomial_rep (h : Distinguished P) (a : Λ p) :
    ∃ Q : Polynomial ℤ_[p.val], (P : Λ p) ∣ a - Q := by
  obtain ⟨z,hz⟩ := h.algEquivQuotient.surjective (Ideal.Quotient.mk _ a)
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [compare_mk] at hz
  refine ⟨Q,Ideal.mem_span_singleton.mp ?_⟩
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact hz.symm

lemma polynomial_apply (f : Λ p →+* R) (Q : Polynomial ℤ_[p.val]) :
    f Q = Q.eval₂ (f.comp PowerSeries.C) (f PowerSeries.X) := by
  induction Q using Polynomial.induction_on' with
  | add Q P ih jh => simp [ih,jh]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

lemma distinguished_ext (h : Distinguished P) {f g : Λ p →+* R}
    (hp : f P = 0) (hc : ∀ a, f (PowerSeries.C a) = g (PowerSeries.C a))
    (hx : f PowerSeries.X = g PowerSeries.X) : f = g := by
  have e (Q : Polynomial ℤ_[p.val]) : f Q = g Q := by
    rw [polynomial_apply,polynomial_apply,hx,
      show f.comp PowerSeries.C = g.comp PowerSeries.C from RingHom.ext hc]
  apply RingHom.ext
  intro a
  obtain ⟨Q,b,hb⟩ := polynomial_rep h a
  rw [sub_eq_iff_eq_add.mp hb,map_add,map_add,map_mul,map_mul,
    ← e P,hp,zero_mul,zero_mul,e Q]

lemma distinguished_eval (h : Distinguished P)
    (i : ℤ_[p.val] →+* R) (x : R) (hx : P.eval₂ i x = 0) :
    ∃ f : Λ p →+* R, (∀ a, f (PowerSeries.C a) = i a) ∧ f PowerSeries.X = x := by
  let q := Ideal.span {(P : Λ p)}
  let k := Ideal.Quotient.lift (Ideal.span {P}) (eval₂RingHom i x) (by
    rintro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,coe_eval₂RingHom,hx,zero_mul])
  let f := k.comp (h.algEquivQuotient.symm.toRingHom.comp (Ideal.Quotient.mk q))

  have e (Q : Polynomial ℤ_[p.val]) : f Q = Q.eval₂ i x := by
    change k (h.algEquivQuotient.symm (Ideal.Quotient.mk _ (Q : Λ p))) = _
    rw [← compare_mk h,AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨f,fun a => by simpa using e (C a),by simpa using e X⟩

lemma torsion_poly (p : Nat.Primes) (j : ℕ) :
    Distinguished ((1 + X : Polynomial ℤ_[p.val]) ^ (p.val ^ j) - 1) := by
  let P := (1 + X : Polynomial ℤ_[p.val]) ^ (p.val ^ j) - 1
  have mon : P.Monic := by
    have h := (monic_X_pow_sub_C (1 : ℤ_[p.val]) (pow_ne_zero j p.prop.ne_zero)).comp
      (monic_X_add_C 1) (by rw [natDegree_X_add_C]; exact one_ne_zero)
    simpa [P,add_comm 1 X] using h
  have red : P.map PadicInt.toZMod = X ^ (p.val ^ j) := by
    simp [P,add_pow_char_pow]
  refine ⟨⟨?_⟩,mon⟩
  intro n hn
  change n < P.natDegree at hn
  rw [← mon.natDegree_map (f:=PadicInt.toZMod),red,natDegree_X_pow] at hn
  change P.coeff n ∈ _
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker,← coeff_map,red,coeff_X_pow]
  exact _root_.ite_eq_right hn.ne

variable (p)

lemma orbit_exists (i : ℤ_[p.val] →+* R) (ζ : R) {j : ℕ}
    (h : ζ ^ (p.val ^ j) = 1) :
    ∃ f : Λ p →+* R, (∀ a, f (PowerSeries.C a) = i a) ∧ f (1+PowerSeries.X) = ζ := by
  obtain ⟨f,hc,hx⟩ := distinguished_eval (torsion_poly p j) i (ζ-1) (by simp [eval₂_pow,h])
  exact ⟨f,hc,by simp [hx]⟩

lemma orbit_ext {f g : Λ p →+* R} {j : ℕ}
    (h : f (1+PowerSeries.X) ^ (p.val ^ j) = 1)
    (hc : ∀ a, f (PowerSeries.C a) = g (PowerSeries.C a))
    (hx : f (1+PowerSeries.X) = g (1+PowerSeries.X)) :
    f = g := by
  apply distinguished_ext (torsion_poly p j) _ hc (by simpa using hx)
  rw [polynomial_apply,eval₂_sub,eval₂_pow]
  simpa [sub_eq_zero] using h

variable (i : ℤ_[p.val] →+* R) (ζ : R) {j : ℕ} (h : ζ ^ (p.val ^ j) = 1)

def orbit : Λ p →+* R := (orbit_exists p i ζ h).choose

@[simp] lemma orbit_C (a) :
    orbit p i ζ h (PowerSeries.C a) = i a :=
  (orbit_exists p i ζ h).choose_spec.1 _

lemma orbit_one_add_X :
    orbit p i ζ h (1+PowerSeries.X) = ζ :=
  (orbit_exists p i ζ h).choose_spec.2

@[simp] lemma orbit_X :
    orbit p i ζ h PowerSeries.X = ζ-1 := by
  have e := orbit_one_add_X p i ζ h
  rw [map_add,map_one] at e
  exact eq_sub_of_add_eq' e

lemma orbit_groupLike (x) :
    orbit p i ζ h (groupLike p x).val = ζ ^ (red p j x.toAdd).val := by
  have k := orbit_one_add_X p i ζ h
  simpa only [ofAdd_toAdd,k] using
    groupLike_eval p (orbit p i ζ h) (j:=j) (by rw [k,h]) x.toAdd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
