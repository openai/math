module

public import OAI.RingTheory.Frobenius.PBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerPower
import OAI.RingTheory.Frobenius.PartialDerivative
import OAI.RingTheory.Frobenius.Reindex
import Mathlib.Algebra.CharP.Basic

/-!
# Unit p-bases of size one

We reuse the p-basis theory from OAI.RingTheory.Frobenius, adding a few
convenient formulas for the case of a single unit basis element.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open OAI.RingTheory OAI.RingTheory.Frobenius Function

variable {R S : Type*} [CommRing R] [CommRing S]

structure PB (p : ℕ) (t : R) : Prop where
  unit : IsUnit t
  char : (p : R) = 0
  basis : IsPBasis p (fun _ : Unit => t)

namespace PB

variable {p : ℕ} [Fact p.Prime] {t : R} {t' : S}
  (h : PB p t)
include h

lemma charP [Nontrivial R] : CharP R p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr h.char

lemma exp : IsFrobeniusExponent R p := by
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ _ => Subsingleton.elim ..⟩
  have := h.charP
  infer_instance

lemma reduced : IsReduced R := h.basis.isReduced
lemma pow_injective : Injective (fun x : R => x ^ p) := h.basis.independent.pow_injective

def coeff : R ≃+ (Fin p → R) :=
  have := h.exp
  h.basis.coeffEquiv.trans (.arrowCongr (Equiv.funUnique ..) (.refl R))

lemma coeff_apply (x : R) (i : Fin p) : h.coeff x i = h.basis.coeff x (fun _ => i) := rfl

lemma coeff_symm (c : Fin p → R) : h.coeff.symm c = ∑ i, c i ^ p * t ^ i.val :=
  pSum_of_unique (fun _ : Unit => t) (fun e => c (e ()))

lemma expand (x : R) : ∑ i, h.coeff x i ^ p * t ^ i.val = x := by
  rw [← h.coeff_symm, AddEquiv.symm_apply_apply]

lemma coeff_pow_mul (x y : R) : h.coeff (x ^ p * y) = x • h.coeff y :=
  funext fun _ => congrFun (h.basis.coeff_pow_mul x y) _

lemma coeff_map (f : R →+* S) (h' : PB p t') (e : f t = t') (x : R) (i : Fin p) :
    h'.coeff (f x) i = f (h.coeff x i) := by
  subst t'
  exact (h.basis.map_coeff f h'.basis x _).symm

lemma coeff_mono (i : Fin p) (x : R) :
    h.coeff (x ^ p * t ^ i.val) = Pi.single i x := by
  apply h.coeff.symm.injective
  rw [AddEquiv.symm_apply_apply, h.coeff_symm, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne, zero_pow (NeZero.ne p), zero_mul]
  · simp

lemma coeff_pow (x : R) : h.coeff (x ^ p) = Pi.single 0 x := by
  simpa using h.coeff_mono 0 x

/-- Root coefficient of the constant monomial. -/
def π : R →+ R where
  toFun x := h.coeff x 0
  map_zero' := by simp
  map_add' := by simp

lemma π_apply (x : R) : h.π x = h.coeff x 0 := rfl

lemma π_pow_mul (x y : R) : h.π (x ^ p * y) = x * h.π y :=
  congrFun (h.coeff_pow_mul x y) _

@[simp] lemma π_pow (x : R) : h.π (x ^ p) = x := by
  rw [π_apply, h.coeff_pow, Pi.single_eq_same]

@[simp] lemma π_one : h.π 1 = 1 := by simpa using h.π_pow 1

lemma π_map (f : R →+* S) (h' : PB p t') (e : f t = t') (x : R) :
    h'.π (f x) = f (h.π x) := h.coeff_map f h' e x 0

lemma exists_δ : ∃ D : Derivation ℤ R R, D t = t := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, Subsingleton.elim ..⟩
  have := h.charP
  obtain ⟨D, hD⟩ := (h.basis.evals_bijective (.id R)).surjective (fun _ => t)
  let E : R →+ R := AddMonoidHom.mk' D (map_add D)
  exact ⟨.mk' E.toIntLinearMap (fun x y => by
    change D (x*y) = x * D y + y * D x
    rw [D.leibniz, mul_comm y]; rfl), congrFun hD ()⟩

/-- Euler derivation. -/
def δ : Derivation ℤ R R := h.exists_δ.choose

@[simp] lemma δ_t : h.δ t = t := h.exists_δ.choose_spec

omit h in
private def asDer (D : Derivation ℤ R R) : AbsoluteDerivation (.id R) :=
  ⟨D, map_add D, fun x y => by
    rw [D.leibniz, mul_comm (D x)]
    rfl⟩

lemma commute (f : R →+* S) (D : Derivation ℤ R R) (E : Derivation ℤ S S)
    (e : E (f t) = f (D t)) (x : R) :
    E (f x) = f (D x) := by
  cases subsingleton_or_nontrivial R
  · rwa [Subsingleton.elim x t]
  have := h.charP
  have h' : (AbsoluteDerivation.precomp (.id S) f (asDer E) : AbsoluteDerivation f) = AbsoluteDerivation.postcomp f _ (asDer D) :=
    h.basis.spanning.evals_injective f (funext fun _ => e)
  exact DFunLike.congr_fun h' x

lemma δ_map (f : R →+* S) (h' : PB p t') (e : f t = t') (x : R) :
    h'.δ (f x) = f (h.δ x) :=
  h.commute f _ _ (by rw [h.δ_t, e, h'.δ_t]) x

lemma eq_δ {D : Derivation ℤ R R} (e : D t = t) : D = h.δ :=
  Derivation.ext (h.commute (.id _) h.δ D (e.trans h.δ_t.symm))

@[simp] lemma δ_frobIter : h.δ.frobIter p h.char = h.δ :=
  h.eq_δ (show h.δ^[p] t = t from iterate_fixed h.δ_t p)

@[simp] lemma δ_iterate_p (x : R) : h.δ^[p] x = h.δ x :=
  DFunLike.congr_fun h.δ_frobIter x

lemma δ_t_pow (n : ℕ) : h.δ (t ^ n) = n * t ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [h.δ.leibniz_pow, h.δ_t, smul_eq_mul, Nat.succ_sub_one, ← pow_succ, nsmul_eq_mul]

@[simp] lemma δ_pow (x : R) : h.δ (x ^ p) = 0 := by
  rw [h.δ.leibniz_pow, nsmul_eq_mul, h.char, zero_mul]

lemma coeff_δ (x : R) (i : Fin p) : h.coeff (h.δ x) i = i.val * h.coeff x i := by
  let c (i : Fin p) := i.val * h.coeff x i
  suffices h.coeff (h.δ x) = c from congrFun this i
  apply h.coeff.symm.injective
  rw [AddEquiv.symm_apply_apply, h.coeff_symm]
  conv_lhs => rw [← h.expand x, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := h.exp
  have eq : (n.val : R)^p = n.val := map_natCast (frobeniusPower R p) n.val
  rw [h.δ.leibniz, h.δ_pow, smul_zero, add_zero, smul_eq_mul, h.δ_t_pow, mul_left_comm]
  unfold c
  rw [mul_pow, eq, mul_assoc]

@[simp] lemma π_δ (x : R) : h.π (h.δ x) = 0 := by simp [π_apply, coeff_δ]

lemma δ_eq_zero_iff (x : R) : h.δ x = 0 ↔ ∃ y, y ^ p = x := by
  refine ⟨fun e => ?_, by rintro ⟨_, rfl⟩; rw [h.δ_pow]⟩
  cases subsingleton_or_nontrivial R
  · exact ⟨x, Subsingleton.elim ..⟩
  have := h.charP
  refine (h.basis.partialDerivative_all_zero_iff _).mp fun i => ?_
  have eq : asDer h.δ = t • h.basis.partialDerivative i := by
    refine h.basis.spanning.evals_injective _ (funext fun _ => ?_)
    change h.δ t = t * h.basis.partialDerivative i t
    rw [h.δ_t, show h.basis.partialDerivative i t = 1 from h.basis.partialDerivative_self i, mul_one]
  exact (h.unit.mul_right_eq_zero).mp ((DFunLike.congr_fun eq x).symm.trans e)

lemma π_of_δ_eq_zero {x : R} (e : h.δ x = 0) : h.π x ^ p = x := by
  obtain ⟨y,rfl⟩ := (h.δ_eq_zero_iff x).mp e
  rw [h.π_pow]

lemma δ_iterate (x : R) : h.δ^[p-1] x = x - h.π x ^ p := by
  have hp := (Fact.out (p := p.Prime)).two_le
  have e : h.δ (x - h.δ^[p-1] x) = 0 := by
    rw [map_sub, ← iterate_succ_apply' h.δ, show (p-1).succ = p by omega,
        h.δ_iterate_p, sub_self]
  have hz : h.π (h.δ^[p-1] x) = 0 := by
    rw [show p-1 = p-2+1 by omega, iterate_succ_apply', h.π_δ]
  have he := h.π_of_δ_eq_zero e
  rw [map_sub, hz, sub_zero] at he
  rw [he, sub_sub_cancel]

end PB
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
