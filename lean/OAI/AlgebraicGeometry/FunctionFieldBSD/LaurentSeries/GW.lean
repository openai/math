module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Weak

/-!
# Global weak base: structure and operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Function
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open Crystal

variable (p : ℕ)

namespace GW

lemma dense : Dense p (of p) := dense_weak p ⊥

instance : IsHausdorff (powerIdeal p (GW p)) (GW p) :=
  inferInstanceAs (IsHausdorff (powerIdeal p (DaggerRing p (LaurentPolynomial ℤ)))
    (DaggerRing p (LaurentPolynomial ℤ)))

lemma wc : WC p (GW p) :=
  (Weak.weaklyComplete p ⊥).mono bot_le

lemma dagFinite : DagFinite p (GW p) :=
  ⟨LaurentPolynomial ℤ, inferInstance, (inferInstance : Algebra.FiniteType ℤ (LaurentPolynomial ℤ)),
    RingHom.id _, surjective_id⟩

lemma regular [NeZero p] : IsRegular (p:GW p) :=
  Weak.isRegular p ⊥ (regular_G (IsRegular.of_ne_zero (by exact_mod_cast NeZero.ne p)))

end GW

lemma reduction_rGW : Reduction p (rGW p) :=
  reduction_weak_one ⊥ (reduction_Gmap
    ⟨ZMod.ringHom_surjective _, fun {_} => ZMod.intCast_zmod_eq_zero_iff_dvd ..⟩)

def σGW : GW p →+* GW p :=
  Weak.map p (Gσ p (.id ℤ)) bot_le

lemma σGW_of (x : LaurentPolynomial ℤ) :
    σGW p (GW.of p x) = GW.of p (Gσ p (.id ℤ) x) :=
  Weak.map_inWeak p _ bot_le x

def δGW : Derivation ℤ (GW p) (GW p) :=
  weakD p (S := ⊥) Gδ (by
    intro x hx
    obtain ⟨z,rfl⟩ := Subring.mem_bot.mp hx
    erw [Derivation.map_intCast]
    exact zero_mem _)

lemma δGW_of (x : LaurentPolynomial ℤ) :
    δGW p (GW.of p x) = GW.of p (Gδ x) := weakD_in ..

lemma δGW_σ [NeZero p] : ∀ x, δGW p (σGW p x) = p * σGW p (δGW p x) := by
  refine (GW.dense p).ext (by simp) (by simp [mul_add]) ?_
  intro x
  rw [σGW_of, δGW_of, δGW_of, σGW_of, Gδ_σ, map_mul, map_natCast]

lemma rGW_δ : ∀ x, rGW p (δGW p x) = Gδ (rGW p x) := by
  have := haus_zero (reduction_rGW p).kill
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [δGW_of, rGW_of, rGW_of, Gmap_δ]

variable [Fact p.Prime]

lemma frob_σGW : FrobLift p (σGW p) := by
  suffices e : ∀ x, rGW p (σGW p x) = Gσ p (frobenius (ZMod p) p) (rGW p x) by
    intro x
    rw [← (reduction_rGW p).eq_iff, e, Gσ_frobenius, map_pow]
  have := haus_zero (reduction_rGW p).kill
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [σGW_of, rGW_of, rGW_of]
  exact Gmap_σ p (by simp) x

namespace GW

variable {p}

lemma coeff_add (x y : GW p) (i : ℤ) :
    (x+y).coeff i = x.coeff i + y.coeff i :=
  map_add (coeffAdd p i) x y

lemma coeff_zero (i : ℤ) : (0 : GW p).coeff i = 0 :=
  map_zero (coeffAdd p i)

lemma coeff_natMul (n : ℕ) (x : GW p) (i : ℤ) :
    (n * x).coeff i = n * x.coeff i := by
  simpa only [coeff, nsmul_eq_mul] using map_nsmul (coeffAdd p i) n x

end GW

lemma coeff_rGWn (n : ℕ) (x : GW p) (i : ℤ) :
    (rGWn p n x).coeff i = ModPower.mk p n (x.coeff i) := by
  have := haus_pow (ModPower.pow_eq_zero p ℤ_[p] n)
  revert x
  refine (GW.dense p).ext (fun _ _ => by rw [map_add]; rfl)
    (fun _ _ => by rw [GW.coeff_add, map_add]) ?_
  intro x
  rw [rGWn_of, coeff_Gmap, GW.coeff_of, map_intCast]
  rfl

lemma rGWn_σ (n : ℕ) :
    ∀ x, rGWn p n (σGW p x) = Gσ p (.id _) (rGWn p n x) := by
  have := haus_pow (ModPower.nil_of_hom
    (LaurentPolynomial.C (R := ModPower p ℤ_[p] n)))
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [σGW_of, rGWn_of, rGWn_of]
  apply Gmap_σ; intro; rfl

section
open LaurentPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_teichU (f : R →+* S) (a : Rˣ) :
    Units.map (WittVector.map f).toMonoidHom (teichU p a) = teichU p (Units.map f.toMonoidHom a) :=
  Units.ext (WittVector.map_teichmuller p f _)

variable [CharP R p] [PerfectRing R p]

lemma GW.evalTeich_σ (a : Rˣ) :
    ∀ x, evalTeich p a (σGW p x) = evalTeich p (a ^ p) x := by
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [σGW_of, evalTeich_of, evalTeich_of]
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | C_mul_T =>
    rw [← single_eq_C_mul_T, Gσ_single, eval₂_single, eval₂_single]
    simp [teichU, zpow_mul]

lemma GW.map_evalTeich [CharP S p] [PerfectRing S p] (f : R →+* S) (a : Rˣ) :
    ∀ x, WittVector.map f (evalTeich p a x) = evalTeich p (Units.map f.toMonoidHom a) x := by
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [evalTeich_of, evalTeich_of, map_eval₂, ← map_teichU,
    Subsingleton.elim ((WittVector.map f).comp (Int.castRingHom _))
      (Int.castRingHom (WittVector p S))]

lemma GW.frob_evalTeich (a : Rˣ) (x : GW p) :
    WittVector.frobenius (evalTeich p a x) = evalTeich p a (σGW p x) := by
  have : Units.map (frobenius R p).toMonoidHom a = a ^ p := Units.ext (Units.val_pow_eq_pow_val ..).symm
  rw [WittVector.frobenius_eq_map_frobenius, map_evalTeich, this, evalTeich_σ]

lemma GW.constantCoeff_evalTeich (a : Rˣ) (f : ZMod p →+* R) :
    ∀ x, WittVector.constantCoeff (evalTeich p a x) = eval₂ f a (rGW p x) := by
  have := haus_zero (CharP.cast_eq_zero R p)
  refine (GW.dense p).ext (by intros; simp only [map_add]) (by simp) ?_
  intro x
  have e : Units.map WittVector.constantCoeff.toMonoidHom (teichU p a) = a :=
    Units.ext (WittVector.teichmuller_coeff_zero p a.val)
  rw [evalTeich_of, rGW_of, map_eval₂, eval₂_Gmap, e]
  congr 2
  exact Subsingleton.elim _ _

lemma GW.mk_evalTeich (n : ℕ) (a : Rˣ)
    (f : ModPower p ℤ_[p] n →+* ModPower p (WittVector p R) n) :
    ∀ x, ModPower.mk p n (evalTeich p a x) =
      eval₂ f (Units.map (ModPower.mk p n).toMonoidHom (teichU p a)) (rGWn p n x) := by
  have := haus_pow (ModPower.pow_eq_zero p (WittVector p R) n)
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [evalTeich_of, map_eval₂, rGWn_of, eval₂_Gmap]
  congr 2
  exact Subsingleton.elim _ _

end

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
