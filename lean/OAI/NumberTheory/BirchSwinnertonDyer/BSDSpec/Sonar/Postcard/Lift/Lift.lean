module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Closure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Transfer a class test to Frobenius over ℚ in a Galois closure

The noncentral lifted test uses a fixed embedding of K into the closure.
Our rational Frobenius law already averages over conjugates.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

namespace Lift

open Module NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Places K]
  (N : Type) [Field N] [NumberField N] [Places N]

section

open Polynomial in
lemma degree_one (v : FPlace K) (h : ∀ x : 𝓞 K, x - x ^ v.p.val ∈ v.asIdeal) :
    v.q = v.p.val := by
  have hp := v.p.prop.one_lt
  refine le_antisymm ?_ ?_
  · let k := 𝓞 K ⧸ v.asIdeal
    by_contra! hlt
    rw [v.q_eq, Ideal.absNorm_apply] at hlt
    change v.p.val < Nat.card k at hlt
    have : Finite k := Nat.finite_of_card_ne_zero (ne_of_gt (lt_trans v.p.prop.pos hlt))
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card] at hlt
    have e : (X : k[X]) = X ^ v.p.val := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id ?_ ?_
      · intro x
        rw [eval_X, eval_pow, eval_X, id_eq]
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [← map_pow]
        exact Ideal.Quotient.eq.mpr (h x)
      · rwa [natDegree_X, natDegree_X_pow, max_eq_right hp.le]
    apply hp.ne
    simpa using congrArg natDegree e
  · rw [v.q_eq_p_pow]
    exact Nat.le_self_pow (v.inertiaDeg_pos ℚ).ne' _

variable {N} [IsGalois ℚ N] [Algebra K N]

lemma degree_of_extend (w : FPlace N) (σ : Gal(N/K))
    (he : σ.restrictScalars ℚ = w.frobOver ℚ) :
    (w.below K).q = w.p.val := by
  rw [← w.p_below K]
  apply degree_one
  intro x
  have h := (w.isArithFrobAt_iff _).mp (w.frobOver_spec ℚ) (algebraMap (𝓞 K) (𝓞 N) x)
  rw [w.below_rat, ← he] at h
  rw [w.asIdeal_below K, Ideal.mem_under, map_sub, map_pow, w.p_below K]
  have e : σ.restrictScalars ℚ • (algebraMap (𝓞 K) (𝓞 N)) x =
      (algebraMap (𝓞 K) (𝓞 N)) x :=
    Subtype.ext (σ.commutes x.val)
  rw [e] at h
  exact h

variable [IsGalois K N]

lemma deg_of_q (v : FPlace K) (h : v.q = v.p.val) :
    v.inertiaDeg ℚ = 1 := by
  apply Nat.pow_right_injective v.p.prop.two_le
  dsimp
  rw [pow_one, ← v.q_eq_p_pow, h]

lemma extend_degree (w : FPlace N) (h : w.ramificationIdx ℚ = 1)
    (hq : (w.below K).q = w.p.val) :
    (w.frobOver K).restrictScalars ℚ = w.frobOver ℚ := by
  have hi : w.inertiaOver ℚ = ⊥ := Subgroup.card_eq_one.mp ((w.card_inertiaOver ℚ).trans h)
  have f := w.restrictScalars_frobOver ℚ K
  rw [← w.p_below K] at hq
  rwa [deg_of_q _ hq, pow_one, hi, Subgroup.mem_bot, mul_inv_eq_one] at f

variable (L : Ext K) [Algebra L N] [IsScalarTower K L N]

omit [IsGalois ℚ N] in
lemma frob_conj (w : FPlace N) (h : w.ramificationIdx ℚ = 1) :
    IsConj (geo (standard K) L (w.below K))
      ((AlgEquiv.restrictNormalHom L) (w.frobOver K)⁻¹) := by
  let v := w.below K
  obtain ⟨a, ha⟩ := v.exists_over (w := w) rfl
  have hu : (v.over a).ramificationIdx K = 1 := by
    rw [ha]
    rw [w.ramificationIdx_tower ℚ K] at h
    exact (mul_eq_one.mp h).2
  have e := v.quotient_arithFrob_of_unramified a hu
  rw [ha] at e
  rw [← e, ← map_inv]
  change IsConj (restr L v.arithFrob⁻¹) ((GalAbs.quotient a v.arithFrob⁻¹).restrictNormal L)
  have ev (σ : Galois K) : GalAbs.quotient L.1.val σ = restr L σ := by
    ext x
    exact (GalAbs.quotient_apply L.1.val σ x).trans (σ.restrictNormal_commutes L x).symm
  rw [← ev, GalAbs.restrictNormal_quotient]
  obtain ⟨σ, hs⟩ := GalAbs.quotient_conj (a.comp (IsScalarTower.toAlgHom K L N)) L.1.val
  exact isConj_iff.mpr ⟨σ, (hs _).symm⟩

variable (N) (C : Set Gal(L/K))

def inner (x : Gal(N/K)) : ℂ :=
  if (x.restrictNormal L)⁻¹ ∈ C then 1 else 0

def probe (x : Gal(N/ℚ)) : ℂ :=
  finrank ℚ K * Function.extend (AlgEquiv.restrictScalars ℚ) (inner N L C) 0 x

section
omit [Places K] [Places N] [IsGalois ℚ N] [IsGalois K N]

lemma probe_eq (x : Gal(N/K)) :
    probe N L C (x.restrictScalars ℚ) = finrank ℚ K * inner N L C x := by
  rw [probe, (AlgEquiv.restrictScalars_injective ℚ).extend_apply]

lemma probe_zero (x : Gal(N/ℚ))
    (h : x ∉ Set.range (AlgEquiv.restrictScalars ℚ : Gal(N/K) → _)) :
    probe N L C x = 0 := by
  rw [probe, Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]

lemma probe_bound (x : Gal(N/ℚ)) :
    ‖probe N L C x‖ ≤ finrank ℚ K := by
  by_cases h : x ∈ Set.range (AlgEquiv.restrictScalars ℚ : Gal(N/K) → _)
  · obtain ⟨y, rfl⟩ := h
    rw [probe_eq, inner]
    split <;> simp
  · rw [probe_zero N L C x h, norm_zero]
    positivity

end

omit [Places K] [Places N] in
lemma mean :
    (Law.uniform Gal(N/ℚ)).expect (probe N L C) =
      (C.ncard : ℂ) / Nat.card Gal(L/K) := by
  let := Fintype.ofFinite Gal(N/ℚ)
  let := Fintype.ofFinite Gal(N/K)
  let := Fintype.ofFinite Gal(L/K)
  trans (Law.uniform Gal(N/K)).expect (inner N L C)
  · rw [Law.expect_uniform, Law.expect_uniform,
      ← Fintype.sum_of_injective _ (AlgEquiv.restrictScalars_injective ℚ) _ _
        (probe_zero N L C) (fun i ↦ (probe_eq N L C i).symm),
      ← Finset.mul_sum, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      ← finrank_mul_finrank ℚ K N]
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    have h : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ h]
  trans (Law.uniform Gal(L/K)).expect (fun x ↦ if x ∈ C then (1 : ℂ) else 0)
  · rw [← Law.map_uniform_of_bijective (Equiv.inv (Gal(L/K))).bijective,
      ← Law.map_uniform_of_surjective (AlgEquiv.restrictNormalHom L) (AlgEquiv.restrictNormalHom_surjective N),
      Law.expect_map, Law.expect_map]
    rfl
  · rw [Law.expect_uniform, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_inv_mul]
    have e : Finset.univ.filter (· ∈ C) = C.toFinset := by ext; simp
    rw [e, Set.ncard_eq_toFinset_card']

variable (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C)
include hc

def flag (p : Nat.Primes) (v : FPlace K) : ℂ :=
  if v.q = p.val ∧ geo (standard K) L v ∈ C then 1 else 0

lemma probe_frob (w : FPlace N) (h : w.ramificationIdx ℚ = 1) :
    probe N L C (w.frobOver ℚ) = finrank ℚ K * flag L C w.p (w.below K) := by
  by_cases hq : (w.below K).q = w.p.val
  · have f := frob_conj L w h
    rw [map_inv] at f
    rw [← extend_degree w h hq, probe_eq, inner, flag]
    have he : (w.frobOver K |>.restrictNormal L)⁻¹ ∈ C ↔
        geo (standard K) L (w.below K) ∈ C :=
      ⟨fun hx ↦ hc _ hx _ f.symm, fun hx ↦ hc _ hx _ f⟩
    simp only [he, and_iff_right hq]
  · rw [probe_zero, flag, _root_.ite_eq_right (mt And.left hq), mul_zero]
    rintro ⟨σ, he⟩
    exact hq (degree_of_extend w σ he)

omit hc
variable (p : Nat.Primes)

omit [IsGalois ℚ N] in
lemma above_p (w : AbovePrime N p) : w.val.p = p := by
  rw [← w.val.p_below ℚ, w.property]; rfl

variable (K) in
def overEquiv :
    (Σ v : AbovePrime K p, {w : FPlace N // w.below K = v.1}) ≃ AbovePrime N p where
  toFun x := ⟨x.2, by rw [← x.2.val.below_below ℚ K, x.2.prop, x.1.prop]⟩
  invFun w := ⟨⟨w.1.below K, (w.1.below_below ℚ K).trans w.prop⟩, w.1, rfl⟩
  left_inv := by rintro ⟨⟨v,hv⟩,w,hw⟩; change w.below K = v at hw; subst v; rfl
  right_inv _ := rfl

lemma weight (w : AbovePrime N p) :
    Nat.card (AbovePrime N p) * w.1.localDegree = finrank ℚ N := by
  have h (x : AbovePrime N p) : x.1.localDegree = w.1.localDegree := by
    obtain ⟨σ, he⟩ := FPlace.exists_smul_eq (w.prop.trans x.prop.symm)
    rw [← he, FPlace.localDegree_smul]
  have e := (ratPlace p).sum_localDegree N
  rw [FPlace.localDegree_rat, one_mul] at e
  simp_rw [h] at e
  simpa [Nat.card_eq_fintype_card] using e

omit [IsGalois ℚ N] [IsGalois K N] in
lemma sum_places (f : FPlace K → ℂ) :
    ∑ w : AbovePrime N p, (w.1.localDegree / (finrank K N : ℂ)) * f (w.1.below K) =
      ∑ v : AbovePrime K p, v.1.localDegree * f v.1 := by
  rw [← Equiv.sum_comp (overEquiv K N p), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (∑ w : {w : FPlace N // w.below K = v.1},
    (w.1.localDegree / (finrank K N : ℂ)) * f (w.1.below K)) = _
  have hv (w : {w : FPlace N // w.below K = v.1}) := w.property
  simp_rw [hv]
  have h : (finrank K N : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, v.1.sum_localDegree N, Nat.cast_mul,
    mul_div_cancel_right₀ _ h]

lemma unram_expect (w : FPlace N) (hu : w.ramificationIdx ℚ = 1) (f : Gal(N/ℚ) → ℂ) :
    (w.frobDist ℚ 1).expect f = f (w.frobOver ℚ) := by
  have e : w.inertiaOver ℚ = ⊥ := Subgroup.card_eq_one.mp ((w.card_inertiaOver ℚ).trans hu)
  let := Fintype.ofFinite (⊥ : Subgroup Gal(N/ℚ))
  rw [FPlace.frobDist, e, zpow_one, Law.expect_coset, Fintype.sum_unique]
  simp [show (default : (⊥ : Subgroup Gal(N/ℚ))) = 1 from Subsingleton.elim ..]

lemma flag_sum : (∑ v : AbovePrime K p, flag L C p v.1) = classSeq L C p := by
  unfold flag classSeq
  let B : Set (FPlace K) := {v | v.q = p.val ∧ v.p.val = p.val ∧ geo (standard K) L v ∈ C}
  let U := Finset.univ.filter (fun v : AbovePrime K p ↦ v.1.q = p.val ∧ geo (standard K) L v.1 ∈ C)
  let emb : AbovePrime K p ↪ FPlace K := ⟨Subtype.val, Subtype.val_injective⟩
  have e : B = U.map emb := by
    ext v
    rw [Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨h, hp, hc'⟩
      exact ⟨⟨v, v.below_rat.trans (congrArg ratPlace (Subtype.ext hp))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hc'⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨_, h, hc'⟩ := Finset.mem_filter.mp hw
      exact ⟨h, congrArg Subtype.val (above_p K p w), hc'⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (U.card : ℂ) = (B.ncard : ℂ)
  rw [e, Set.ncard_coe_finset, Finset.card_map]

include hc

theorem probe_expect (hu : ¬(p : ℤ) ∣ discr N) (hu' : ¬(p : ℤ) ∣ discr K) :
    (frobLaw N p 1).expect (probe N L C) = classSeq L C p := by
  rw [expect_frobLaw, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum]
  refine Eq.trans ?_ ((sum_places N p (flag L C p)).trans ?_)
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw := w.1.ramificationIdx_eq_one_of_not_dvd_discr (by rw [above_p N p w]; exact hu)
    rw [unram_expect N w.1 hw, probe_frob N L C hc w.1 hw,
      above_p N p w, ← mul_assoc]
    congr 1
    have h1 : (finrank K N : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    have h2 : (Nat.card (AbovePrime N p) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [eq_div_iff h1, mul_assoc, inv_mul_eq_iff_eq_mul₀ h2]
    rw [← Nat.cast_mul, finrank_mul_finrank, ← Nat.cast_mul, weight]
  · rw [← flag_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : v.1.q = p.val
    · rw [v.1.localDegree_eq,
        v.1.ramificationIdx_eq_one_of_not_dvd_discr (by rw [above_p K p v]; exact hu'),
        deg_of_q v.1 (by rw [above_p K p v]; exact h)]
      norm_num
    · simp [flag, h]

end

public theorem exists_probe [IsGalois ℚ N] (L : Ext K) [Algebra L N]
    (C : Set Gal(L/K)) (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) :
    ∃ d : Gal(N/ℚ) → ℂ, (∀ x, ‖d x‖ ≤ finrank ℚ K) ∧
      (Law.uniform Gal(N/ℚ)).expect d = (C.ncard : ℂ) / Nat.card Gal(L/K) ∧
      ∀ p : Nat.Primes, ¬(p : ℤ) ∣ discr N → ¬(p : ℤ) ∣ discr K →
      (frobLaw N p 1).expect d = classSeq L C p := by
  let : Algebra K N := ((algebraMap L N).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq' rfl
  have := IsGalois.tower_top_of_isGalois ℚ K N
  exact ⟨_, probe_bound N L C, mean N L C, probe_expect N L C hc⟩

end Lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
