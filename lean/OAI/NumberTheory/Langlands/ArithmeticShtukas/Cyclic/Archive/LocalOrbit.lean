module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Atlas
public import OAI.NumberTheory.Langlands.FinPlace.Relative
import OAI.ArithmeticGeometry.Langlands.CpUnram.TauNR
import OAI.NumberTheory.Langlands.Witt.FrobFixed
import Mathlib.FieldTheory.Finite.GaloisField
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Local embeddings: Frobenius orbits are big

Includes digit and residue lemmas adapted from
`LatticeModifications.FieldSetup.Scope.DictionaryProof`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  (v : AbovePrime F p)

abbrev Local := v.1.Comp →ₐ[ℚ_[p.val]] CpUnram p

lemma isometry_emb (σ : Local v) : Isometry σ :=
  isometry_of_isAlgebraic _

lemma inhabited (h : v.1.ramIdx ℚ = 1) : Nonempty (Local v) := by
  let t : v.1.Comp →ₐ[ℚ_[p.val]] QpBar p := IsAlgClosed.lift
  let τ : F →ₐ[ℚ] QpBar p := (t.toRingHom.comp (algebraMap ..)).toRatAlgHom
  have hn (x : F) : ‖τ x‖ = _ :=
    ((isometry_of_isAlgebraic t).norm_map_of_map_zero (map_zero _) _).trans
      (Place.norm_algebraMap _ _)
  exact ⟨CpUnram.tauNR v τ hn h⟩

lemma fixed (p : Nat.Primes) (x : ℚ_[p.val]) :
    Laurent.frob (algebraMap _ (CpUnram p) x) = algebraMap _ _ x :=
  (Laurent.frob_fixed_iff _).mpr ⟨x,rfl⟩

def next : Equiv.Perm (Local v) :=
  AlgEquiv.arrowCongr (AlgEquiv.refl ..) { Laurent.frob with commutes' := fixed p }

variable (σ : Local v)

lemma next_apply (x) : next v σ x = Laurent.frob (σ x) := rfl

private lemma in_fil (x : integers v.1.Comp) :
    (σ x).Fil 0 := by
  rw [Laurent.fil_iff_norm_le, Laurent.radius_coe, neg_zero, zpow_zero,
    (isometry_emb v σ).norm_map_of_map_zero (map_zero _)]
  exact x.prop

private def dig : integers v.1.Comp →+* Base p where
  toFun x := (σ x).digit 0
  map_zero' := by change (σ 0).digit _ = _; rw [map_zero, Laurent.digit_zero]
  map_one' := by change (σ 1).digit _ = _; rw [map_one, Laurent.digit_one, ite_eq_left rfl]
  map_add' x y := by
    change (σ (x.1 + y.1)).digit _ = _
    rw [map_add]
    exact (in_fil v σ x).digit_add (in_fil v σ y)
  map_mul' x y := by
    change (σ (x.1 * y.1)).digit _ = _
    rw [map_mul]
    exact (in_fil v σ x).digit_mul (in_fil v σ y)

private def digRes : resField v.1.Comp →+* Base p :=
  Ideal.Quotient.lift _ (dig v σ) (by
    intro x hx
    rw [integers.mem_maximalIdeal] at hx
    by_contra hz
    exact hx.ne (by
      rw [← (isometry_emb v σ).norm_map_of_map_zero (map_zero _),
        Laurent.norm_eq_zpow (Laurent.ord_eq_iff.mpr ⟨in_fil v σ x, hz⟩), neg_zero,
        zpow_zero]))

open Polynomial FiniteField in
private lemma finite_range {K L : Type} [Field K] [Field L] [Finite K] (f : K →+* L) :
    Set.range f = {x | x ^ Nat.card K = x} := by
  let := Fintype.ofFinite K
  ext x
  constructor
  · rintro ⟨x,rfl⟩
    rw [Set.mem_ofPred, ← map_pow, Nat.card_eq_fintype_card, pow_card]
  · intro hx
    refine (splits_X_pow_nat_card_sub_X (K := K)).mem_range_of_isRoot (i := f)
      (X_pow_card_sub_X_ne_zero _ (by exact Finite.one_lt_card)) ?_
    simpa [IsRoot, sub_eq_zero] using hx

lemma exists_res :
    ∃ f : resField v.1.Comp →+* Base p,
      Set.range f = {x | x ^ resCard v.1.Comp = x} ∧
      ∀ x : integers v.1.Comp, (σ x).digit 0 = f (IsLocalRing.residue _ x) :=
  ⟨digRes v σ, finite_range _, fun _ => rfl⟩

open Function

lemma card : resCard v.1.Comp = p.val ^ v.1.inertiaDeg ℚ := by
  rw [FinPlace.resCard_comp, FinPlace.q_eq, FinPlace.inertiaDeg_rat, v.property]

private lemma pow_period (x : resField v.1.Comp) :
    x ^ (p.val ^ minimalPeriod (next v) σ) = x := by
  obtain ⟨f,-,h⟩ := exists_res v σ
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective x
  apply f.injective
  have it (i : ℕ) :
      ((next v)^[i] σ y).digit 0 = (σ y).digit 0 ^ (p.val ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', next_apply, Laurent.digit_frob, ih, ← pow_mul, pow_succ]
  rw [map_pow, ← h, ← it, iterate_minimalPeriod]

open Polynomial FiniteField in
private lemma card_bound {K : Type} [Field K] [Finite K] {q : ℕ}
    (hq : 1 < q) (h : ∀ x : K, x ^ q = x) : Nat.card K ≤ q := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← X_pow_card_sub_X_natDegree_eq K hq]
  apply card_le_degree_of_subset_roots
  intro x _
  rw [mem_roots (X_pow_card_sub_X_ne_zero _ hq)]
  simp [IsRoot, h]

lemma period_lower : v.1.inertiaDeg ℚ ≤ minimalPeriod (next v) σ := by
  have hp := minimalPeriod_pos_of_mem_periodicPts ((next v).injective.mem_periodicPts σ)
  apply (Nat.pow_le_pow_iff_right p.property.one_lt).mp
  rw [← card]
  exact card_bound (one_lt_pow₀ p.property.one_lt hp.ne') (pow_period v σ)

lemma size_lower (h : v.1.ramIdx ℚ = 1) : v.1.inertiaDeg ℚ ≤ Nat.card (Local v) := by
  obtain ⟨τ⟩ := inhabited v h
  apply (period_lower v τ).trans
  rw [← orbit_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive
