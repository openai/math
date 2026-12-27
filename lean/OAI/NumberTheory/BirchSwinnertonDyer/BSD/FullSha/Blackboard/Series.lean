module
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Nil evaluation of multivariate power series
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open scoped BigOperators
section

open MvPowerSeries

variable {σ R S : Type} [CommRing R] [CommRing S] [Finite σ]

/-- Augmentation ideal in multivariate power series. -/
abbrev aug : Ideal (MvPowerSeries σ R) := .span (.range X)

/- The short `ha` subproof in `mem_aug_pow_iff` adapts (with changes) code
from the `MvPowerSeries` adic completeness instance in
`Mathlib.RingTheory.AdicCompletion.Completeness`. Credit notice for
that source (not authorship of this file); source license copy
`LICENSE` at the repository root:

Copyright (c) 2026 Bingyu Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
lemma mem_aug_pow_iff {f : MvPowerSeries σ R} {j : ℕ} :
    f ∈ aug ^ j ↔ ∀ a : σ →₀ ℕ, a.degree < j → coeff a f = 0 := by
  let e := (toAdicCompletionAlgEquiv σ R).toRingEquiv
  let I := MvPolynomial.idealOfVars σ R
  have ha : Ideal.map e aug = I.map (algebraMap ..) := by
    dsimp [aug, I, e]
    simp_rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    ext1
    simp [AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X, toAdicCompletion_coe]
  rw [← Ideal.comap_map_of_bijective e e.bijective (I := aug ^ j), Ideal.mem_comap,
    Ideal.map_pow, ha, ← Ideal.map_pow]
  trans e f ∈ (AdicCompletion.eval I _ j).ker
  · rw [← AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ R),
      Ideal.smul_top_eq_map]
    rfl
  rw [LinearMap.mem_ker, AdicCompletion.eval_apply]
  change ((toAdicCompletion σ R) f).val j = 0 ↔ _
  rw [toAdicCompletion_apply_eq_mk_truncTotal, Ideal.Quotient.eq_zero_iff_mem]
  change truncTotal j f ∈ (I ^ j * ⊤) ↔ _
  rw [Ideal.mul_top, MvPolynomial.mem_pow_idealOfVars_iff]
  simp only [MvPolynomial.mem_support_iff]
  constructor
  · intro h a ha
    by_contra e
    exact (h a (by rwa [coeff_truncTotal _ ha])).not_gt ha
  · intro h a ha
    by_contra! l
    rw [coeff_truncTotal _ l, h _ l] at ha
    exact ha rfl


lemma mem_aug_iff {f : MvPowerSeries σ R} : f ∈ aug ↔ constantCoeff f = 0 := by
  rw [← pow_one (aug : Ideal (MvPowerSeries σ R)), mem_aug_pow_iff]
  simp [Finsupp.degree_eq_zero_iff]

lemma aug_eq_ker : aug = RingHom.ker (constantCoeff : MvPowerSeries σ R →+* R) := by
  ext; rw [mem_aug_iff, RingHom.mem_ker]

omit [Finite σ] in
lemma X_mem_aug (i : σ) : X i ∈ (aug : Ideal (MvPowerSeries σ R)) :=
  Ideal.subset_span ⟨i,rfl⟩

/-- Multiindices of polynomials of degree less than j. -/
abbrev BoundIdx (σ : Type) (j : ℕ) := {a : σ →₀ ℕ // a.degree < j}

instance (j : ℕ) : Fintype (BoundIdx σ j) :=
  ((Finsupp.finite_of_degree_le j).subset
    (show {a : σ →₀ ℕ | a.degree < j} ⊆ _ from fun _ h => Nat.le_of_lt h)).fintype

abbrev Idx (g j : ℕ) := BoundIdx (Fin g) j

lemma sub_trunc_mem (f : MvPowerSeries σ R) (j : ℕ) :
    f - ∑ a : BoundIdx σ j, monomial a.val (coeff a.val f) ∈ aug ^ j := by
  classical
  rw [mem_aug_pow_iff]
  intro a ha
  rw [_root_.map_sub, map_sum, Finset.sum_eq_single (⟨a,ha⟩ : BoundIdx σ j)]
  · simp
  · intro b _ h
    have : a ≠ b.val := fun e => h (Subtype.ext e.symm)
    simp [coeff_monomial, this]
  · simp


lemma card_idx {g j : ℕ} (hj : 0 < j) :
    Fintype.card (Idx g j) = (g+j-1).choose g := by
  let T := (Finset.univ : Finset (Option (Fin g))).finsuppAntidiag (j-1)
  have h (a : Option (Fin g) →₀ ℕ) :
      a ∈ T ↔ a none + a.some.degree = j - 1 := by
    simp [T, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum,
      Fintype.sum_option]
  let e : Idx g j ≃ T :=
    { toFun := fun b =>
        ⟨Finsupp.optionElim (j - 1 - b.val.degree) b.val, by
          rw [h]
          simp [Nat.sub_add_cancel (Nat.le_sub_one_of_lt b.prop)]⟩
      invFun := fun a => ⟨a.val.some, by
        have := (h a.val).mp a.prop
        omega⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by
        dsimp only
        rw [← (h a.val).mp a.prop]
        simp) }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    show g+1+(j-1)-1 = g+j-1 by omega]
  rw [← Nat.choose_symm (show j-1 ≤ g+j-1 by omega)]
  congr 1; omega


omit [Finite σ] in
lemma map_aug_pow {k : ℕ} (φ : MvPowerSeries σ R →+* S)
    {I : Ideal S} (h : ∀ i, φ (X i) ∈ I) {f} (hf : f ∈ aug ^ k) :
    φ f ∈ I ^ k := by
  have q : aug.map φ ≤ I := Ideal.map_le_iff_le_comap.mpr
    (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i))
  apply (pow_le_pow_left' q k)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem φ hf

omit [Finite σ] in
lemma monomial_C (a : σ →₀ ℕ) (r : R) :
    monomial a r = C r * (a.prod fun i n => X i ^ n) := by
  rw [← monomial_one_eq]
  conv_lhs => rw [← mul_one r]
  rw [← smul_eq_mul, map_smul, Algebra.smul_def]
  rfl

lemma map_sum_eq (φ : MvPowerSeries σ R →+* S)
    {I : Ideal S} {j : ℕ} (hI : I ^ j = 0) (h : ∀ i, φ (X i) ∈ I)
    (f : MvPowerSeries σ R) :
    φ f = ∑ a : BoundIdx σ j, φ (C (coeff a.val f)) *
      (a.val.prod fun i n => φ (X i) ^ n) := by
  have he := map_aug_pow φ h (sub_trunc_mem f j)
  rw [hI, Ideal.zero_eq_bot, Submodule.mem_bot, _root_.map_sub, sub_eq_zero] at he
  rw [he]
  simp only [monomial_C, map_sum, _root_.map_mul, Finsupp.prod,
    map_prod, _root_.map_pow]


lemma exists_nilEval (g : R →+* S) (x : σ → S)
    {I : Ideal S} (hI : IsNilpotent I) (h : ∀ i, x i ∈ I) :
    ∃ φ : MvPowerSeries σ R →+* S, (∀ r, φ (C r) = g r) ∧ ∀ i, φ (X i) = x i := by
  obtain ⟨j,hj⟩ := hI
  let J := MvPolynomial.idealOfVars σ R
  let e := MvPolynomial.eval₂Hom g x
  have eC (r : R) : e (MvPolynomial.C r) = g r := by simp [e]
  have eX (i : σ) : e (MvPolynomial.X i) = x i := by simp [e]
  have he : J.map e ≤ I := Ideal.map_le_iff_le_comap.mpr
    (Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      change e _ ∈ I
      rw [eX]
      apply h))
  let f := Ideal.Quotient.lift (J ^ j) e fun a ha => by
    have hle : (J ^ j).map e ≤ ⊥ := by
      rw [Ideal.map_pow]
      exact (pow_le_pow_left' he j).trans_eq hj
    exact hle (Ideal.mem_map_of_mem e ha)
  let φ := f.comp (truncTotalAlgHom σ R j).toRingHom
  have app (p : MvPolynomial σ R) : φ p = e p := by
    change f ((truncTotalAlgHom σ R j) (algebraMap _ _ p)) = _
    rw [AlgHom.commutes]
    rfl
  exact ⟨φ, fun r => by rw [← MvPolynomial.coe_C, app, eC],
    fun i => by rw [← MvPolynomial.coe_X, app, eX]⟩


/-- Evaluate at nilpotents. -/
def nilEval (g : R →+* S) (x : σ → S)
    {I : Ideal S} (hI : IsNilpotent I) (h : ∀ i, x i ∈ I) : MvPowerSeries σ R →+* S :=
  (exists_nilEval g x hI h).choose

variable (g : R →+* S) (x : σ → S) {I : Ideal S} (hI : IsNilpotent I) (h : ∀ i, x i ∈ I)

@[simp] lemma nilEval_C (r : R) : nilEval g x hI h (C r) = g r :=
  (exists_nilEval g x hI h).choose_spec.1 _

@[simp] lemma nilEval_X (i : σ) : nilEval g x hI h (X i) = x i :=
  (exists_nilEval g x hI h).choose_spec.2 _

lemma ext_nil {φ ψ : MvPowerSeries σ R →+* S} (hI : IsNilpotent I)
    (hn : ∀ i, φ (X i) ∈ I) (hC : ∀ r, φ (C r) = ψ (C r))
    (hX : ∀ i, φ (X i) = ψ (X i)) : φ = ψ := by
  obtain ⟨j, hj⟩ := hI
  refine RingHom.ext fun f => ?_
  rw [map_sum_eq φ hj hn, map_sum_eq ψ hj (by simpa only [←hX])]
  simp only [hC, hX]


end

section One

open PowerSeries

variable {R S : Type} [CommRing R] [CommRing S]

lemma map_sum_eq1 (φ : PowerSeries R →+* S)
    {j : ℕ} (h : φ X ^ j = 0) (f : PowerSeries R) :
    φ f = ∑ i ∈ Finset.range j, φ (C (coeff i f)) * φ X ^ i := by
  have hd : X ^ j ∣ f - ∑ i ∈ Finset.range j, C (coeff i f) * X ^ i := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [_root_.map_sub, map_sum]
    simp [hm]
  replace hd := map_dvd φ hd
  rw [_root_.map_pow, h, zero_dvd_iff, _root_.map_sub, sub_eq_zero, map_sum] at hd
  simpa only [_root_.map_mul, _root_.map_pow] using hd

lemma ext_nil1 {φ ψ : PowerSeries R →+* S} (hn : IsNilpotent (φ X))
    (hC : ∀ r, φ (C r) = ψ (C r)) (hX : φ X = ψ X) : φ = ψ := by
  obtain ⟨_,hj⟩ := hn
  refine RingHom.ext fun f => ?_
  rw [map_sum_eq1 φ hj, map_sum_eq1 ψ (hX ▸ hj)]
  simp only [hC,hX]

lemma nil_ideal {x : S} (h : IsNilpotent x) :
    IsNilpotent (Ideal.span {x}) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j, by simp [Ideal.span_singleton_pow, hj]⟩


def nilEval1 (g : R →+* S) (x : S) (hx : IsNilpotent x) : PowerSeries R →+* S :=
  nilEval g (fun _ => x) (nil_ideal hx) (fun _ => Ideal.subset_span (by simp))

@[simp] lemma nilEval1_C (g : R →+* S) (x : S) (hx : IsNilpotent x) (r : R) :
    nilEval1 g x hx (C r) = g r := nilEval_C ..

@[simp] lemma nilEval1_X (g : R →+* S) (x : S) (hx : IsNilpotent x) :
    nilEval1 g x hx X = x := nilEval_X ..

end One

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
