module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Symplectic geometry – basic linear API
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Module
open Function (Injective Surjective Bijective RightInverse)

variable {E F G T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Abbreviation to reduce elaboration time, e.g. for section variables. -/
abbrev Lin (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

variable {Ω Ω' : Bil E} {σ σ' : Bil F} {τ : Bil G}
  {A : Lin E F} {B : Lin F G}

theorem bil_ext (h : ∀ x y, Ω x y = Ω' x y) : Ω = Ω' :=
  ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext (h x)

section
variable [FiniteDimensional ℝ E]

theorem isInvertible_of_injective [FiniteDimensional ℝ F]
    (hi : Injective A) (hd : finrank ℝ E = finrank ℝ F) :
    A.IsInvertible := by
  have hi : Injective A.toLinearMap := hi
  let e := LinearEquiv.ofBijective A.toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

variable (E F)

theorem finrank_clm : finrank ℝ (E →L[ℝ] F) = finrank ℝ E * finrank ℝ F := by
  let e : (E →ₗ[ℝ] F) ≃ₗ[ℝ] E →L[ℝ] F := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq, finrank_linearMap]

theorem finrank_dual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [finrank_clm, finrank_self, mul_one]

end

/-! ### Pullback and preservation -/

theorem preserves_pull (σ : Bil F) (A : E →L[ℝ] F) : Preserves (pull σ A) σ A :=
  preserves_iff.mpr rfl

theorem preserves_id (Ω : Bil E) : Preserves Ω Ω (.id ℝ E) := fun _ _ => rfl
theorem preserves_one (Ω : Bil E) : Preserves Ω Ω 1 := preserves_id _

@[simp] theorem pull_id (Ω : Bil E) : pull Ω (.id ℝ E) = Ω := (preserves_id Ω).pull_eq
@[simp] theorem pull_one (Ω : Bil E) : pull Ω 1 = Ω := (preserves_one Ω).pull_eq

theorem Preserves.comp (hB : Preserves σ τ B) (hA : Preserves Ω σ A) :
    Preserves Ω τ (B ∘L A) := fun x y => (hB _ _).trans (hA x y)

theorem pull_comp (τ : Bil G) (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    pull τ (B ∘L A) = pull (pull τ B) A :=
  ((preserves_pull τ B).comp (preserves_pull _ A)).pull_eq

theorem Preserves.of_comp_left (hB : Preserves σ τ B) (hBA : Preserves Ω τ (B ∘L A)) :
    Preserves Ω σ A := fun x y => (hB _ _).symm.trans (hBA x y)

theorem Preserves.of_comp_right (hA : Preserves Ω σ A) (ha : Surjective A)
    (hBA : Preserves Ω τ (B ∘L A)) : Preserves σ τ B := by
  rintro x y
  obtain ⟨x, rfl⟩ := ha x
  obtain ⟨y, rfl⟩ := ha y
  exact (hBA x y).trans (hA x y).symm

theorem Preserves.rightInverse {C : F →L[ℝ] E} (hA : Preserves Ω σ A)
    (h : RightInverse C A) : Preserves σ Ω C := by
  intro x y
  rw [← hA, h, h]

theorem Preserves.inverse (hA : Preserves Ω σ A) (ha : A.IsInvertible) :
    Preserves σ Ω A.inverse :=
  hA.rightInverse ha.self_apply_inverse

theorem Preserves.symm {e : E ≃L[ℝ] F} (he : Preserves Ω σ (e : E →L[ℝ] F)) :
    Preserves σ Ω (e.symm : F →L[ℝ] E) :=
  he.rightInverse e.apply_symm_apply

theorem Preserves.add (h : Preserves Ω σ A) (h' : Preserves Ω' σ' A) :
    Preserves (Ω + Ω') (σ + σ') A := by
  intro x y
  simp only [add_apply, h x y, h' x y]

theorem Preserves.sub (h : Preserves Ω σ A) (h' : Preserves Ω' σ' A) :
    Preserves (Ω - Ω') (σ - σ') A := by
  intro x y
  simp only [sub_apply, h x y, h' x y]

theorem Preserves.neg (h : Preserves Ω σ A) : Preserves (-Ω) (-σ) A := by
  intro x y
  simp only [neg_apply, h x y]

theorem Preserves.smul (h : Preserves Ω σ A) (c : ℝ) : Preserves (c • Ω) (c • σ) A := by
  intro x y
  simp only [smul_apply, h x y]

theorem Preserves.smul_map (h : Preserves Ω σ A) (c : ℝ) :
    Preserves ((c ^ 2) • Ω) σ (c • A) := by
  intro x y
  simp only [smul_apply, map_smul, h x y, pow_two, mul_smul]

theorem Preserves.comp_scaled {a b : ℝ}
    (hB : Preserves (b • σ) τ B) (hA : Preserves (a • Ω) σ A) :
    Preserves ((b * a) • Ω) τ (B ∘L A) := by
  rw [mul_smul]
  exact hB.comp (hA.smul b)

theorem preserves_smul_iff {c : ℝ} (hc : c ≠ 0) :
    Preserves (c • Ω) (c • σ) A ↔ Preserves Ω σ A := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹

theorem pull_add (σ σ' : Bil F) (A : E →L[ℝ] F) :
    pull (σ + σ') A = pull σ A + pull σ' A :=
  ((preserves_pull _ _).add (preserves_pull _ _)).pull_eq

theorem pull_sub (σ σ' : Bil F) (A : E →L[ℝ] F) :
    pull (σ - σ') A = pull σ A - pull σ' A :=
  ((preserves_pull _ _).sub (preserves_pull _ _)).pull_eq

theorem pull_neg (σ : Bil F) (A : E →L[ℝ] F) : pull (-σ) A = -pull σ A :=
  (preserves_pull _ _).neg.pull_eq

theorem pull_smul (c : ℝ) (σ : Bil F) (A : E →L[ℝ] F) :
    pull (c • σ) A = c • pull σ A := ((preserves_pull _ _).smul _).pull_eq

theorem Preserves.mul {A B : E →L[ℝ] E}
    (h : Preserves Ω Ω A) (h' : Preserves Ω Ω B) :
    Preserves Ω Ω (A * B) := h.comp h'

theorem Preserves.pow {A : E →L[ℝ] E} (h : Preserves Ω Ω A) (n : ℕ) :
    Preserves Ω Ω (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact preserves_one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem mem_sympSet {A : E →L[ℝ] E} : A ∈ sympSet Ω ↔ Preserves Ω Ω A := Iff.rfl

/-! ### Skew symmetry -/

namespace IsSkew

theorem self (h : IsSkew Ω) (x : E) : Ω x x = 0 :=
  eq_zero_of_neg_eq (h x x).symm

theorem add (h : IsSkew Ω) (h' : IsSkew Ω') : IsSkew (Ω + Ω') := by
  intro x y
  simp only [add_apply, h x y, h' x y, neg_add]

theorem neg (h : IsSkew Ω) : IsSkew (-Ω) := by
  intro x y
  simp only [neg_apply, h x y]

theorem sub (h : IsSkew Ω) (h' : IsSkew Ω') : IsSkew (Ω - Ω') :=
  sub_eq_add_neg Ω Ω' ▸ h.add h'.neg

theorem smul (h : IsSkew Ω) (c : ℝ) : IsSkew (c • Ω) := by
  intro x y
  simp only [smul_apply, h x y, smul_neg]

theorem pull (h : IsSkew σ) (A : E →L[ℝ] F) : IsSkew (pull σ A) := by
  intro x y
  rw [pull_apply, pull_apply]
  exact h _ _

theorem flip_eq (h : IsSkew Ω) : Ω.flip = -Ω :=
  bil_ext fun x y => h y x

end IsSkew

theorem isSkew_zero : IsSkew (0 : Bil E) := fun _ _ => neg_zero.symm

theorem isSkew_of_self (h : ∀ x, Ω x x = 0) : IsSkew Ω := by
  intro x y
  apply eq_neg_of_add_eq_zero_left
  simpa only [map_add, add_apply, h, zero_add, add_zero, add_comm] using h (x + y)

theorem isSkew_antisymmetrize2 (B : Bil E) : IsSkew (antisymmetrize2 B) := by
  intro x y
  rw [antisymmetrize2_apply, antisymmetrize2_apply, neg_sub]

theorem isSkew_wedge1 (a b : E →L[ℝ] ℝ) : IsSkew (wedge1 a b) :=
  isSkew_antisymmetrize2 _

theorem isSkew_ofPairing (B : E →L[ℝ] F →L[ℝ] ℝ) : IsSkew (ofPairing B) :=
  isSkew_antisymmetrize2 _

/-! ### Nondegeneracy -/

theorem IsSkew.isSymp (hs : IsSkew Ω) (h : ∀ x, (∀ y, Ω x y = 0) → x = 0) :
    IsSymp Ω := by
  refine ⟨hs, (injective_iff_map_eq_zero Ω).mpr fun x hx => h x fun y => ?_⟩
  rw [hx, zero_apply]

namespace IsSymp

theorem self (h : IsSymp Ω) (x : E) : Ω x x = 0 := h.skew.self x

theorem ext_right (h : IsSymp Ω) {x y : E} (he : ∀ z, Ω x z = Ω y z) : x = y :=
  h.injective (ContinuousLinearMap.ext he)

theorem ext_left (h : IsSymp Ω) {x y : E} (he : ∀ z, Ω z x = Ω z y) : x = y :=
  h.ext_right fun z => by rw [h.skew x z, he z, ← h.skew y z]

theorem eq_zero (h : IsSymp Ω) {x : E} (he : ∀ y, Ω x y = 0) : x = 0 :=
  h.ext_right fun z => by rw [he, map_zero, zero_apply]

theorem eq_zero' (h : IsSymp Ω) {x : E} (he : ∀ y, Ω y x = 0) : x = 0 :=
  h.ext_left fun z => by rw [he, map_zero]

theorem smul (h : IsSymp Ω) {c : ℝ} (hc : c ≠ 0) : IsSymp (c • Ω) := by
  refine ⟨h.skew.smul _, fun _ _ he => h.injective ?_⟩
  rw [smul_apply, smul_apply] at he
  exact smul_right_injective _ hc he

theorem neg (h : IsSymp Ω) : IsSymp (-Ω) := by
  rw [← neg_one_smul ℝ Ω]
  exact h.smul (neg_ne_zero.mpr one_ne_zero)

theorem pull (h : IsSymp σ) (ha : Bijective A) : IsSymp (pull σ A) := by
  refine (h.skew.pull A).isSymp fun x hx => ha.injective ?_
  rw [map_zero]
  refine h.eq_zero fun y => ?_
  obtain ⟨y, rfl⟩ := ha.surjective y
  rw [← pull_apply]
  exact hx y

variable [FiniteDimensional ℝ E]

theorem isInvertible (h : IsSymp Ω) : Ω.IsInvertible :=
  isInvertible_of_injective h.injective (finrank_dual E).symm

theorem surjective (h : IsSymp Ω) : Surjective Ω := h.isInvertible.surjective

theorem apply_inverse (h : IsSymp Ω) (a : E →L[ℝ] ℝ) : Ω (Ω.inverse a) = a :=
  h.isInvertible.self_apply_inverse a

theorem inverse_apply (h : IsSymp Ω) (x : E) : Ω.inverse (Ω x) = x :=
  h.isInvertible.inverse_apply_self x

theorem inverse_skew (h : IsSymp Ω) (a b : E →L[ℝ] ℝ) :
    a (Ω.inverse b) = -b (Ω.inverse a) := by
  simpa only [h.apply_inverse] using h.skew (Ω.inverse a) (Ω.inverse b)

theorem inverse_eq_iff (h : IsSymp Ω) {a : E →L[ℝ] ℝ} {x : E} :
    Ω.inverse a = x ↔ Ω x = a :=
  ⟨fun he => he ▸ h.apply_inverse a, fun he => he ▸ h.inverse_apply x⟩

theorem inverse_smul (h : IsSymp Ω) {c : ℝ} (hc : c ≠ 0) :
    (c • Ω).inverse = c⁻¹ • Ω.inverse := by
  refine ContinuousLinearMap.ext fun a => (h.smul hc).inverse_eq_iff.mpr ?_
  rw [smul_apply, smul_apply, map_smul, smul_inv_smul₀ hc, h.apply_inverse]

end IsSymp

theorem Preserves.injective (h : Preserves Ω σ A) (hΩ : IsSymp Ω) : Injective A := by
  intro x y he
  exact hΩ.ext_right fun z => by rw [← h x, ← h y, he]

theorem Preserves.isInvertible_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Preserves Ω σ A) (hΩ : IsSymp Ω) (hd : finrank ℝ E = finrank ℝ F) :
    A.IsInvertible :=
  isInvertible_of_injective (h.injective hΩ) hd

theorem Preserves.isInvertible [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (h : Preserves Ω Ω' A) (hΩ : IsSymp Ω) : A.IsInvertible :=
  h.isInvertible_of_finrank_eq hΩ rfl

/-! ### Symplectic adjoint -/

section
variable [FiniteDimensional ℝ E]

theorem IsSymp.spAdj_left (hΩ : IsSymp Ω) (σ : Bil F) (A : E →L[ℝ] F) (y : F) (x : E) :
    Ω (spAdj Ω σ A y) x = σ y (A x) := by
  rw [spAdj, comp_apply, hΩ.apply_inverse, flip_apply, comp_apply, flip_apply]

theorem IsSymp.spAdj_right (hΩ : IsSymp Ω) (hσ : IsSkew σ)
    (A : E →L[ℝ] F) (x : E) (y : F) :
    Ω x (spAdj Ω σ A y) = σ (A x) y := by
  rw [hΩ.skew, hΩ.spAdj_left, ← hσ]

theorem Preserves.spAdj_apply (h : Preserves Ω σ A) (hΩ : IsSymp Ω) (x : E) :
    spAdj Ω σ A (A x) = x :=
  hΩ.ext_right fun y => by rw [hΩ.spAdj_left, h x y]

theorem Preserves.spAdj_eq (h : Preserves Ω σ A) (hΩ : IsSymp Ω) (ha : A.IsInvertible) :
    spAdj Ω σ A = A.inverse := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := ha.surjective x
  rw [h.spAdj_apply hΩ, ha.inverse_apply_self]

theorem preserves_iff_spAdj_comp (hΩ : IsSymp Ω) :
    Preserves Ω σ A ↔ (spAdj Ω σ A) ∘L A = 1 := by
  refine ⟨fun h => ContinuousLinearMap.ext (h.spAdj_apply hΩ), fun h x y => ?_⟩
  rw [← hΩ.spAdj_left, ← comp_apply (spAdj Ω σ A) A, h]
  rfl

theorem mem_spAlg_iff_spAdj (hΩ : IsSymp Ω) {X : E →L[ℝ] E} :
    X ∈ spAlg Ω ↔ spAdj Ω Ω X = -X := by
  rw [mem_spAlg]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun y => hΩ.ext_left fun x => ?_
    rw [hΩ.spAdj_right hΩ.skew, h, neg_apply, map_neg]
  · intro h x y
    rw [← hΩ.spAdj_right hΩ.skew, h, neg_apply, map_neg]

variable [FiniteDimensional ℝ F]

theorem spAdj_comp (hΩ : IsSymp Ω) (hσ : IsSymp σ) (τ : Bil G)
    (B : F →L[ℝ] G) (A : E →L[ℝ] F) :
    spAdj Ω τ (B ∘L A) = (spAdj Ω σ A) ∘L (spAdj σ τ B) := by
  refine ContinuousLinearMap.ext fun y => hΩ.ext_right fun x => ?_
  rw [comp_apply, hΩ.spAdj_left, hΩ.spAdj_left, hσ.spAdj_left, comp_apply]

theorem spAdj_spAdj (hΩ : IsSymp Ω) (hσ : IsSymp σ) (A : E →L[ℝ] F) :
    spAdj σ Ω (spAdj Ω σ A) = A := by
  refine ContinuousLinearMap.ext fun x => hσ.ext_right fun y => ?_
  rw [hσ.spAdj_left, hΩ.spAdj_right hσ.skew]

end

/-! ### Products -/

theorem IsSkew.prodForm (h : IsSkew Ω) (h' : IsSkew σ) : IsSkew (prodForm Ω σ) :=
  (h.pull _).add (h'.pull _)

theorem prodForm_apply_inl (Ω : Bil E) (σ : Bil F) (x : E × F) (y : E) :
    prodForm Ω σ x (y, 0) = Ω x.1 y := by
  rw [prodForm_apply]
  simp only [map_zero, add_zero]

theorem prodForm_apply_inr (Ω : Bil E) (σ : Bil F) (x : E × F) (y : F) :
    prodForm Ω σ x (0, y) = σ x.2 y := by
  rw [prodForm_apply]
  simp only [map_zero, zero_add]

theorem preserves_inl (Ω : Bil E) (σ : Bil F) : Preserves Ω (prodForm Ω σ) (inl ℝ E F) :=
  fun x y => prodForm_apply_inl _ _ (x, 0) y

theorem preserves_inr (Ω : Bil E) (σ : Bil F) : Preserves σ (prodForm Ω σ) (inr ℝ E F) :=
  fun x y => prodForm_apply_inr _ _ (0, x) y

theorem Preserves.prodMap {ρ : Bil T} {C : G →L[ℝ] T}
    (h : Preserves Ω σ A) (h' : Preserves τ ρ C) :
    Preserves (prodForm Ω τ) (prodForm σ ρ) (A.prodMap C) := by
  intro x y
  rw [prodForm_apply, prodForm_apply]
  exact congrArg₂ (· + ·) (h _ _) (h' _ _)

theorem Preserves.prod {C : E →L[ℝ] G}
    (h : Preserves Ω σ A) (h' : Preserves Ω' τ C) :
    Preserves (Ω + Ω') (prodForm σ τ) (A.prod C) := by
  intro x y
  rw [prodForm_apply, add_apply, add_apply]
  exact congrArg₂ (· + ·) (h _ _) (h' _ _)

theorem smul_prodForm (c : ℝ) (Ω : Bil E) (σ : Bil F) :
    c • prodForm Ω σ = prodForm (c • Ω) (c • σ) := by
  refine bil_ext fun x y => ?_
  simp only [smul_apply, prodForm_apply, smul_add]

theorem IsSymp.prodForm (h : IsSymp Ω) (h' : IsSymp σ) : IsSymp (prodForm Ω σ) := by
  refine (h.skew.prodForm h'.skew).isSymp fun x hx => Prod.ext ?_ ?_
  · exact h.eq_zero fun y => (prodForm_apply_inl Ω σ x y).symm.trans (hx _)
  · exact h'.eq_zero fun y => (prodForm_apply_inr Ω σ x y).symm.trans (hx _)

theorem inverse_prodForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : IsSymp Ω) (h' : IsSymp σ) (a : E × F →L[ℝ] ℝ) :
    (prodForm Ω σ).inverse a =
      (Ω.inverse (a.comp (inl ℝ E F)), σ.inverse (a.comp (inr ℝ E F))) := by
  refine (h.prodForm h').inverse_eq_iff.mpr (ContinuousLinearMap.ext fun x => ?_)
  simp only [prodForm_apply, h.apply_inverse, h'.apply_inverse, comp_apply, ← map_add,
    inl_apply, inr_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

section
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {β : ∀ i, Bil (X i)}

theorem isSkew_piForm (h : ∀ i, IsSkew (β i)) : IsSkew (piForm β) := by
  intro x y
  rw [piForm_apply, piForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i _ _

theorem piForm_apply_single [DecidableEq ι] (β : ∀ i, Bil (X i)) (x : ∀ i, X i)
    (i : ι) (y : X i) : piForm β x (Pi.single i y) = β i (x i) y := by
  rw [piForm_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Pi.single_eq_same]
  intro j _ hji
  rw [Pi.single_eq_of_ne hji, map_zero]

theorem isSymp_piForm (h : ∀ i, IsSymp (β i)) : IsSymp (piForm β) := by
  classical
  refine (isSkew_piForm fun i => (h i).skew).isSymp fun x hx => funext fun i => ?_
  exact (h i).eq_zero fun y => (piForm_apply_single β x i y).symm.trans (hx _)

theorem preserves_single [DecidableEq ι] (β : ∀ i, Bil (X i)) (i : ι) :
    Preserves (β i) (piForm β) (single ℝ X i) := by
  intro x y
  rw [single_apply, piForm_apply_single, Pi.single_eq_same]

theorem inverse_piForm [DecidableEq ι] [∀ i, FiniteDimensional ℝ (X i)]
    (h : ∀ i, IsSymp (β i)) (a : (∀ i, X i) →L[ℝ] ℝ) (i : ι) :
    (piForm β).inverse a i = (β i).inverse (a.comp (single ℝ X i)) := by
  symm
  refine (h i).inverse_eq_iff.mpr (ContinuousLinearMap.ext fun y => ?_)
  rw [← piForm_apply_single, (isSymp_piForm h).apply_inverse, comp_apply, single_apply]

end

/-! ### Canonical forms -/

theorem isSymp_ofPairing {C : E →L[ℝ] F →L[ℝ] ℝ}
    (hl : ∀ x, (∀ y, C x y = 0) → x = 0) (hr : ∀ y, (∀ x, C x y = 0) → y = 0) :
    IsSymp (ofPairing C) := by
  refine (isSkew_ofPairing C).isSymp fun x hx => Prod.ext (hl _ ?_) (hr _ ?_)
  · intro y
    simpa only [ofPairing_apply, map_zero, zero_apply, sub_zero] using hx (0, y)
  · intro y
    simpa only [ofPairing_apply, map_zero, zero_sub, neg_eq_zero] using hx (y, 0)

theorem ofPairing_eq_iff {C : E →L[ℝ] F →L[ℝ] ℝ} {x : E × F}
    {a : E × F →L[ℝ] ℝ} : ofPairing C x = a ↔
      (∀ v, C x.1 v = a (0, v)) ∧ (∀ u, C u x.2 = -a (u, 0)) := by
  constructor
  · rintro rfl
    constructor
    · intro v; simp only [ofPairing_apply, map_zero, zero_apply, sub_zero]
    · intro u; simp only [ofPairing_apply, map_zero, zero_sub, neg_neg]
  · rintro ⟨h, h'⟩
    refine ContinuousLinearMap.ext fun y => ?_
    rw [ofPairing_apply, h, h', sub_neg_eq_add, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

section
variable (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

theorem isSymp_canon : IsSymp (canon Q) :=
  isSymp_ofPairing (fun x hx => inner_self_eq_zero (𝕜 := ℝ) |>.mp (hx x))
    (fun y hy => inner_self_eq_zero (𝕜 := ℝ) |>.mp (hy y))

variable {Q}

theorem canon_eq_iff {x : Q × Q} {a : Q × Q →L[ℝ] ℝ} :
    canon Q x = a ↔ (∀ v, ⟪x.1, v⟫ = a (0, v)) ∧ (∀ u, ⟪x.2, u⟫ = -a (u, 0)) := by
  rw [canon, ofPairing_eq_iff]
  simp only [real_inner_comm _ x.2]
  rfl

end

theorem canon_real_apply (x y : ℝ × ℝ) :
    canon ℝ x y = x.1 * y.2 - y.1 * x.2 := by
  rw [canon_apply, Real.inner_apply, Real.inner_apply]

theorem inverse_canon_real (a : ℝ × ℝ →L[ℝ] ℝ) :
    (canon ℝ).inverse a = (a (0, 1), -a (1, 0)) := by
  rw [(isSymp_canon ℝ).inverse_eq_iff]
  refine ContinuousLinearMap.ext fun x => ?_
  have h : x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) = x := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rw [canon_real_apply]
  simp only [mul_neg, sub_neg_eq_add]
  rw [mul_comm _ x.2, add_comm, ← smul_eq_mul, ← map_smul,
      ← smul_eq_mul, ← map_smul, ← map_add, h]

theorem isSymp_cotangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSymp (cotangent E) :=
  isSymp_ofPairing
    (fun _ hx => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) hx)
    (fun _ hy => ContinuousLinearMap.ext hy)

end OAI.MathematicalPhysics.NewtonianGravity.Symp
