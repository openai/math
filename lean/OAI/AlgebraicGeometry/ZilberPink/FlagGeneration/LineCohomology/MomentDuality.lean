module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Duality

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Finite-moment functionals
-/
open LaurentPolynomial Matrix
variable {K : Type} [Field K]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex K d n)

abbrev Dual (n K : Type) [Field K] := Col n K →ₗ[K] K

variable {ℓ : Dual n K} {p : ℤ}

/-- The values on translates of y are finitely supported
(write as residue against a Laurent polynomial). -/
def Short (ℓ : Dual n K) (y : Col n K) : Prop :=
  ∃ w : LP K, ∀ k : ℤ, ℓ ((T k : LP K) • y) = -cf (-1-k) w

omit [DecidableEq n] [Fintype n] in
lemma short_of {y} (N : ℤ)
    (h : ∀ k : ℤ, (k < -N ∨ N < k) → ℓ ((T k : LP K) • y) = 0) :
    Short ℓ y := by
  let w (j : ℤ) := -ℓ ((T (-1-j) : LP K) • y)
  have hw (j) (hne : w j ≠ 0) : j ∈ Finset.Icc (-1-N) (-1+N) := by
    rw [Finset.mem_Icc]
    by_contra hh
    exact hne (by unfold w; rw [h _ (by omega), neg_zero])
  refine ⟨.ofCoeff (.onFinset _ _ hw), fun k => ?_⟩
  change _ = -w _
  unfold w; rw [neg_neg, sub_sub_cancel]

lemma chord_short (x y) : Short (U.chord x) y :=
  ⟨U.ribbon x y, fun _ => by rw [chord_eq, map_smul, smul_eq_mul, cf_T_mul]⟩

lemma dual_peg {ℓ ℓ' : Dual n K}
    (h : ∀ k i, ℓ (peg k i) = ℓ' (peg k i)) (x) : ℓ x = ℓ' x := by
  obtain ⟨lo, up⟩ := radius_cap x
  rw [← pack_window (d := 2*radius x+1) lo (up.mono (by intro; omega)), pack_eq]
  simp only [map_sum, map_smul, h]

lemma represent (h : ∀ y, Short ℓ y) :
    ∃ x, ∀ y, U.chord x y = ℓ y := by
  let A : Col n K →ₗ[K] Col n K := (U.Q⁻¹).val.mulVecLin.restrictScalars K
  choose x hx using fun i => h (A (peg 0 i))
  have e (k i) : (U.chord x).comp A (peg k i) = ℓ.comp A (peg k i) := by
    change U.chord x ((U.Q⁻¹).val *ᵥ _) = ℓ ((U.Q⁻¹).val *ᵥ _)
    rw [chord_eq, ribbon_eq, mulVec_mulVec, Units.mul_inv, one_mulVec]
    have ez : peg (R := K) k i = (T k : LP K) • peg (R := K) 0 i := by
      funext j; simp [peg_apply, T_zero]
    conv_rhs => rw [ez, mulVec_smul]
    rw [peg, dotProduct_single, cf_mul_T]
    exact (hx i k).symm
  refine ⟨x, fun y => ?_⟩
  have he := dual_peg e (U.Q.val *ᵥ y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show A (U.Q.val *ᵥ y) = y from ?_] at he
  · exact he
  · change (U.Q⁻¹).val *ᵥ _ = _
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

lemma represent_step (h : ∀ y ∈ U.step p, Short ℓ y)
    (P : Col n K →ₗ[LP K] Col n K)
    (hP : ∀ y, P y ∈ U.step p) :
    ∃ x, ∀ y, U.chord x y = ℓ (P y) := by
  apply U.represent (ℓ := ℓ.comp (P.restrictScalars K))
  intro y
  obtain ⟨w,hw⟩ := h _ (hP y)
  exact ⟨w, fun k => by change ℓ (P _) = _; rw [map_smul]; exact hw k⟩

namespace Sound
variable [Algebra ℚ K] {U} (s : U.Sound)
include s

lemma represent_plus (h : ∀ y ∈ U.step p, Short ℓ y)
    (hz : ∀ y ∈ U.step p, Plus y → ℓ y = 0) :
    ∃ x, Plus x ∧ ∀ y ∈ U.step p, U.chord x y = ℓ y := by
  obtain ⟨P,hP,hfix,hplus⟩ := s.toPatch.project_plus p
  obtain ⟨x,hx⟩ := U.represent_step h P hP
  have hxplus : Plus x := s.plus_of fun y hy => (hx y).trans (hz _ (hP y) (hplus y hy))
  exact ⟨x, hxplus, fun y hy => by rw [hx, hfix _ hy]⟩

lemma split_minus {f q} (hpq : p+q = U.w+1)
    (hz : ∀ y ∈ U.step q, Wt U.δ y d → U.chord f y = 0) :
    ∃ g ∈ U.step p, Wt U.δ (f-g) 0 := by
  obtain ⟨P,hP,hfix,hm⟩ := s.toPatch.project_minus q d
  obtain ⟨x,hx⟩ := U.represent_step (fun _ _ => U.chord_short f _) P hP
  have hxm : Wt U.δ x 0 := s.minus_of fun y hy => (hx y).trans (hz _ (hP y) (hm y hy))
  exact ⟨f-x, s.step_of hpq (fun y hy => by
    rw [map_sub, LinearMap.sub_apply, hx, hfix _ hy, sub_self]),
    by rwa [sub_sub_cancel]⟩
