module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho

/-!
Opposition and exact pair duality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B g h : Matrix ι ι ℂ} {F : Fil ι}

namespace Opposed
variable (hF : Opposed w B F)
include hF

lemma star_pure {x : ι → ℂ} {p : ℤ} (hx : x ∈ polarPure w B F p) :
    star x ∈ polarPure w B F (-p) := by
  obtain ⟨g,hg,he⟩ := hF
  rw [hg.pure_eq] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,hi,rfl⟩
    change w i = p at hi
    subst p
    exact he i
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

lemma mem_iff_star_coords (hg : Ortho w B F g) {x : ι → ℂ} {p : ℤ} :
    x ∈ F p ↔ ∀ i, -p < w i → (g⁻¹ *ᵥ star x) i = 0 := by
  constructor
  · intro hx i hi
    rw [hg.flag] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j,hj,rfl⟩
      change p ≤ w j at hj
      exact hg.mem_pure.mp (hF.star_pure (hg.col_mem_pure j)) i (by omega)
    | zero => simp
    | add x y _ _ hx hy => simp [mulVec_add, hx, hy]
    | smul c x _ hx => simp [mulVec_smul, hx]
  · intro hx
    rw [← star_star x, ← sum_coords_col hg.isUnit (star x), star_sum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : -p < w i
    · simp [hx i hi]
    · rw [star_smul]
      apply Submodule.smul_mem
      exact hg.toFrames.antitone (show p ≤ -w i by omega)
        (hF.polar.pure_le _ (hF.star_pure (hg.col_mem_pure i)))

lemma pure_iff {x : ι → ℂ} {p : ℤ} :
    x ∈ polarPure w B F p ↔ x ∈ F p ∧ star x ∈ F (-p) := by
  constructor
  · exact fun hx => ⟨hF.polar.pure_le _ hx, hF.polar.pure_le _ (hF.star_pure hx)⟩
  · rintro ⟨hx,hcx⟩
    obtain ⟨g,hg⟩ := hF.polar
    rw [hF.mem_iff_star_coords hg, neg_neg, star_star] at hcx
    apply hg.mem_pure.mpr
    intro i hi
    exact hi.lt_or_gt.elim (hg.toFrames.mem_iff.mp hx i) (hcx i)

lemma selfDual : SelfDual B F := by
  obtain ⟨g,hg⟩ := hF.polar
  intro p x
  rw [hF.mem_iff_star_coords hg]
  constructor
  · intro hx y hy
    rw [← star_star x, hg.pair_dot, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    rw [signature, mulVec_diagonal, Pi.star_apply]
    by_cases hi : -p < w i
    · rw [hx i hi, star_zero, zero_mul]
    · rw [hg.toFrames.mem_iff.mp hy i (by omega), mul_zero, mul_zero]
  · intro hx i hi
    have hz := hx (g.col i) (hg.toFrames.antitone (by omega) (hg.toFrames.col_mem i))
    rw [← star_star x, hg.pair_dot, coords_col hg.isUnit] at hz
    have e : signature w *ᵥ Pi.single i 1 = Pi.single i ((-1 : ℂ) ^ w i) := by
      ext j
      rw [signature, mulVec_diagonal]
      by_cases he : j = i
      · simp [he]
      · simp [Pi.single_eq_of_ne he]
    rw [e,dotProduct_single,Pi.star_apply] at hz
    exact star_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (zpow_ne_zero _ (by simp)))

lemma disjoint_conj {p : ℤ} {x : ι → ℂ}
    (hx : x ∈ F p) (hy : star x ∈ F (1 - p)) : x = 0 := by
  obtain ⟨g,hg⟩ := hF.polar
  rw [hg.toFrames.mem_iff] at hx
  rw [hF.mem_iff_star_coords hg, star_star] at hy
  have e : g⁻¹ *ᵥ x = 0 := by
    ext i
    by_cases hi : w i < p
    · exact hx i hi
    · exact hy i (by omega)
  rw [← mat_mulVec_inv hg.isUnit x, e, mulVec_zero]

lemma pure_real_zero {x : ι → ℂ}
    (hr : star x = x) (hx : x ∈ F 0) : x ∈ polarPure w B F 0 := by
  rwa [hF.pure_iff, hr, neg_zero, and_self]

lemma star_col_pure (hg : Ortho w B F g) (i : ι) :
    star (g.col i) ∈ colPure w g (-w i) := by
  rw [← hg.pure_eq]
  exact hF.star_pure (hg.col_mem_pure i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed
