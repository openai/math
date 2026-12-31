module

public import OAI.ArithmeticGeometry.Langlands.AinfContact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff

/-!
# Price coefficients and branch matches

See `OAI/ArithmeticGeometry/Langlands/AinfContact`. Here both the label and pitch conventions are
reversed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

open _root_.NumberField AinfOrder

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem row_iff_matched (v : FinPlace K) (g h : Gal(K/ℚ)) (i j : ℤ) :
    (v.step ^ (-i)) (v.row g⁻¹) = (v.step ^ (-j)) (v.row h⁻¹) ↔ Matched v (j-i) g h := by
  rw [← (v.step ^ i).injective.eq_iff, ← Equiv.Perm.mul_apply, ← zpow_add,
    add_neg_cancel, zpow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
    ← zpow_add, v.step_zpow_row, show -(i + -j) = j-i by omega,
    v.row_eq, mul_inv_rev, inv_inv, ← mul_assoc, Matched]

variable {p : ℕ} [Fact p.Prime] [BoxBranchAPI] {v : FinPlace K} {σ : K →+* Cp p}
  (hp : PlaceNorm v σ)

include hp

theorem sheet_iff (g h : Gal(K/ℚ)) (i j : ℤ) :
    sheet p (Fσ σ g⁻¹) (-i) = sheet p (Fσ σ h⁻¹) (-j) ↔ Matched v (j-i) g h := by
  rw [hp.sheet_iff, row_iff_matched]

theorem match_coeff {g h : Gal(K/ℚ)} {i j : ℤ} (hne : g ≠ h ∨ i ≠ j) :
    ∃ r, BoxMatch p (branch p (Fσ σ g⁻¹) (-i)) (branch p (Fσ σ h⁻¹) (-j)) r ∧
      (r : ℝ) * Real.log p = (p : ℝ)^i * coeff v (j-i) g h := by
  by_cases hm : Matched v (j-i) g h
  swap
  · refine ⟨0, (BoxBranchAPI.branch ..).match_diff ((sheet_iff hp ..).not.mpr hm), ?_⟩
    simp [coeff_off hm]
  rcases eq_or_ne i j with rfl|hij
  · have hgh : g⁻¹ ≠ h⁻¹ := inv_injective.ne (hne.resolve_right (not_not.mpr rfl))
    obtain ⟨r,hr,he⟩ := hp.match_contact hgh (-i)
    refine ⟨r,hr,?_⟩
    rw [sub_self] at hm ⊢
    rw [he, neg_neg, inv_inv, v.contact_eq, hm.coeff_zero]
  · obtain ⟨π,hu⟩ := hp.uniform_conj g⁻¹
    refine ⟨_, (BoxBranchAPI.sheet hu (-i)).match_diff_index
      ((sheet_iff hp ..).mpr hm) (neg_injective.ne hij), ?_⟩
    rw [hm.coeff_nonzero_shift (sub_ne_zero.mpr (Ne.symm hij))]
    have hl : logPrime v.p = Real.log p := by rw [← hp.prime]; rfl
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have he : (p : ℝ)^i * min 1 ((p : ℝ)^(j-i)) = min ((p : ℝ)^i) ((p : ℝ)^j) := by
      rw [mul_min_of_nonneg _ _ (zpow_pos hpp i).le, mul_one, ← zpow_add₀ hpp.ne',
        show i + (j-i) = j by omega]
    rw [hl, ← Real.log_zpow, Real.exp_log (zpow_pos hpp _)]
    simp only [neg_neg, Rat.cast_div, Rat.cast_min, Rat.cast_zpow, Rat.cast_natCast, ← he]
    ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
