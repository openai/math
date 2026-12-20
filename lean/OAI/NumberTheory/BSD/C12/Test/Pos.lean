module
public import OAI.NumberTheory.BSD.C06.Poly.Pair

/-!
# Positive quaternionic forms
-/

public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.QPair

theorem diag_add (f : QPair) (x y : QRow) :
    f.diag (x+y) = f.diag x + f.diag y + 2 * (f x y).re := by
  simp only [diag, add_left, add_right, Quaternion.re_add]
  rw [← f.herm x y, Quaternion.re_star]
  ring

theorem diag_sub (f : QPair) (x y : QRow) :
    f.diag (x-y) = f.diag x + f.diag y - 2 * (f x y).re := by
  simp only [diag, sub_left, sub_right, Quaternion.re_sub]
  rw [← f.herm x y, Quaternion.re_star]
  ring

theorem diag_smul (f : QPair) (q : ℍ) (x : QRow) :
    f.diag (q • x) = ‖q‖^2 * f.diag x := by
  rw [diag, smul_left, smul_right, self_eq_diag, Quaternion.coe_commutes,
    ← mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul,
    Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, pow_two]

theorem diag_smul' (f : QPair) (r : ℝ) (x : QRow) :
    f.diag (r • x) = r^2 * f.diag x := by
  rw [diag, smul_left', smul_right', smul_smul, Quaternion.re_smul, pow_two]
  rfl

namespace Pos
variable {f g : QPair}

theorem zero : (0 : QPair).Pos := by
  intro x
  rw [diag, zero_apply, Quaternion.re_zero]

theorem add (hf : f.Pos) (hg : g.Pos) : (f+g).Pos := by
  intro x
  rw [diag, add_apply, Quaternion.re_add]
  exact add_nonneg (hf x) (hg x)

theorem smul (hf : f.Pos) {c : ℝ} (hc : 0 ≤ c) : (c • f).Pos := by
  intro x
  rw [diag, smul_apply, Quaternion.re_smul]
  exact mul_nonneg hc (hf x)

theorem comp (hf : f.Pos) (L : QRow →ₗ[ℍ] QRow) : (f.comp L).Pos := by
  intro x
  rw [diag, comp_apply]
  exact hf _

theorem cauchy_schwarz_re (hf : f.Pos) (x y : QRow) :
    (f x y).re^2 ≤ f.diag x * f.diag y := by
  have h : discrim (f.diag x) (2 * (f x y).re) (f.diag y) ≤ 0 :=
    discrim_le_zero fun t => by
      have p := hf (t • x + y)
      rw [diag_add, diag_smul', smul_left', Quaternion.re_smul, smul_eq_mul] at p
      linarith
  unfold discrim at h
  linarith

theorem cauchy_schwarz (hf : f.Pos) (x y : QRow) :
    ‖f x y‖^2 ≤ f.diag x * f.diag y := by
  rcases (sq_nonneg ‖f x y‖).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (hf x) (hf y)
  apply le_of_mul_le_mul_left _ h
  have k := hf.cauchy_schwarz_re (star (f x y) • x) y
  rw [smul_left, Quaternion.star_mul_self, Quaternion.re_coe,
    Quaternion.normSq_eq_norm_mul_self, ← sq, diag_smul, norm_star,
    mul_assoc, sq (‖f x y‖^2)] at k
  exact k

theorem rad (hf : f.Pos) {x : QRow} (h : f.diag x = 0) (y) :
    f x y = 0 := by
  have k := hf.cauchy_schwarz x y
  rw [h, zero_mul] at k
  simpa using le_antisymm k (sq_nonneg ‖f x y‖)

theorem eq_of_diag_sub (hf : f.Pos) {x y : QRow} (h : f.diag (x-y) = 0) (z) :
    f x z = f y z := by
  have k := hf.rad h z
  rwa [sub_left, sub_eq_zero] at k

theorem eq_zero (hf : f.Pos) (h : ∀ i : Axis, f.diag i.qrow = 0) : f = 0 := by
  apply ext_entry
  intro i j
  rw [entry, entry, zero_apply, hf.rad (h i)]

end Pos

theorem isClosed_pos : IsClosed {f : QPair | f.Pos} := by
  simp only [Pos, diag, Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_le continuous_const (Quaternion.continuous_re.comp (continuous_apply x x))

end OAI.NumberTheory.BSD.QPair
