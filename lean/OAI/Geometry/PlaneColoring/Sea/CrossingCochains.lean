module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two

/-!
Crossing cochains for the Sea argument.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sea
open CharTwo

abbrev F₂ := ZMod 2

/-- Three sectors with tip 0. -/
def sector (x : ℂ) : Fin 3 :=
  if x.re < 0 then 0 else if x.im < 0 then 1 else 2

/-- The i-th crossing cochain marks edges between the other two sectors. -/
def cross (i x y : Fin 3) : F₂ :=
  if x ≠ i ∧ y ≠ i ∧ x ≠ y then 1 else 0

theorem cross_symm : ∀ i x y, cross i x y = cross i y x := by decide

@[simp] theorem cross_diag (i x) : cross i x x = 0 := by simp [cross]

/-- The triangle charge is independent of the choice of cochain. -/
theorem cross_sum : ∀ i x y z,
    cross i x y + cross i y z + cross i x z =
    cross 0 x y + cross 0 y z + cross 0 x z := by decide

theorem cross_eq_zero : ∀ k i x y, k ≠ i → x ≠ k → y ≠ k → cross i x y = 0 := by decide

/-- Away from the tip, some sector is missing. -/
theorem missing (x : ℂ) (R : ℝ) (h : 2 * R < ‖x‖) :
    ∃ k, ∀ y : ℂ, dist x y ≤ R → sector y ≠ k := by
  have hn := Complex.norm_le_abs_re_add_abs_im x
  rcases lt_or_ge R |x.re| with hx|hx
  · have re (y : ℂ) (d : dist x y ≤ R) : |x.re - y.re| ≤ R :=
      (Complex.abs_re_le_norm (x-y)).trans (by simpa [dist_eq_norm] using d)
    rcases lt_abs.mp hx with hx|hx
    · refine ⟨0, fun y d => ?_⟩
      have : ¬ y.re < 0 := by linarith only [hx, (abs_le.mp (re y d)).2]
      simp only [sector, ite_eq_right this]
      split <;> decide
    · refine ⟨2, fun y d => ?_⟩
      have : y.re < 0 := by linarith only [hx, (abs_le.mp (re y d)).1]
      simp [sector, this]
  · have hy : R < |x.im| := by linarith
    have im (y : ℂ) (d : dist x y ≤ R) : |x.im - y.im| ≤ R :=
      (Complex.abs_im_le_norm (x-y)).trans (by simpa [dist_eq_norm] using d)
    rcases lt_abs.mp hy with hy|hy
    · refine ⟨1, fun y d => ?_⟩
      have : ¬ y.im < 0 := by linarith only [hy, (abs_le.mp (im y d)).2]
      simp only [sector, ite_eq_right this]
      split <;> decide
    · refine ⟨2, fun y d => ?_⟩
      have : y.im < 0 := by linarith only [hy, (abs_le.mp (im y d)).1]
      simp only [sector, ite_eq_left this]
      split <;> decide

/-- A single choice of crossing ray. -/
def W (x y : ℂ) : F₂ := cross 0 (sector x) (sector y)

lemma W_symm (x y : ℂ) : W x y = W y x := cross_symm _ _ _

@[simp] lemma W_self (x : ℂ) : W x x = 0 := cross_diag ..

private theorem vanish : ∀ x y z k, x ≠ k → y ≠ k → z ≠ k →
    cross 0 y z = cross 0 x y + cross 0 x z := by decide

lemma W_far {x y z : ℂ} (R : ℝ) (h : 2 * R < ‖x‖)
    (hy : dist x y ≤ R) (hz : dist x z ≤ R) : W y z = W x y + W x z := by
  obtain ⟨k, hk⟩ := missing x R h
  exact vanish _ _ _ k (hk _ (by rw [dist_self]; exact dist_nonneg.trans hy)) (hk _ hy) (hk _ hz)
