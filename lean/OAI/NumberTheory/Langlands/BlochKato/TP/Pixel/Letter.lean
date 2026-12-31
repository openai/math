module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Readable

/-!
# Pixel: Wall observable

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

open Langlands

open Real

/-- Error tolerance, superexponentially small. -/
def blur (n : ℕ) : ℝ := exp (-(n * √n))

lemma blur_pos (n) : 0 < blur n := exp_pos _

lemma cuff_nonneg (t : ℝ) : 0 ≤ cuff t := by unfold cuff; exact le_min zero_le_one (le_max_left ..)
lemma cuff_le_one (t : ℝ) : cuff t ≤ 1 := min_le_left ..
lemma cuff_pos {t : ℝ} : 0 < cuff t ↔ |t| < 11/10 := by
  simp [cuff,mul_pos_iff_of_pos_left]
lemma cuff_eq_one {t : ℝ} (h : |t| ≤ 9/10) : cuff t = 1 :=
  min_eq_left (le_max_of_le_right (by linarith : 1 ≤ 5 * (11/10 - |t|)))

lemma continuous_cuff : Continuous cuff := by unfold cuff; fun_prop

variable {K : Type}

def cuffed (t : ℝ) (α : TimeGroup K → ℝ) (z : TimeGroup K) : ℝ :=
  cuff (z.1.toAdd - t) * α z

lemma abs_cuffed_le (t) (α : TimeGroup K → ℝ) (z) :
    |cuffed t α z| ≤ |α z| := by
  rw [cuffed, abs_mul, abs_of_nonneg (cuff_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (cuff_le_one _)

variable [TopologicalSpace K]

lemma continuous_cuffed {α : TimeGroup K → ℝ} (h : Continuous α) (t : ℝ) :
    Continuous (cuffed t α) :=
  (continuous_cuff.comp (continuous_fst.toAdd.sub continuous_const)).mul h

variable [Group K]

def Letter (l : LieQuotient K) (α : TimeGroup K → ℝ) : Prop := ∃ C, Readable l C α


lemma Letter.const (l : LieQuotient K) (r : ℝ) : Letter l (fun _ => r) := by
  refine ⟨1 + |r|, ?_, continuous_const, ?_, ?_⟩
  · simp
  · intro x
    apply le_trans (show |r| ≤ 1+|r| by linarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
  · intros
    rw [sub_self, abs_zero]
    positivity

variable {l : LieQuotient K} {α : TimeGroup K → ℝ}

lemma Letter.continuous (h : Letter l α) : Continuous α := h.choose_spec.continuous

variable [IsTopologicalGroup K]

lemma Readable.inv {C} (h : Readable l C α) : Readable l C (fun z => α z⁻¹) where
  one_le := h.one_le
  continuous := h.continuous.comp continuous_inv
  bound x := by simpa using h.bound x⁻¹
  lip x y X hX := by
    rw [abs_sub_comm, max_comm]
    simpa [sub_eq_add_neg, add_comm] using h.lip y⁻¹ x⁻¹ X (by simpa using hX.symm)

lemma Letter.inv (h : Letter l α) : Letter l (fun z => α z⁻¹) :=
  ⟨_, h.choose_spec.inv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

