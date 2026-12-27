module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Peak
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Trimming windows for late joins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars MeasureTheory Real

lemma integrable_window (w : Window) : Integrable (fun t => w t) :=
  w.smooth.continuous.integrable_of_hasCompactSupport w.compact

/-- A trimming below by a specified margin, with bounded loss. -/
structure Trim (w v : Window) (a d : ℝ) : Prop where
  le : v ≤ w
  margin : ∀ t, 0 < v t → v t + a ≤ w t
  loss : ∀ t, w t - v t ≤ a + d
  mono ⦃x y⦄ : w x ≤ w y → v x ≤ v y

lemma Trim.pitch {w v : Window} {a d} (h : Trim w v a d) (u : Pitch w) : Pitch v :=
  u.of_mono h.mono

open scoped ContDiff

namespace Bevel

/-- Rounded positive part. -/
def cut (d x : ℝ) := x * smoothTransition (x/d)

lemma smooth (d : ℝ) : ContDiff ℝ ∞ (cut d) :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.div_const _))

variable {d : ℝ} (hd : 0 < d)

include hd

lemma zero {x} (h : x ≤ 0) : cut d x = 0 := by
  rw [cut,smoothTransition.zero_iff_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg h hd.le),mul_zero]

lemma nonneg (x : ℝ) : 0 ≤ cut d x := by
  rcases le_total x 0 with h|h
  · rw [zero hd h]
  · exact mul_nonneg h (smoothTransition.nonneg _)

lemma le {x} (p : 0 < cut d x) : cut d x ≤ x :=
  mul_le_of_le_one_right (le_of_not_gt (fun h => p.ne' (zero hd h.le)))
    (smoothTransition.le_one _)

lemma lower (x : ℝ) : x-d ≤ cut d x := by
  rcases le_total x d with h|h
  · exact (sub_nonpos.mpr h).trans (nonneg hd _)
  · rw [cut,smoothTransition.one_of_one_le ((one_le_div hd).mpr h),mul_one]
    exact sub_le_self _ hd.le

lemma mono : Monotone (cut d) := by
  intro x y h
  rcases le_total x 0 with p|p
  · rw [zero hd p]; exact nonneg hd _
  exact mul_le_mul h (smoothTransition.monotone (div_le_div_of_nonneg_right h hd.le))
    (smoothTransition.nonneg _) (p.trans h)

end Bevel

lemma exists_trim (w : Window) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ v, Trim w v a d := by
  let v : Window := {
    toFun t := Bevel.cut d (w t - a)
    smooth' := (Bevel.smooth d).comp (w.smooth.sub contDiff_const)
    nonneg' := fun _ => Bevel.nonneg hd _
    compact' := w.compact.comp_left (g:=fun x => Bevel.cut d (x-a))
      (Bevel.zero hd (sub_nonpos.mpr ha))
  }
  have margin t (p : 0 < v t) : v t + a ≤ w t :=
    le_sub_iff_add_le.mp (Bevel.le hd p)
  refine ⟨v, ?_, margin, ?_, fun _ _ l => Bevel.mono hd (sub_le_sub l le_rfl)⟩
  · intro t
    exact (v.nonneg t).eq_or_lt.elim (fun e => e.symm.trans_le (w.nonneg t))
      (fun h => (le_add_of_nonneg_right ha).trans (margin t h))
  · intro t
    have : w t - a - d ≤ v t := Bevel.lower hd _
    linarith only [this]

lemma mass_loss {w v : Window} {ε : ℝ} (le : v ≤ w)
    (h : ∀ t, w t - v t ≤ ε) {U : ℝ} (hp : 0 < U)
    (hu : ∀ t, 0 < w t → |t| ≤ U) :
    (∫ t, w t) - (∫ t, v t) ≤ 2 * U * ε := by
  rw [← integral_sub (integrable_window _) (integrable_window _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-U) U) ?_]
  · have hi := ((integrable_window w).sub (integrable_window v)).integrableOn
      (s := Set.Icc (-U) U)
    calc
      _ ≤ ∫ _t in Set.Icc (-U) U, ε :=
        integral_mono hi (integrableOn_const measure_Icc_lt_top.ne) h
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, volume_real_Icc, max_eq_left (by linarith)]
        ring
  · intro t ht
    have : w t ≤ 0 := le_of_not_gt fun p => ht (abs_le.mp (hu t p))
    linarith [le t, v.nonneg t]

lemma Trim.mass {w v} {a d} (h : Trim w v a d) {U : ℝ} (hp : 0 < U)
    (hu : ∀ t, 0 < w t → |t| ≤ U) :
    (∫ t, w t) - (∫ t, v t) ≤ 2 * U * (a+d) :=
  mass_loss h.le h.loss hp hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
