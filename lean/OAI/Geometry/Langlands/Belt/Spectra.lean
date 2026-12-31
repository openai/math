module

public import OAI.Geometry.Langlands.Belt.Affine
public import OAI.NumberTheory.Langlands.MeterScoreGrid
public import OAI.NumberTheory.Langlands.ScoreCAT
import Mathlib.Tactic.Module

/-!
# Spectra for a pointed affine score map
-/

@[expose] public noncomputable section

open Filter Topology
namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands


variable (E L : Type*) [AddCommGroup E] [Module ℝ E]
variable [CompleteLattice L] [Ranked L] [CutOK L]

/-- Family of directional scores. -/
structure Spectra where
  atVec : E → Score2 L
  affine : Affine atVec
  pointed : atVec 0 = 0

namespace Spectra
variable {E L} (s : Spectra E L)

private theorem small (v : E) {r : ℝ} (h : 0 ≤ r) (k : r ≤ 1) :
    s.atVec (r • v) = (s.atVec v).scale r := by
  have d := s.affine 0 v h k
  rwa [smul_zero, zero_add, s.pointed, Score2.interp_eq _ _ h k,
    Score2.zero_scale, zero_add] at d

abbrev eval (v : E) : Score L :=
  (s.atVec v).toScore

@[simp] theorem zero : s.eval 0 = 0 := by simp [eval, s.pointed]

theorem scale (v : E) {r : ℝ} (h : 0 ≤ r) :
    s.eval (r • v) = (s.eval v).scale r := by
  obtain k|k := le_total r 1
  · simp [eval, s.small _ h k]
  · have hn : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one k)
    have a := s.small (r • v) (inv_nonneg.mpr h) (inv_le_one_of_one_le₀ k)
    rw [inv_smul_smul₀ hn] at a
    unfold eval
    rw [a, Score2.toScore_scale, Score.scale_scale _ (inv_nonneg.mpr h) h,
      mul_inv_cancel₀ hn, Score.scale_one]

theorem add (v w : E) : s.eval (v+w) = s.eval v + s.eval w := by
  have h : 0 ≤ (1:ℝ) / 2 := by norm_num
  have k : (1:ℝ) / 2 ≤ 1 := by norm_num
  have a := s.affine ((2:ℝ) • v) ((2:ℝ) • w) h k
  rw [Score2.interp_eq _ _ h k, show 1 - (1:ℝ) / 2 = 1 / 2 by norm_num,
    ← s.small _ h k, ← s.small _ h k,
    smul_smul, smul_smul, one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0), one_smul, one_smul] at a
  exact congrArg Score2.toScore a

theorem exists_meter (v : E) :
    ∃ m : Meter L ℝ, m.score = s.eval v ∧ m.negScore = s.eval (-v) :=
  Meter.exists_score (by rw [← s.add, add_neg_cancel, zero])

def meter (v : E) : Meter L ℝ :=
  (s.exists_meter v).choose

@[simp] theorem score_meter (v : E) : (s.meter v).score = s.eval v :=
  (s.exists_meter v).choose_spec.1

@[simp] theorem negScore_meter (v : E) : (s.meter v).negScore = s.eval (-v) :=
  (s.exists_meter v).choose_spec.2

theorem meter_zero : s.meter 0 = Meter.const _ 0 :=
  Meter.ext_score (by simp; rfl) (by simp; rfl)

theorem meter_neg (v : E) :
    s.meter (-v) = (s.meter v).map (-·) measurable_neg := by
  apply Meter.ext_score
  · rw [s.score_meter]
    exact (s.negScore_meter v).symm
  · rw [s.negScore_meter, neg_neg, Meter.negScore]
    simp [Meter.map_map]

theorem meter_smul (v : E) {r : ℝ} (h : 0 ≤ r) :
    s.meter (r • v) = (s.meter v).map (r * ·) (measurable_const.mul measurable_id) := by
  apply Meter.ext_score
  · rw [Meter.score_map_scale _ h, score_meter, score_meter, scale _ _ h]
  · rw [Meter.negScore_map_scale _ h, negScore_meter, negScore_meter,
      ← smul_neg, scale _ _ h]

theorem meter_add {v w : E} (h : (s.meter v).Joint (s.meter w)) :
    s.meter (v+w) = ((s.meter v).prod (s.meter w)).map _ measurable_add := by
  apply Meter.ext_score
  · rw [Meter.score_map_add, h.fst_prod, h.snd_prod, score_meter, score_meter, score_meter,
      s.add]
  · rw [Meter.negScore_map_add, h.fst_prod, h.snd_prod,
      negScore_meter, negScore_meter, negScore_meter, neg_add, s.add]

variable {Ω : Type*} [MeasurableSpace Ω] {p : Meter L Ω}
variable {v w : E} {f g : Ω → ℝ}

theorem read_add (hv : p.Read (s.meter v) f) (hw : p.Read (s.meter w) g) :
    p.Read (s.meter (v+w)) (fun x ↦ f x + g x) := by
  rw [s.meter_add (hv.joint hw)]
  exact (hv.prod hw).map _ measurable_add

theorem read_smul (hv : p.Read (s.meter v) f) (r : ℝ) :
    p.Read (s.meter (r • v)) (fun x ↦ r * f x) := by
  obtain h|h := le_total 0 r
  · rw [meter_smul _ _ h]
    exact hv.map _ _
  · rw [← neg_neg r, neg_smul, meter_neg, meter_smul _ _ (neg_nonneg.mpr h)]
    simp only [neg_mul]
    simpa only [neg_mul] using
      (hv.map (-r * ·) (measurable_const.mul measurable_id)).map _ measurable_neg

end Spectra

end OAI.Geometry.Langlands.Belt
