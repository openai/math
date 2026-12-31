module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Shape of the seam

Part of TP AV. Smooth nearly rectangular windows
of mass above `m`, fitting inside a rectangle of area below `B`.
We can place these at any lag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

open Studio

structure Rect (m B : ℝ) where
  d : ℝ
  H : ℝ
  thick : 0 < d
  short : d < Real.log 2
  pos : 0 < H
  low : m < d * H
  area : d * H < B

variable {m B : ℝ}

lemma rectangle {η : ℝ} (hη : 0 < η) (hB : 0 < B) (hm : m < B) :
    ∃ R : Rect m B, R.d < η := by
  obtain ⟨d, hd, h⟩ := exists_between (lt_min hη (Real.log_pos (by norm_num : (1:ℝ)<2)))
  obtain ⟨A, hp, ha⟩ := exists_between (max_lt hB hm)
  have e : d * (A/d) = A := mul_div_cancel₀ A hd.ne'
  exact ⟨⟨d, A/d, hd, (lt_min_iff.mp h).2, div_pos (max_lt_iff.mp hp).1 hd,
    e.symm ▸ (max_lt_iff.mp hp).2, e.symm ▸ ha⟩, (lt_min_iff.mp h).1⟩

lemma Rect.Bpos (R : Rect m B) : 0 < B :=
  (mul_pos R.thick R.pos).trans R.area

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open _root_.MeasureTheory

private lemma const_interval {a b : ℝ} (le : a ≤ b) (H : ℝ) :
    ∫ _x in Set.Icc a b, H = (b-a) * H := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_const, smul_eq_mul]

lemma Rect.window (R : Rect m B) (b : ℝ) :
    ∃ e : Seam K, e.Sash b (b+R.d) R.H ∧ m < e.mass ∧ e.mass < B := by
  obtain ⟨w, hw, wlt⟩ := exists_between
    (max_lt R.thick ((div_lt_iff₀ R.pos).mpr R.low))
  obtain ⟨wp, wm⟩ := max_lt_iff.mp hw
  let c := b + R.d/2
  let f : ContDiffBump c := ⟨w/2, R.d/2, by positivity, by gcongr⟩
  let u : CMP.Win := ⟨fun t => R.H * f t, fun _ => mul_nonneg R.pos.le f.nonneg,
    contDiff_const.mul f.contDiff, f.hasCompactSupport.mul_left⟩
  have le (t) : u t ≤ R.H := mul_le_of_le_one_right R.pos.le f.le_one
  have span (t) (ht : u t ≠ 0) : t ∈ Set.Icc b (b+R.d) := by
    have h : t ∈ Function.support (f : ℝ → ℝ) := right_ne_zero_of_mul ht
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    change -(R.d/2) < t - (b+R.d/2) ∧ t - (b+R.d/2) < R.d/2 at h
    constructor <;> linarith
  have core : Set.EqOn (fun _ => R.H) u.f (Set.Icc (c-w/2) (c+w/2)) := by
    rintro t ⟨l, r⟩
    change R.H = R.H * f t
    rw [f.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(w/2) ≤ t-c ∧ t-c ≤ w/2
    constructor <;> linarith
  have nb : b ≤ b+R.d := le_add_of_nonneg_right R.thick.le
  refine ⟨u.run K, ⟨u.run_nonneg K, nb, R.pos.le, by linarith [R.short],
    fun _ => le _, fun _ => span _⟩, ?_⟩
  rw [CMP.Win.run_mass]
  constructor
  · calc
      m < w * R.H := (div_lt_iff₀ R.pos).mp wm
      _ = ∫ _t in Set.Icc (c-w/2) (c+w/2), R.H := by
        rw [const_interval (by linarith)]
        ring
      _ = ∫ t in Set.Icc (c-w/2) (c+w/2), u t := setIntegral_congr_fun measurableSet_Icc core
      _ ≤ u.mass := setIntegral_le_integral u.integrable (.of_forall u.nonneg)
  · calc
      u.mass = ∫ t in Set.Icc b (b+R.d), u t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t => not_imp_comm.mp (span t))).symm
      _ ≤ ∫ _t in Set.Icc b (b+R.d), R.H :=
        setIntegral_mono_on u.integrable.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc (fun t _ => le t)
      _ = R.d * R.H := by rw [const_interval nb]; ring
      _ < B := R.area

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
