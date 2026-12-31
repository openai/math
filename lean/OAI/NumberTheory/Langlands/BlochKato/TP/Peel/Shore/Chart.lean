module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Advance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Forecast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Weather.Hull

/-!
# AV Peel: setting the stages

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (s : Shore K) (w : Weather)

/-- Critical target rectangle. -/
structure Goal (t : ℕ →₀ Pole K) : Prop where
  area : s.spec = w.σ
  place : s.Placed 0 0 t
  high : s.High t
  x : s.width t s.x = w.h
  y : s.width t s.y = w.μ

structure Chart (F : Profile K) extends s.Warm where
  t : ℕ →₀ Pole K
  goal : s.Goal w t
  q : Place ℚ
  spare : q ≠ sky
  gentle : Gentle F
  enough : w.μ + 1/(w.L:ℝ) ≤ F.moment
  le : F.moment ≤ w.L

def share (i : ℕ) : ℝ≥0 := ⟨w.part i, (w.part_pos i).le⟩

namespace Chart

variable {s w} {F : Profile K} (b : s.Chart w F)

/-- The planned stages. Y expansion using spare pin.
X expansion: charge fee, then use spare. -/
def atStage (i : ℕ) : Stage K where
  toToll := w.toll i
  F := share w i • F
  q := b.q
  f := w.fee i
  ℓ := w.width i
  t :=
    b.t + Finsupp.single s.y (coin K b.q ((share w i • F).moment - w.μ))
        + Finsupp.single s.x (ink K (w.fee i))
        + Finsupp.single s.x (coin K b.q (w.width i - w.h - w.fee i))

lemma seam_le (i : ℕ) : (b.atStage i).F ≤ F := scale_le (w.part_le i)

lemma fit (i : ℕ) : s.Fit (b.atStage i).toPort := by
  have pm : 0 < F.moment :=
    (add_pos_of_pos_of_nonneg w.pos (by positivity)).trans_le b.enough
  have m : 0 < (b.atStage i).F.moment :=
    (mul_pos (w.part_pos i) pm).trans_le (Profile.moment_smul F (share w i)).ge
  have pl : s.Placed (w.fee i) 0 (b.atStage i).t := by
    have y := b.goal.place.add_y (Stamp.foreign b.spare
      ((share w i • F).moment - w.μ))
    have z := (y.add_x (Stamp.ink (w.fee i))).add_x
      (Stamp.foreign b.spare (w.width i - w.h - w.fee i))
    rw [zero_add, zero_add, add_zero] at z
    exact z
  have x : s.width (b.atStage i).t s.x = w.width i := by
    simp only [atStage, width_add, width_add' _ b.ne.symm, coin_width, ink_width, b.goal.x]
    ring
  have y : s.width (b.atStage i).t s.y = (b.atStage i).F.moment := by
    simp only [atStage, width_add, width_add' _ b.ne, coin_width, b.goal.y]
    ring
  exact ⟨pl, pl.high b.toWarm ((w.wide i).le.trans x.ge) (m.le.trans y.ge),
    w.fee_nn i, b.gentle.smul _, x, y, w.wide i, m, b.spare⟩

lemma safe (i : ℕ) (hi : i ≤ w.last) : s.Safe (b.atStage i) w.C w.h := by
  have a := b.fit i
  refine ⟨a, w.fair hi, w.covered i ?_, w.hp.le, w.long i⟩
  rw [a.place.vol b.toWarm a.high, a.x, a.y, b.goal.area]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Profile.moment_le_moment (b.seam_le i)).trans b.le) a.length.le) w.nn

lemma step (i : ℕ) : Next (b.atStage (i+1)) w.C w.h (b.atStage i) := by
  refine ⟨w.fee_mono (Nat.le_succ _), ?_, w.radius_step i, w.cost_step i⟩
  have m : share w (i+1) ≠ 0 := (show (0:ℝ≥0) < share w (i+1) from w.part_pos _).ne'
  exact ⟨share w i / share w (i+1),
    by simp only [atStage, smul_smul, div_mul_cancel₀ _ m], w.slack i⟩

lemma dock : s.Dock (b.atStage 0) w.h b.t := by
  refine ⟨w.fee_zero, b.goal.high, (share w 0 • F).moment - w.μ, ?_, ?_⟩
  · simp only [atStage, Profile.moment_smul]
    exact w.dock b.enough b.le
  · simp [atStage, w.fee_zero]

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
