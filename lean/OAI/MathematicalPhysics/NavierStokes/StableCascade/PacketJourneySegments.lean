module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval


open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

/-- One of the three side boxes or (`none`) the box on its way to Main. -/
abbrev House := Option (Fin 3)

/-- A leg of travel. -/
inductive Leg
  /-- Side, from issue to Minus. -/
  | arrive
  /-- Direct, from Minus to Main. -/
  | toMain
  /-- Side, simultaneous with the direct trip. -/
  | sail
  /-- Side, from the time of landing in Main to issue. -/
  | issue
  deriving DecidableEq

namespace Leg

instance : Finite Leg := by
  let : Fintype Leg := ⟨{arrive, toMain, sail, issue}, by intro x; cases x <;> simp⟩
  infer_instance

/-- Does this box travel on this leg? -/
def opens (l : Leg) (h : House) : Prop := l = toMain ↔ h = none

open Analysis.AsymptoticField Set

/-- Start in slot time. -/
def start : Leg → ℝ
  | arrive => 0
  | toMain | sail => 0.055
  | issue => 0.130

/-- End in slot time. -/
def stop : Leg → ℝ
  | arrive => 0.020
  | toMain | sail => 0.130
  | issue => 1

variable (l : Leg)

private lemma times : 0 ≤ l.start ∧ l.start < l.stop ∧ l.stop ≤ 1 := by
  cases l <;> norm_num [start, stop]

lemma start_nonneg : 0 ≤ l.start := l.times.1
lemma start_lt_stop : l.start < l.stop := l.times.2.1
lemma stop_le_one : l.stop ≤ 1 := l.times.2.2

/-- Times of positions. -/
abbrev span := Icc l.start l.stop

/-- Times of velocities. -/
abbrev spin := Ico l.start l.stop

/-- Hyperreal times of positions. -/
abbrev full := Icc (Hyper.std l.start) (Hyper.std l.stop)

/-- Hyperreal times of velocities. -/
abbrev active := Ico (Hyper.std l.start) (Hyper.std l.stop)

lemma full_unit : l.full ⊆ Icc 0 1 := by
  apply Icc_subset_Icc
  · transfer i; exact l.start_nonneg
  · transfer i; exact l.stop_le_one

lemma mk_active (t : RepresentativeSequence ℝ) : Hyper.mk t ∈ l.active ↔ (Ev i, t i ∈ l.spin) := by
  transfer i
  rfl

lemma arrive_active : arrive.active = Ico 0 0.02 := by
  simp only [active, start, stop, Hyper.std_ofScientific, show Hyper.std (0 : ℝ) = 0 from rfl]
  norm_num

lemma sail_active : sail.active = Ico 0.055 0.13 := by
  simp only [active, start, stop, Hyper.std_ofScientific]
  norm_num

lemma toMain_active : toMain.active = Ico 0.055 0.13 :=
  sail_active

lemma issue_active : issue.active = Ico 0.13 1 := by
  simp only [active, start, stop, Hyper.std_ofScientific, show Hyper.std (1 : ℝ) = 1 from rfl]
  norm_num

variable [Scale] {g : Leg} {t : Hyper ℝ}

lemma full_mod (h : t ∈ g.full) : t.Moderate :=
  (Hyper.moderate_std _).between (Hyper.moderate_std _) h.1 h.2

lemma active_mod (h : t ∈ g.active) : t.Moderate :=
  full_mod (Ico_subset_Icc_self h)

end Leg
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
