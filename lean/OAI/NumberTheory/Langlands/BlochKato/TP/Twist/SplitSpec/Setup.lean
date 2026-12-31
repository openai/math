module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.CollapseTile
import Mathlib.Tactic.Linarith

/-!
# Setting up the dial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace SplitSpec
variable (s : SplitSpec μ) (D : Setting)

/-- The dial polynomial. Sweep u by the extra marker. -/
def rotor : Poly (Option μ) := Z * over s.u + over s.v

lemma at_zero : plug none 0 s.rotor ≠ 0 := by
  simpa [rotor, plug_Z, plug_none] using nz s.hv.2

lemma at_one : plug none 1 s.rotor ≠ 0 := by
  simpa [rotor, plug_Z, plug_none] using nz s.hn

lemma rotor_nz : s.rotor ≠ 0 := by
  intro h; exact s.at_zero (by rw [h, map_zero])

lemma linear : Rate.Linear s.rotor :=
  (z_linear.mul_over s.hu).add (over_linear s.hv) s.rotor_nz

lemma neg_good : Good (-s.u) := ⟨s.hu.1.neg, neg_ne_zero.mpr s.hu.2⟩

lemma bin_zero : root 0 * over (-s.u) + s.rotor = over s.v := by
  rw [root_zero, map_neg, mul_neg, rotor, neg_add_cancel_left]

lemma bin_one : root 1 * over s.u + over s.x = s.rotor := by
  rw [root_one, sub_mul, one_mul, x, map_add, ← add_assoc, sub_add_cancel, rotor]

def entry := Rate.pair (root 0 * over (-s.u)) s.rotor
def exitRate := Rate.pair (root 1 * over s.u) (over s.x)

def spanMax : ℝ := (s.r : ℝ) + s.step

lemma span_nonneg : 0 ≤ s.spanMax :=
  add_nonneg (Rat.cast_nonneg.mpr s.pos.le) (Rat.cast_nonneg.mpr s.step_pos.le)

def firstFee := D.cheap s.entry s.spanMax

/-- Pays the exit binary charge or the price of dropping the extra rotor dye. -/
def nextFee := s.firstFee D + D.cheap s.exitRate s.spanMax

/-- Final slack also covers the collapse tax. -/
def budget := s.firstFee D + s.nextFee D + D.tax s.spanMax

lemma first_nonneg : 0 ≤ s.firstFee D := D.cheap_nonneg _ s.span_nonneg

lemma first_le : s.firstFee D ≤ s.nextFee D :=
  le_add_of_nonneg_right (D.cheap_nonneg _ s.span_nonneg)

lemma exit_le : D.cheap s.exitRate s.spanMax ≤ s.nextFee D :=
  le_add_of_nonneg_left (s.first_nonneg D)

lemma first_budget : s.firstFee D ≤ s.budget D :=
  (le_add_of_nonneg_right ((s.first_nonneg D).trans (s.first_le D))).trans
    (le_add_of_nonneg_right (D.cheap_nonneg _ s.span_nonneg))

lemma budget_nonneg : 0 ≤ s.budget D := (s.first_nonneg D).trans (s.first_budget D)

lemma drop_rotor : dye s.rotor D.d ≤ bump (s.nextFee D) (D.d, 0) := by
  have h : s.entry.covers s.rotor := Rate.pair_right s.linear _
  refine (h.drop D.hn).trans (bump_mono (le_trans ?_ (s.first_le D)) le_rfl)
  exact s.entry.pay_mono (add_nonneg (mul_nonneg s.span_nonneg D.w.l_nonneg)
    (mul_nonneg (Rat.cast_nonneg.mpr D.hn) D.w.k_nonneg)) le_rfl

def ell := s.r + D.d
def run := s.ell D + D.d

lemma le_ell : D.d ≤ s.ell D := le_add_of_nonneg_left s.pos.le
lemma ell_nonneg : 0 ≤ s.ell D := D.hn.trans (s.le_ell D)
lemma le_run : D.d ≤ s.run D := le_add_of_nonneg_left (s.ell_nonneg D)
lemma run_nonneg : 0 ≤ s.run D := D.hn.trans (s.le_run D)

def seed := press s.v (s.run D)

def blade := dye s.rotor (s.ell D)

def Thin : Prop := 4 * (D.d : ℝ) ≤ s.step

namespace Thin
variable {s D} (h : s.Thin D)
include h

lemma gap : (D.d : ℝ) + D.d ≤ (s.step : ℝ) / 2 := by unfold Thin at h; linarith

lemma gap' : (D.d : ℝ) + D.d ≤ s.step :=
  h.gap.trans (half_le_self (Rat.cast_nonneg.mpr s.step_pos.le))

lemma double : (D.d : ℝ) + D.d ≤ s.spanMax :=
  h.gap'.trans (le_add_of_nonneg_left (Rat.cast_nonneg.mpr s.pos.le))

lemma band : (D.d : ℝ) ≤ s.spanMax :=
  (le_add_of_nonneg_right (Rat.cast_nonneg (K := ℝ) |>.mpr D.hn)).trans h.double

lemma run : (s.run D : ℝ) ≤ s.spanMax := by
  unfold SplitSpec.run SplitSpec.ell; push_cast; rw [add_assoc]; exact add_le_add le_rfl h.gap'

lemma ell : (s.ell D : ℝ) ≤ s.spanMax :=
  (Rat.cast_le.mpr (le_add_of_nonneg_right D.hn)).trans h.run

end Thin
end SplitSpec
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
