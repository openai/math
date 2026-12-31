module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Speaker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Lantern

/-!
# Emission capability

A periodic vacuum station, equipped with damping, and a threshold for
fast emissions on **both** sides. See PRS VI.B (and VI.D for use in
disk construction). The dyadic repetition length is in ticks; the
threshold is per unit log-scale, so it still makes sense across changes
of period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Rect
open scoped ContDiff

/-- Ready at the given threshold. `H` measures available regularity and
height of gap control (cf. `CanEmit`). When using the speaker one may
have to work at a lower height to account for derivatives in settings. -/
structure Light (H p : ℕ) (a : Lantern) : Prop where
  ticks : 2 ≤ p
  pos : 0 < a.rate
  sound : Sound H a.g X
  echo : Echo p a.g
  cd : ∀ x ∈ X, ContDiffAt ℝ ∞ a.T x
  period : Echo p a.T
  emit (b : Bool) : (lensSpeaker b a.g a.T).CanEmit H (Cyl.shift p) a.rate

/-- Can gain a dimension (or more) on each side, by lowering the
threshold. -/
structure Rise (H p : ℕ) (a : Lantern) (β : ℝ) : Prop where
  rate : β ≤ a.rate
  low : Light H p (a.tune β)
  rank (b : Bool) :
    (lensSpeaker b a.g a.T).rank (Cyl.shift p) a.rate <
    (lensSpeaker b a.g a.T).rank (Cyl.shift p) β

variable {l H p : ℕ} {a : Lantern} {β : ℝ}

theorem Light.period_ge_one (h : Light H p a) : 1 ≤ Cyl.shift p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h.ticks
  rw [Cyl.shift, Int.cast_natCast]
  calc
    (1 : ℝ) = 2 * (1 - 2⁻¹) := by norm_num
    _ ≤ _ := mul_le_mul hp (Real.one_sub_inv_le_log_of_pos (by norm_num)) (by norm_num)
      (by positivity)

theorem Light.mono (h : Light H p a) (hl : l ≤ H) : Light l p a :=
  { h with
    sound := { h.sound with cd := fun x hx => (h.sound.cd x hx).of_le (by exact_mod_cast hl) }
    emit := fun b => (h.emit b).of_le hl }

theorem Rise.mono (h : Rise H p a β) (hl : l ≤ H) : Rise l p a β :=
  { h with low := h.low.mono hl }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
