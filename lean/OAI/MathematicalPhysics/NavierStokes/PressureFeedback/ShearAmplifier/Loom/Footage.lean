module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Setting the lens to the terminal

The signal readout is to be done on the hearing suffix (from gate B).
Supporting conventions: two changes of axes and two shears culminating
in the readout axes; ample time margins around focus.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol

/-!
## Lensing tape after track preparation

Shape and tangent transformation from lens coordinates (tilt α)
to last-slot coordinates (tilt α₂). a remains the short-path
launch used for shapes; e selects the endpoint for carrying tests
(retarded or advanced).
-/

section
open PlaneKinematics
variable [Scale]

/-- Wire settings: start, kick-frame slope variable, lens and kick
strengths. -/
structure Wire where
  a : 𝓡
  b : 𝓡
  L : 𝓡
  C : 𝓡

namespace Wire
variable (w : Wire)

def kickFlag : Flag := kicker w.b

/-- Strong shear on the planning shape. -/
def lens (g : 𝓡 → Shape) :=
  Shape.hor w.L w.a g

/-- Weak shear after change of flag. -/
def kick (g : 𝓡 → Shape) :=
  Shape.hor w.C w.a fun t => w.kickFlag.rotate (w.lens g t)

/-- Carried through both shears (with clock shifts integrated from `e`). -/
def dkick (e : 𝓡) (g v : 𝓡 → Shape) :=
  Shape.hor w.C e fun t => w.kickFlag.drotate (w.lens g t) (Shape.hor w.L e v t)

variable [Params]

/-- From kick axes to the final focus axes. -/
def finalFlag : Flag := incline w.b (α₂ - α)

/-- Viewed in final focus axes. -/
def shape (g : 𝓡 → Shape) (t : 𝓡) :=
  w.finalFlag.rotate (w.kick g t)

/-- Carried to final axes. -/
def test (e : 𝓡) (g v : 𝓡 → Shape) (t : 𝓡) :=
  w.finalFlag.drotate (w.kick g t) (w.dkick e g v t)

/-- For last-slot readout. -/
def state (g : 𝓡 → Shape) (t : 𝓡) : State :=
  (w.shape g t, Shape.clock (w.shape g) w.a t)

end Wire
end

/-!
## Ample recording room on both sides of each appointment

Gate B begins the hearing suffix. It lies before the reset hand-clock
around Gate H at .30.
-/

open Cadence KernelSynthesis PressureLaw
open BufferedCylinder (Day Hall Dates)
open scoped Estimates

variable [Scale] [p : Params]

omit p in
private lemma finish_lt : finish < 2 := by
  have h : finish - 1 < 1 := col_lt zero_le_one
    (by rw [Slot.norm_last_sub_one]; tfast)
  exact (sub_lt_iff_lt_add.mp h).trans_eq one_add_one_eq_two

lemma base_time : hand 16 ∈ focusRange := by
  have h : gap 612 < 1 / 2 :=
    col_lt (by positivity) (by trop [lin% p.B_pos 612])
  refine ⟨le_rfl, le_sub_iff_add_le.mpr ?_⟩
  exact ((add_lt_add (hand_bounds (by rw [norm_ofNat_col])).2 h).trans
    ((by norm_num : (0.301 + 1 / 2 : 𝓡) < 1).trans Slot.one_lt_last)).le

lemma span_focus : focusRange ⊆ PressureLaw.span :=
  Icc_subset_Icc (hand_mono (by norm_num)) (sub_le_self _ (cpowN_pos _).le)

variable [HarmonicTransfer.FarApart]

lemma focus_post {f} (hf : f ∈ focusRange) :
    f + 4 * Terminal.window ≤ finish :=
  le_sub_iff_add_le.mp (hf.2.trans (sub_le_sub_left (col_lt (cpowN_pos _).le (by tfast)).le _))

lemma pre_reset {f} (hf : f ∈ focusRange) : hand 0 ≤ f - 4 * Terminal.window := by
  refine le_trans ?_ (sub_le_sub_right hf.1 _)
  rw [le_sub_comm, hand_sub, sub_zero]
  exact (col_lt (mul_nonneg (by positivity) margin_pos.le) (by tfast)).le

lemma focus_low {f} (hf : f ∈ focusRange) :
    hand (-1) ≤ cutL f := by
  rw [← sub_le_sub_iff_left f]
  refine le_trans ?_ (sub_le_sub_right hf.1 _)
  rw [hand_sub]
  refine (col_lt (mul_nonneg (by norm_num) margin_pos.le) ?_).le
  have h := congrArg norm (cutL_u f)
  rw [u, norm_mul, norm_sub_rev] at h
  rw [show (16 - -1 : 𝓡) = 17 by norm_num]
  trop [h]

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [GridOK] [BufferedCylinder.Dates]

omit [HarmonicTransfer.FarApart] in
lemma gateB_reset : t1.gate nodeB < hand 0 :=
  (Dates.gate_strict GridOK.bh GridOK.h.lt.le).trans_eq
    (Dates.gate_mark.trans hand_zero.symm)

omit [HarmonicTransfer.FarApart] in
lemma gateB_gap : ‖hand 0 - t1.gate nodeB‖ = BufferedCylinder.scoreTime := by
  rw [show hand 0 = Day.gate Day.h
    from hand_zero.trans Dates.gate_mark.symm]
  exact Dates.gate_norm GridOK.bh GridOK.h.lt.le

lemma gateB_hand {x} (hx : ‖x‖ ≤ 1) : t1.gate nodeB < hand x := by
  refine sub_lt_sub_iff_left (hand 0) |>.mp (col_lt (sub_nonneg.mpr gateB_reset.le) ?_)
  rw [gateB_gap, hand_sub, zero_sub, norm_mul, norm_neg]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt (by tfast)

private lemma gateB_pos : 0 < t1.gate nodeB := by
  refine sub_lt_self_iff _ |>.mp (col_lt (hand_pos (x := 0) (by simp)).le ?_)
  rw [gateB_gap, hand_zero, show (0.30 : 𝓡) = 3 / 10 by norm_num]
  tfast

lemma gateB_short : finish - t1.gate nodeB ≤ 10000 :=
  (sub_le_self _ gateB_pos.le).trans (finish_lt.le.trans (by norm_num))

lemma focus_pre {f} (hf : f ∈ focusRange) : t1.gate nodeB ≤ f - 4 * Terminal.window :=
  gateB_reset.le.trans (pre_reset hf)

end

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
