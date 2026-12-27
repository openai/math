module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation

/-!
# Mount the cast on the drama: axis parameters, cells and physical boxes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Cast Ramp P2

variable {R : Realization} {p : Nat.Primes}

namespace Wet

variable (w : Wet R p)

/-- Offsets to the reference pole, at p and at two fixed auxiliary primes. -/
def markAt (a b c : ℝ) : RefinedPole p :=
  (Rim.base R p).pole + RefinedPole.ofDuration (a • w.val) +
    auxiliaries p ((b - 1) * R.b) (c * R.b)

theorem markAt_mono {a b c d e f : ℝ} (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    w.markAt a b c ≤ w.markAt d e f := by
  refine add_le_add (add_le_add le_rfl (map_rel _
    (smul_le_smul_of_nonneg_right ha w.nonneg))) ?_
  exact auxiliaries_mono _
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hb 1) R.b_pos.le)
    (mul_le_mul_of_nonneg_right hc R.b_pos.le)

theorem mass_markAt (a b c : ℝ) : mass (w.markAt a b c) = (a + b + c) * R.b := by
  rw [markAt, map_add, map_add, ← Rim.wd_dead _ (Rim.live_base R p), Rim.wd_base,
    mass_auxiliaries, RefinedPole.mass_ofDuration, Duration.mass_smul, w.mass_val]
  ring

theorem rot_markAt (α a b c : ℝ) :
    poleRot α (w.markAt a b c) = (w.rot α).markAt a b c := by
  have fixed (r s : ℝ) : poleRot α (auxiliaries p r s) = auxiliaries p r s :=
    RefinedPole.ext rfl (map_zero (wetRot α))
  simp [markAt, fixed, wetRot_smul]

end Wet

namespace Rim

variable (w : Wet R p)

def act (x : Act) : Rim p where
  pole := w.markAt x.wet x.dry x.gate
  live := x.live
  depth := x.depth • w.val
  nonneg := smul_nonneg x.positive w.nonneg
  good h := (w.mass_markAt ..).symm ▸ mul_nonneg (x.good h) R.b_pos.le

variable {x y z : Act}

theorem act_live : (act w x).live ↔ x.live := .rfl

theorem act_pole : (act w x).pole = w.markAt x.wet x.dry x.gate := rfl

theorem act_depth : (act w x).depth = x.depth • w.val := rfl

theorem act_lower :
    (act w x).lower = w.markAt (x.wet - x.depth) x.dry x.gate := by
  rw [lower, act_pole, Wet.markAt, act_depth, Wet.markAt, sub_smul, map_sub]
  abel

theorem act_mono : Monotone (act w) := fun _ _ h ↦
  ⟨w.markAt_mono h.wet h.dry h.gate, h.more, fun l ↦ by
    rw [act_lower, act_lower]
    exact w.markAt_mono (h.tail l) h.dry h.gate⟩

theorem act_rot (α : ℝ) :
    (act w x).rot α = act (w.rot α) x :=
  Rim.ext (w.rot_markAt ..) rfl (wetRot_smul ..)

theorem act_dead (h : ¬ x.live) :
    (act w x).wd = x.width * R.b := by
  rw [wd_dead _ (show ¬(act w x).live from h), act_pole, w.mass_markAt]
  rfl

theorem act_wd (h : x.live) : (act w x).wd = x.depth * R.b := by
  rw [wd_live _ (show (act w x).live from h), act_depth, Duration.mass_smul, w.mass_val]

theorem act_jog (h : x.Jog y) :
    apart ((act w y).pole - (act w x).pole) (RefinedPole.ofDuration (act w y).depth) := by
  rw [RefinedPole.apart_ofDuration_right]
  simp [act_pole, Wet.markAt, auxiliaries_here, h.wet, Apart.zero_left]

theorem act_apart (h : x.Split y z) :
    apart ((act w z).pole - (act w x).pole) ((act w z).pole - (act w y).pole) := by
  simp only [RefinedPole.apart_iff, act_pole, Wet.markAt,
    RefinedPole.away_sub, RefinedPole.away_add, RefinedPole.away_ofDuration, add_zero,
    RefinedPole.here_sub, RefinedPole.here_add, RefinedPole.here_ofDuration, auxiliaries_here,
    add_sub_add_left_eq_sub]
  constructor
  · exact auxiliaries_apart _
      (h.dry.imp (fun e => by rw [e]) (fun e => by rw [e]))
      (h.gate.imp (fun e => by rw [e]) (fun e => by rw [e]))
  · rcases h.wet with e | e
    · rw [e, sub_self]; exact Apart.zero_left _
    · rw [e, sub_self]; exact Apart.symm (Apart.zero_left _)

theorem act_passive : act w passive = base R p := by
  refine Rim.ext ?_ rfl ?_
  · rw [act_pole]
    change w.markAt (-0) 1 0 = _
    simp [Wet.markAt, auxiliaries_zero]
  · rw [act_depth]
    exact zero_smul _ _

def roll (s : Seg) : Rim p := act w (win s)

variable (s : Seg)

@[simp] theorem live_roll : (roll w s).live := trivial
theorem depth_roll : (roll w s).depth = s.w • w.val := rfl

theorem pole_roll :
    (roll w s).pole = (base R p).pole + RefinedPole.ofDuration ((-s.lo) • w.val) := by
  change w.markAt (-s.lo) 1 0 = _
  simp [Wet.markAt, auxiliaries_zero]

theorem lower_roll :
    (roll w s).lower = (base R p).pole + RefinedPole.ofDuration ((-s.hi) • w.val) := by
  rw [roll, act_lower]
  have : (win s).wet - (win s).depth = -s.hi := by
    change -s.lo - (s.hi - s.lo) = -s.hi; ring
  rw [this]
  change w.markAt _ 1 0 = _
  simp [Wet.markAt, auxiliaries_zero]

theorem wd_roll : (roll w s).wd = s.w * R.b := act_wd w (x := win s) trivial

theorem roll_anti : Antitone (roll w) := (act_mono w).comp_antitone win_anti

end Rim

namespace State

variable {I : Type} (w : I → Wet R p)

def mount (x : I → Act) : State p I := rect fun i ↦ .act (w i) (x i)

theorem mount_mono : Monotone (mount w) :=
  fun _ _ h => rect_mono fun i ↦ Rim.act_mono _ (h i)

theorem mount_rot {α : ℝ} {v : I → Wet R p} (e : ∀ i, (w i).rot α = v i) (x) :
    (mount w x).rot α = mount v x :=
  State.ext (funext fun i => by
    change (Rim.act ..).rot α = Rim.act ..
    rw [Rim.act_rot, e]) rfl

theorem mount_lull : mount w (lull I) = base R p I :=
  State.ext (funext fun i => Rim.act_passive (w i)) rfl

/-- State of an exponent box, in coordinates normalized to unit cells. -/
def canvas (s : I → Seg) : State p I :=
  rect fun i ↦ .roll (w i) (s i)

variable (s : I → Seg)

@[simp] theorem rim_canvas (i : I) : (canvas w s).rim i = Rim.roll (w i) (s i) := rfl
@[simp] theorem seam_canvas : (canvas w s).seam = 0 := rfl
@[simp] theorem canvas_live : (canvas w s).AllLive := fun _ => trivial

theorem canvas_anti : Antitone (canvas w) := (mount_mono w).comp_antitone screen_anti

theorem canvas_rot {α : ℝ} {v : I → Wet R p} (e : ∀ i, (w i).rot α = v i) :
    (canvas w s).rot α = canvas v s :=
  mount_rot w e (screen s)

end State

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
