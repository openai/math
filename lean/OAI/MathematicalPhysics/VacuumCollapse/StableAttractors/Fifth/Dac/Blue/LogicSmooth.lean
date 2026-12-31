module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicStage

/-!
# Putting together the smoother

Three axial stages, then a conjugating flip (screen tile), then a restore route.
The three stages narrow even rough inputs (in the inherited ball) in the actual pared computation,
tested by analytic arcs along logical translations which can be absorbed axis
by axis. We prove this across the full profile, not just the central reduction.
See the parallel argument for central smoothness in Axial.

In each assembly proof, look for the only change of caps:
substitute the improved ball after stage three. The flip
then takes its inputs at the new cap.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open Scale
open Ep (K)
open Relay (model)
open scoped Relay

variable [Epoch]

section

variable {E : Mode} {s : ℋ Socket} {x : ℋ Profile}

/-- To narrow, test fine shifts in the logical frame. -/
theorem Ball.narrow (hx : Ball E E.w s x)
    {F : Mat 3} (hF : Frame F)
    (hp : ∀ v : ℋ (X 3), K.Fine E.d v → Travels .arc (F.mv v) (fun _ => x)) :
    Ball E E.d s x := by
  refine ⟨hx.toSplit, hx.rapid.renew_band (band_all_of_plot hx.rapid.band
    hx.rapid.pays ?_)⟩
  rw [max_eq_left E.dlo]
  intro y v hv
  have g := hp _ ((K.const_bd F.inv).mvFine hv) y
  simpa only [Mat.mv_inv_mv hF.det] using g

end

namespace Smooth

section
variable [Cur] (s : Smooth)

def triple (f : LF) (k : ℤ) (x : Profile) :=
  s.third.op f (k+δ+δ) (s.second.op f (k+δ) (s.first.op f k x))

def tile : Tile := ⟨s.flip, [], flipFrame, 0⟩

/-- The conjugating flip. -/
def turn (f : LF) (k : ℤ) (x : Profile) :=
  s.tile.op f k ![s.tile.pump 0 f k, s.tile.pump 1 f k, x]

def mask : Scalar := fun p =>
  s.tile.load * (s.tile.stamp 0 p * s.tile.stamp 1 p)

def softener : Softener :=
  ⟨s.first.axial, s.second.axial, s.third.axial, s.restore.mask * s.mask⟩

/-- Full pared smoother at input epoch k. -/
def op (f : LF) (k : ℤ) (x : Profile) :=
  s.restore.pass f (k+δ+δ+δ+δ) (s.turn f (k+δ+δ+δ) (s.triple f k x))

/-- Its central model includes reconstruction between raw
blurring and final conjugation/masking. -/
def central := s.softener.central

theorem timed (k : ℤ) : k+δ+δ+δ+δ+s.restore.ticks = k+D := by
  simp only [restore]
  ring

theorem scene : s.tile.scene = model := single_scene ..

/-- Frame match for entry to the flip. -/
theorem input : s.tile.src 2 = s.third.finish := by
  unfold Tile.src
  rw [scene]
  change (⟨_, (modelFrame 2).mm flipFrame⟩ : End) = _
  rw [flipFrame, ← Mat.mm_assoc, Mat.mm_inv (frame_model 2).det, Mat.one_mm]
  rfl

end

/-- Installation of all the parts, and scale. -/
structure Live (A : Audience) (E : Mode) (s : ℋ Smooth) : Prop where
  staged : Staged A s.plan
  scale : Ev (s.d = E.d)

namespace Live
open scoped EvRW Price
variable {A : Audience} {E : Mode} {s : ℋ Smooth} (H : Live A E s)
include H

theorem lit : Tile.Lit A E s.tile where
  toKey := H.staged.left.right.job.mono_key
  framed := framed_const frame_flip
  tx_here := .all rfl
  phase_here := .all (unmodulated _)
  price := .all rfl
  bd := Bd.zero

theorem pump0 : Tile.Pump s.tile 0 := H.lit.toKey.pumps 0

theorem pump1 : Tile.Pump s.tile 1 := H.lit.toKey.pumps 1

theorem first : Stage.Live A E s.first 2 :=
  ⟨H.staged.left.left.left.left, H.scale, .all rfl⟩

theorem second : Stage.Live A E s.second 0 :=
  ⟨H.staged.left.left.left.right, H.scale, .all rfl⟩

theorem third : Stage.Live A E s.third 1 :=
  ⟨H.staged.left.left.right, H.scale, .all rfl⟩

theorem restore : Route.Armed A s.restore := H.staged.right.route

variable [Ladder] [Shop]

theorem calibration : Cal 1 s.mask := by
  have h := ((H.lit.stamp H.pump0).mul (H.lit.stamp H.pump1)).scale H.lit.load_fixed
  have e : Ev (s.tile.load * (s.tile.amp 0 * s.tile.amp 1) = 1) := by
    evt []
    rw [Tile.load, scene]
    change _ * (_ * 1) = _
    rw [mul_one]
    exact mul_inv_cancel₀ (screen_ne model_ok straight_ok)
  evrw [e] at h
  exact h

theorem soft : Softener.Good s.softener E.d where
  le := lt_of_le_of_lt E.le (by price only)
  a := H.first.axial_good
  b := H.second.axial_good
  c := H.third.axial_good
  mask := by simpa only [softener, one_mul] using H.restore.cal.mul H.calibration

theorem smoother : Central.Smoother E.d s.central := H.soft.spec

/-! ## Smoothing -/

variable {f : ℋ LF} {x y : ℋ Profile}

/-- Testing all finer directions by absorbing shifts one
axis at a time. -/
theorem narrow (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Ball E E.d s.three (s.triple f k x) := by
  have h := H.third.ball hf (k+δ+δ) (H.second.ball hf (k+δ) (H.first.ball hf k hx))
  refine h.narrow (Axle.frame_frame 3) fun v hv => ?_
  have g : Flying (hf.trail .arc) E.w s.first.start 0 (fun _ => x) := by
    refine ⟨fun _ _ => hx, (travels_zero (.all (Mat.mv_zero _))).mpr ?_⟩
    exact fun p => .const_bd (hx.rapid.pays p)
  have v₁ := Fine.zero.add (fine_component hv 2)
  have v₂ := v₁.add (fine_component hv 0)
  have g₁ := H.first.absorb (T := (hf.trail .arc)) rfl k .zero (fine_coord hv 2) g
  have g₂ := H.second.absorb (T := (hf.trail .arc)) rfl (k+δ) v₁ (fine_coord hv 0) g₁
  have g₃ := H.third.absorb (T := (hf.trail .arc)) rfl (k+δ+δ) v₂ (fine_coord hv 1) g₂
  simp only [three_components] at g₃
  exact g₃.travels

/-! ## Central comparison

Start even with impure input; track the positive read through
the three axes. Can use reconstructed model after stage three
by negligible change.
-/

theorem pure_triple (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Pure E E.d s.third.finish (s.triple f k x)
      (K.recon (s.softener.raw (s.src.pos x))) := by
  have hx₀ : Axial.Soft (s.src.pos x) :=
    ⟨rapid_cont hx.rapid_pos, fun y => (hx.rapid_pos.pays y).mono neg_zero.le⟩
  have hm : Match s.first.start x (s.src.pos x) := by
    intro p
    change K.Bd _ (s.src.pos x (unit.mv p) - s.src.pos x p)
    simp only [unit, Mat.one_mv, sub_self]
    exact Bd.zero
  have hx₁ := H.first.axial_good.op hx₀
  have hx₂ := H.second.axial_good.op hx₁
  have h₁ := H.first.pure hf k hx hx₀ hm
  have h₂ := H.second.pure hf (k+δ) h₁.ball hx₁ h₁.read
  have h₃ := H.third.pure hf (k+δ+δ) h₂.ball hx₂ h₂.read
  have h : Pure E E.d s.third.finish (s.triple f k x) (s.softener.raw (s.src.pos x)) :=
    ⟨H.narrow hf k hx, h₃.neg, h₃.debris, h₃.read⟩
  refine h.change fun p => ?_
  simp only [Pi.sub_apply]
  simpa only [neg_sub] using ((H.soft.recon hx₀ p).2 (-bonus)).neg

theorem pure_turn (hf : GoodLF E f) (k : ℋ ℤ)
    {φ : ℋ Scalar} (hx : Pure E E.d s.third.finish x φ) :
    Pure E E.d s.restore.src (s.turn f k x) (s.mask * star φ) := by
  evrw [← Ev.all s.input] at hx
  have h := H.lit.pure₃ hf k (H.lit.pump_pure H.pump0 hf k)
    (H.lit.pump_pure H.pump1 hf k) hx
  unfold mask
  simpa only [← mul_assoc] using! h

/-- Output polarized; its positive read matches the result of
applying the central smoother to the input positive read. -/
theorem pure (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Pure E E.d s.dst (s.op f k x) (s.central (s.src.pos x)) := by
  have h := H.restore.pure hf (k+δ+δ+δ+δ)
    (H.pure_turn hf (k+δ+δ+δ) (H.pure_triple hf k hx))
  simp only [← mul_assoc] at h
  exact h

/-! ## Translation and locality -/

/-- Retain the same logical velocity (within LF constraint). -/
theorem flight {T : Trail E} {v : ℋ (X 3)} (hv : Velocity T.kind E.v v)
    (k : ℋ ℤ) {c : ℋ (ℝ → Profile)} (hx : Flight T E.w s.src v c) :
    Flying T E.d s.dst v (fun t => s.op (T.f t) k (c t)) := by
  have h₀ : Flying T E.w s.first.start v c := by
    change Flight _ _ _ (unit.mv v) _
    simp only [unit, Mat.one_mv]
    exact hx
  have h : Flying T E.d s.third.finish v (fun t => s.triple (T.f t) k (c t)) :=
    ⟨fun t ht => H.narrow (T.good t ht) k (hx.ball t ht),
      (H.third.flying hv (k+δ+δ) (H.second.flying hv (k+δ) (H.first.flying hv k h₀))).travels⟩
  evrw [← Ev.all s.input] at h
  exact H.restore.flying hv (k+δ+δ+δ+δ)
    (H.lit.flying₃ hv (k+δ+δ+δ) (H.lit.pump_flying H.pump0 hv _)
      (H.lit.pump_flying H.pump1 hv _) h)

/-- Fourth conjugation restores the scale factor in
local comparison. Total delay D. -/
theorem twins {P : Pairing E} {k k' : ℋ ℤ} (hs : Shift P k k')
    {a : ℋ ℂ} (hx : Twins P E.w ⟨s.src, unit⟩ k a x y) :
    Twins P E.d s.dst (k+D) a (s.op P.f k x) (s.op P.g k' y) := by
  have hs₁ := hs.add δ
  have hs₂ := hs₁.add δ
  have hs₃ := hs₂.add δ
  have h₀ := H.third.twins hs₂ (H.second.twins hs₁ (H.first.twins hs hx))
  simp only [star_star] at h₀
  have h : Twins P E.d s.third.finish (k+δ+δ+δ) (star a)
      (s.triple P.f k x) (s.triple P.g k' y) :=
    ⟨H.narrow P.left k hx.left, H.narrow P.right k' hx.right, h₀.bd, h₀.touch⟩
  evrw [← Ev.all s.input] at h
  have h' := H.restore.twins (hs₃.add δ)
    (H.lit.twins₃ hs₃ (H.lit.pump_twins H.pump0 hs₃) (H.lit.pump_twins H.pump1 hs₃) h)
  simp only [one_mul, star_star, timed] at h'
  exact h'

/-! ## Delivery -/

/-- Account for optional extra gain at the end. -/
theorem sent {R : Performance E A} {k : ℋ ℤ} (hx : Seen R E.w s.src k x) :
    Sent R.r s.dst.socket (k+D) (K.val ^ s.extra • s.op R.r.lf k x) := by
  have h := H.third.deliver (H.second.deliver (H.first.deliver hx).seen).seen
  have hd : Delivered R E.d s.three (k+δ+δ+δ) (s.triple R.r.lf k x) :=
    ⟨H.narrow R.good k hx.ball, h.2⟩
  have h' := H.lit.deliver₃ H.pump0 (.all rfl) Job.mono_only
    (H.lit.pump_seen H.pump0 R _) (H.lit.pump_seen H.pump1 R _) hd.seen
  have hm := H.restore.restore h'.given
  simp only [timed] at hm
  exact hm

end Live

end Smooth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
