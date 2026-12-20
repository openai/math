module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Needle
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Click
import OAI.NumberTheory.RankCircuits.Leaf.NormalSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

def tune (v : Temp z.E) : Spot z :=
  ⟨fun i => ⟨n.flake v i, fun t => PaverOK.pinned (n.clean v i t)⟩, by legal⟩

@[legal] theorem legal_tune : Legal n.tune := by unfold tune; legal

def air (v) := (n.tune v).play

@[legal] theorem legal_air : Legal n.air := by unfold air; legal

theorem mute : n.air (silence z.E) = 0 :=
  Pile.blank _ fun _ => n.flake_silence _

variable {v w : Temp z.E}

open _root_.OAI.NumberTheory.RankCircuits.Normal Arena.Pt

theorem tail_air (mv : Audible v) (mw : Audible w) (a) :
    (n.air v).tail (n.air w) a = rtail (topS.res (volume v w)) a := by
  apply (sq_eq_sq₀ (Arena.Pt.tail_nonneg ..) (rtail_nonneg ..)).mp
  have m := vol_mod mv mw
  have e := res_tail m a.mod
  rw [Scale.res_val] at e
  rw [← e, ← Scale.res_pow (by trop)]
  have h : ((n.stem v).profile (n.stem w) (z.main.G.res a.val)).val =ₐ[topS.v]
      ((n.air v).tail (n.air w) a ^ 2).val := (n.tune v).profile (n.tune w) a
  rtrop [n.profile_stem mv mw a.val a.mod]

theorem d_air (mv : Audible v) (mw : Audible w) :
    (n.air v).d (n.air w) = topS.res (volume v w) := by
  apply (sq_eq_sq₀ (d_nonneg ..) (by rtrop [vol_mod mv mw,vol_nn v w])).mp
  have h := Arena.Pt.tail_sum (n.air v) (n.air w) 0
  rw [shift_zero,neg_zero] at h
  rw [← h,n.tail_air mv mw,n.tail_air mw mv,vol_comm w v]
  -- Replaces specialized proof using a second moment step as in Leaf.Normal tail_le.
  simpa using rtail_sum (topS.res (volume v w)) 0

private theorem turn (p : HPerm (Ear z.E)) (e : tooth w = tooth v)
    (h : XTR.precision.Tiny (Signal.rate (fun i => n.book.flag w (p i)) (n.book.flag v)).val) :
    action z p (n.air v) = n.air w := by
  have q := (n.tune w).act_shift p
  rw [Spot.agree ((n.tune w).shift p) (n.tune v) (n.transpose p e h)] at q
  exact q

theorem spin (p) (mv : Audible v) :
    action z (XTR.relay (XTR.sew p)) (n.air v) = n.air (XTR.spin p v) :=
  n.turn _ (by unfold tooth Soft; simp only [spin_loud]) (n.book.cov (coord mv) p)

theorem keep_red (s) (g : HPerm (Blob z.E)) (b : Broad g) (k : XTR.Preserves g s) :
    action z (XTR.relay g) (n.air (red s)) = n.air (red s) :=
  n.turn _ rfl (n.book.keep_pos s g (ticket_wants _ g b) k)

theorem keep_blue (s) (g : HPerm (Blob z.E)) (b : Broad g) (k : XTR.Preserves g (XTR.oppSet s)) :
    action z (XTR.relay g) (n.air (blue s)) = n.air (blue s) :=
  n.turn _ rfl (n.book.keep_neg s g (ticket_wants _ g b) k)

theorem click {p} (t : topS.Tiny (touched p)) (v) :
    action z p (n.air v) = n.air v := (n.tune v).click t
