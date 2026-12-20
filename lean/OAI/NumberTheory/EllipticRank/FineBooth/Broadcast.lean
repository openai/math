module

public import OAI.NumberTheory.EllipticRank.FineBooth.Timeline
public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm
public import OAI.NumberTheory.RankCircuits.Freeze.Transit
public import OAI.NumberTheory.RankCircuits.VF.Config

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

set_option synthInstance.maxSize 4096
variable {z : Archive}

open Zoom

open VF Square

def matrix (z : Archive) (v : Move) :=
  awaken z.E (z.k.pm (moveActor z.E v))

theorem paid_motion (z : Archive) (v) : Paid z (matrix z v) := by
  unfold matrix awaken
  rw [NF.strand_pm]
  exact ⟨NF.full_pm _ _,by rw [NF.price_pm]; trop⟩

def broadcast (x : (V z).Pt) (h : Hist) (C : Course z) (f : Fuel) (v : Move) :=
  (V z).act C.pilot ((drive z (matrix z v)
    (run f (start x h) final.terminal)).clip (S.res amplitude))

@[legal] theorem legal_broadcast : Legal (@broadcast z) := by
  unfold broadcast matrix awaken
  legal

theorem shift_packet (s : Shift z) (C : Course z) (x) :
    s.act ((V z).act C.pilot x) = (V z).act C.pilot (s.act x) := by
  refine s.commutes C.clearance.ready ?_ x
  intro σ
  rw [Course.packet,C.board_apply]
  exact (NF.ditto_comm ..).symm

/-- Fine cover of a price anchor. -/
structure Cover (x : (V z).Pt) (y : z.High.Pt) : Prop where
  held : Held x
  box : x.box (S.res amplitude)
  thin : below x = y

theorem coverage [z.Ukulele] {x : (V z).Pt} (p : x.Fits gS) (r : Held x) (h C f v) :
    Cover (broadcast x h C f v)
      (C.high (z.Zdrop ((z.motion v (z.harp.activate (down x) h f)).clip (topS.res amplitude)))) where
  held s := by
    rw [broadcast,shift_packet,Arena.Obj.Iso.map_clip,
      shift_drive (paid_motion z v),shift_run,shift_start,r s]
  box := (Arena.Obj.Iso.box ..).mpr (Pt.clip_box _ (by rtrop))
  thin := by
    have p₀ : x.Fits topS := p.up (by trop)
    have p₁ : (start x h).Fits topS := timeline_fits x h _ p₀
    have p₂ := run_fits f _ final.terminal p₁
    let u := drive z (matrix z v) (run f (start x h) final.terminal)
    have p₃ : u.Fits topS := ((drive z _).embeds.fits_iff _).mpr p₂
    have p₄ : (u.clip (S.res amplitude)).Fits gS := Pt.fits_clip _ (by rtrop)
    calc
      _ = C.high (below (u.clip (S.res amplitude))) :=
        z.High.drop_act (h := S) (by trop) p₄ C.pilot
      _ = _ := by
        rw [← down_below p₄,
          down.clip p₃ (tracks_res (by trop) (by trop : topS.Mod amplitude))]
        unfold u
        rw [drive_down (paid_motion z v) p₂,down_run _ _ p₁,down_start x p₀]
        rfl
