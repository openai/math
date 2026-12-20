module

public import OAI.NumberTheory.EllipticRank.IPC.Match

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

private lemma x_zero {U : Exact E.Ω} (l : T.base J.ub.box ≤ U) (y : tap A.y ≤ U) :
    tap J.X ≤ U :=
  Test.tap_sub (tap_zip (tap_left (h.src_side.trans l)) y)
    (tap_zip (h.ks.trans l) (h.iside.trans l))

private lemma right_bid :
    (A.cut.foyer T).Bid none
      (T.base J.ub.box + tap A.f.sym + tap A.p.sym + tap A.y + tap J.X +
        tap J.minor (-1) + tap J.cable (-1))
      (- wr b + we b + P.s.dust) := by
  have r := h.boot (J.ub.slide_good b h.g.toSafe h.bu (-1)) 0 0
  have p := J.ub.slide_price b h.g h.bu (d := -1) (by norm_num)
  change (A.cut.foyer T).Bid none
    (T.base J.ub.box + tap J.B (-1) + tap A.f.sym + tap A.p.sym) _ at r
  rw [zero_mul,zero_mul,add_zero,add_zero] at r
  rw [neg_one_mul] at p

  have j := Live.at_depth (h.live_y (A.cut.foyer T)) 0
  rw [Test.add_stamp,show (tap A.img).stamp 0 = tap A.img by simp,
    show (tap A.f.sym).stamp 0 = tap A.f.sym by simp] at j
  have r := (r.mono p).free j
    (Test.both ((tap_right h.src_side).trans (by skim)) (by skim))

  have u := h.send h.typeF (-1) 0 le_rfl
  rw [sub_zero,zero_mul,abs_neg,abs_one,add_zero,one_mul] at u
  change (A.cut.foyer T).May (tap J.Y (-1)) _ _ at u

  have r := r.use u (Test.both (tap_right (a := J.B) (by skim)) (by skim))
  exact r.down (Test.both (Test.both (Test.both (by skim) (h.x_zero (by skim) (by skim)))
    (Test.tap_sub (by skim) (tap_zip ((Test.subtap h.ks (by norm_num)).trans (by skim))
      tap_zero)))
    (Test.tap_sub ((Test.subtap h.iside (by norm_num)).trans (by skim)) (by skim)))

lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 + tap J.Y)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
  apply h.match_bid.stitch h.right_bid
  refine Test.Stitch.down (T := T.base J.ub.box + tap A.f.sym (Arm.m D) + tap A.p.sym +
    tap A.y + tap J.X 1 + tap J.minor + tap J.cable) ?_ ?_
  · refine .add (.add (.add (.add (.add (.add
      (.retain_plain ((T.base_le _).trans (by skim)) (by rw [T.base_stamp]; skim))
      ?_) ?_) ?_) ?_) ?_) ?_
    all_goals skim; linarith only
  · refine Test.both (Test.both (Test.both (Test.both (Test.both ?_ (by skim)) (by skim))
      (by skim)) (by skim))
      (J.cable_Y Test.snd_le (h.iside.trans (by skim)))
    exact (J.ub.reset b h.bu).trans (Test.both (by skim)
      (J.minor_B (by skim) (h.ks.trans (by skim))))

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
