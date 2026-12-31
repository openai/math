module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ReturnJ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.MegaLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReturnJLoc

/-!
# Reading prices from the source

For any port to the Mega hub from the image of a bundle of the original
arithmetic.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : R.Place} {w : M.S.Place} (s : Specialization v) (t : Specialization w)
    [s.Good] [t.Good] (h : M.m.place v = w)
    {A : Row R.B} (p : BPort (M.m.bundle A.bdl) M.hub)
    {X : A.bdl.Cut} {Y : M.space.pred Mat.one}
    (hY : M.repCut Y = p.cut (M.m.g.sub X))

include hY

theorem len_arrival : M.space.len Y = Ranked.rk X / A.dim := by
  have hd : (M.m.bundle A.bdl).rank = A.dim := M.m.rank_eq _
  rw [← M.quality.rank_repCut, hY, p.rank_cut, M.m.rank_g_sub, M.quality.rank, hd,
    one_div, ← div_eq_inv_mul]
  · rfl
  · rw [hd]; exact A.dim_pos

variable [IsDense R] [LengthComplete R.G] [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]

theorem prize_arrival (k : Key) (z : v.system A) :
    M.prize t (p.sys w (A := M.m.bundleR.row A) (M.m.loc h z)) (Cut.place (.single k) Y) =
      s.returnJ A z X / A.dim := by
  let B := M.m.bundleR.row A
  let C := M.hub.row M.quality.pos
  have hd : B.dim = A.dim := M.m.rank_eq _
  have hc : C.dim = 1 := M.quality.rank
  rw [M.prize_single, hY, t.returnJ_port (A := B) (B := C), hd, hc,
    one_div, ← div_eq_inv_mul]
  have he : t.returnJ B (M.m.loc h z) (M.m.g.sub X) = s.returnJ A z X :=
    M.m.returnJ_loc h s t z X
  rw [he]

theorem margin_arrival (k : Key) (z : v.system A) :
    M.margin t (p.sys w (A := M.m.bundleR.row A) (M.m.loc h z)) (Cut.place (.single k) Y) =
      (s.returnJ A z X - Ranked.rk z * Ranked.rk X) / A.dim := by
  have hz : Ranked.rk (M.m.loc h z) = Ranked.rk z := (M.m.loc h).rk_map z
  rw [margin, M.prize_arrival s _ _ p hY, Cut.rk_place, M.len_arrival p hY,
    Port.rk_sys, hz, sub_div, mul_div_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
