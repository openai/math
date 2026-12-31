module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral

/-!
# Presenting an untyped cut to a camera

We see a cut `X` as an arithmetic cut `u`, presented via a port to a matrix
block of the mega-bundle. With matching ranks, heights and order are
read off directly. A local point on the camera row matched to a point
on the mega-bundle likewise allows reading pairings.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith Mat

variable {R : Arith} {W : Wires R} {M : Mega W} {d : Mat}

structure Shot (e : Frame d) (A : Row M.S.B) (i : BPort A.bdl (M.hub.array d))
    (X : Cut M.space) (u : A.bdl.Cut) : Prop where
  neutral : A.bdl.Neutral
  dim : (M.hub.array d).rank = A.bdl.rank
  showCut : ∃ p, Cut.place e p = X ∧ i.cut u = M.hub.arrayCut d (M.rep p)

variable [M.Quality] {e : Frame d} {A : Row M.S.B} {i : BPort A.bdl (M.hub.array d)}
    {X Y : Cut M.space} {x y : A.bdl.Cut}

namespace Shot

variable (hx : Shot e A i X x) (hy : Shot e A i Y y)

omit [M.Quality] in
theorem target_pos (hx : Shot e A i X x) : 0 < (M.hub.array d).rank :=
  hx.dim.symm ▸ A.rank_pos_bdl

include hx

include hy in
theorem le : x ≤ y ↔ X ≤ Y := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  obtain ⟨q,rfl,hq⟩ := hy.showCut
  rw [← i.cut_le_cut hx.target_pos, hp, hq, OrderIso.le_iff_le,
      M.quality.rep_le_rep, Cut.place_le_place]

omit [M.Quality] in
include hy in
theorem sup : Shot e A i (X ⊔ Y) (x ⊔ y) := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  obtain ⟨q,rfl,hq⟩ := hy.showCut
  refine ⟨hx.neutral, hx.dim, p ⊔ q, Cut.place_sup .., ?_⟩
  rw [i.cut_sup, hp, hq, M.rep.app_sup]
  rfl

theorem rank : Ranked.rk x = X.rk := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  have hr := i.rank_cut A.rank_pos_bdl x
  rw [hp, hx.dim, div_self A.rank_pos_bdl.ne', one_mul] at hr
  rw [Cut.rk_place]
  exact hr.symm.trans (M.quality.len_rep p)

theorem neg_height [Port.Observe] {g : M.space.Gauge} (r : M.Realizes g) :
    A.bdl.d x = -(g.cut X : EReal) := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  have hn := M.quality.neutral.array d
  have hd := i.d_cut hx.neutral hn hx.target_pos x
  rw [hp, hx.dim, div_self A.rank_pos_bdl.ne', EReal.coe_one, one_mul] at hd
  rw [← hd, ← hn.neg_height, RawPP.Height.cut_place]
  exact congrArg (fun t : ENNReal => -(t : EReal)) (r.rep p)

theorem d_real [Port.Observe] {g : M.space.Gauge} (r : M.Realizes g) (h : g.cut X ≠ ⊤) :
    A.bdl.d x = ↑(-(g.cut X).toReal : ℝ) := by
  rw [EReal.coe_neg, hx.neg_height r, EReal.coe_ennreal_toReal h]

theorem rat [Port.Observe] {g : M.space.Gauge} (r : M.Realizes g) (h : g.cut X ≠ ⊤) :
    A.bdl.Rational x :=
  Bundle.d_ne_bot.mp (by rw [hx.d_real r h]; exact EReal.coe_ne_bot _)

theorem prize [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] [Nonempty (Idx d)]
    {v : M.S.Place} (s : Specialization v) [s.Good]
    {z : v.system (M.hub.row M.quality.pos)} {w : v.system A}
    (hz : v.expand d z = i.sys v w) :
    M.prize s z X = s.returnJ A w x := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  rw [M.prize_place, Specialization.arrayJ, hz]
  have h := s.returnJ_port (B := (M.hub.row M.quality.pos).array d) i w x
  rw [show ((M.hub.row M.quality.pos).array d).dim = A.dim from hx.dim,
    div_self A.dim_pos.ne', one_mul] at h
  exact (congrArg (s.returnJ _ _) hp.symm).trans h

end Shot

variable [Nonempty (Idx d)]

theorem Side.exists_shot {z : Set Wire} {i : BPort A.bdl M.hub}
    (h : M.Side z A.bdl i) (sx : LocatedIn z X) (hx : X.In e.range) :
    ∃ x, Shot e (A.array d) (i.arrayB d) X x := by
  obtain ⟨t,ht,hz,hs⟩ := sx
  obtain ⟨p,hp⟩ := h.rep _ ht hz (hs.shadow ht e)
  refine ⟨A.bdl.arrayCut d p, h.neutral.array d, ?_, X.shadow e, Cut.place_shadow hx, ?_⟩
  · change _ = (A.bdl.array d).rank
    rw [M.hub.rank_array, A.bdl.rank_array, M.quality.rank, h.rank]
  · exact (i.cut_arrayB p).trans (congrArg _ hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
