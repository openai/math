module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Nominal
public import OAI.NumberTheory.Langlands.Port.Stamp
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Restriction of paired placements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

open scoped Ac

section

variable {C D : Ac} [Tensor C] [Tensor D]

theorem mapped_inl (F : TFun C D) (X Y : C) :
    (Port.inl X Y).map F =
      (Port.inl (F X) (F Y)).trans (.ofIso (F.mul X Y)) := by
  rw [Port.inl_ofIso, Port.inl, Port.map_mk]
  apply congrArg
  apply IsoA.ext
  change (F.mul X Y).hom ≫ₐ F.map (aid _) = _
  rw [F.map_aid,Mor.seq_aid]

theorem mapped_inr (F : TFun C D) (X Y : C) :
    (Port.inr X Y).map F =
      (Port.inr (F X) (F Y)).trans (.ofIso (F.mul X Y)) := by
  rw [Port.inr, Port.inr, Port.trans_mk_ofIso, Port.map_mk]
  apply congrArg
  exact IsoA.ext (F.braid Y X)

end

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]

def pairIso (a b : Word) :
    (M.wordRow a * M.wordRow b).Iso (M.wordRow (a.pair b)) :=
  ⟨M.m.bundleT.mul (W.obj a).inB (W.obj b).inB,rfl⟩

variable {a b : Word} (e : a.Placement) (f : b.Placement)
    (h : Disjoint e.range f.range)

def pairPort : Port (M.wordRow a * M.wordRow b).obj M.hubRow.obj :=
  (Port.ofIso (M.pairIso a b).toIsoA).trans (M.land (e.pair f h))

theorem inl_pairPort :
    (Port.inl (M.wordRow a).obj (M.wordRow b).obj).trans (M.pairPort e f h) = M.land e := by
  unfold pairPort
  rw [← Port.trans_assoc]
  have he : W.port (a.inl b) = Port.inl (W.obj a).inB (W.obj b).inB :=
    Ctx.Emb.port_inl ..
  have k := M.quality.land_pull (a.inl b) (e.pair f h)
  erw [he, mapped_inl] at k
  exact k.symm

theorem inr_pairPort :
    (Port.inr (M.wordRow a).obj (M.wordRow b).obj).trans (M.pairPort e f h) = M.land f := by
  unfold pairPort
  rw [← Port.trans_assoc]
  have he : W.port (a.inr b) = Port.inr (W.obj a).inB (W.obj b).inB :=
    Ctx.Emb.port_inr ..
  have k := M.quality.land_pull (a.inr b) (e.pair f h)
  erw [he, mapped_inr] at k
  exact k.symm

variable [LMS.CompletionTheory.{0}] {v : M.S.Place}
    (x : v.system (M.wordRow a)) (y : v.system (M.wordRow b))

def pairWord : v.system (M.wordRow (a.pair b)) :=
  v.system.act (M.pairIso a b) (v.system.mul x y)

theorem placedPt_pair :
    M.placedPt (e.pair f h) (M.pairWord x y) =
      (M.pairPort e f h).sys v (v.system.mul x y) := by
  unfold placedPt pairWord pairPort
  erw [Port.sys_trans (A := M.wordRow a * M.wordRow b)
    (B := M.wordRow (a.pair b)) (C := M.hubRow), Port.sys_ofIso]

theorem stamp_pair :
    Port.Stamp (M.land e) x (M.placedPt f y)
      (M.placedPt (e.pair f h) (M.pairWord x y)) := by
  rw [placedPt_pair, placedPt, ← inl_pairPort _ _ _ h, ← inr_pairPort _ _ _ h]
  exact Port.Stamp.installed ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
