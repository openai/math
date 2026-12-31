module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Zip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Costume
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Paired rectangles in normalized copies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Layout
namespace Booth

variable {L : Layout} {X Y : Word} {S : RankPP Mat} {U : S.Closed} {a b : Mat}
variable {B : L.Booth S (X.pair Y) U}
variable {p : B.store.pred a} {q : B.store.pred b}
variable {x : S.pred (L.block X a)} {y : S.pred (L.block Y b)}
variable (ep : B.view p = L.extend S.toPP (X.inl Y) x)
variable (eq : B.view q = L.extend S.toPP (X.inr Y) y)

include ep eq

theorem view_rect :
    B.view (B.store.rect p q) =
      S.pre (L.zip X Y a b).hom (S.rect x y) := by
  refine (B.view.toHom.app_rect p q).trans ?_
  change ((S.pull (L.block (X.pair Y))).rect (B.view p) (B.view q) :
    S.pred (L.block (X.pair Y) (Mat.prod a b))) = _
  rw [ep, eq]
  exact L.rect_extend S.toPP x y

theorem view_corect :
    B.view (B.store.corect p q) =
      S.pre (L.zip X Y a b).hom (S.corect x y) := by
  refine (B.view.toHom.app_corect p q).trans ?_
  change ((S.pull (L.block (X.pair Y))).corect (B.view p) (B.view q) :
    S.pred (L.block (X.pair Y) (Mat.prod a b))) = _
  rw [ep, eq]
  exact L.corect_extend S.toPP x y

theorem sp_rect (W : S.Window)
    (h : W.sp (S.rect x y) = W.dst.rect (W.sp x) (W.sp y)) :
    (B.window W).sp (B.store.rect p q) =
      (B.window W).dst.rect ((B.window W).sp p) ((B.window W).sp q) := by
  apply (L.full W.dst (X.pair Y)).inj
  rw [sp, view_rect ep eq, W.sp_pre_iso, h]
  refine (view_rect ?_ ?_).symm
  · rw [sp, ep, L.sp_extend]
  · rw [sp, eq, L.sp_extend]

end Booth
end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
