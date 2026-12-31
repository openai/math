module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmSpan
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.Lanterns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Badge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# External films
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Square.Viewer

open ArithmeticIntersections

open Section Fam Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} {A : Slots G ι S} {B : Surface G}
  {F : Fam B.D} [Scene F] (V : Viewer A F) (P : Post G ι) (i : Bool)

local notation "U" => A.obj (P.get i)
local notation "D" => A.obj (P.get (!i))

variable {u : S.pred Mat.one}
local notation "badgeCut" => Cut.place (Packet.Frame.single 0) u

private theorem small : badgeCut ≤ Cut.unit := by
  rw [Cut.unit]
  exact Cut.place_le_place.mpr le_top

theorem film_bar (h : A.Seams) (du : Apart P u) :
    V.FilmStrip P i (V.bar u) ((U).badge (U).hi badgeCut) := by
  have ds : Apart P badgeCut := du.map (Cut.place _) (fun _ => by simp)
  have eu := du.map (fun u => V.ext.inc (OrderDual.toDual u))
    (fun s => V.ext.inc_smul _ _)
  have j := (P.apart_objs h i)
  have l : Apart (D) badgeCut := (h.mobile.apart_obj (ds.symm.getP _)).symm
  have k : Apart (U) badgeCut := (h.mobile.apart_obj (ds.symm.getP _)).symm
  have b : Apart P F.free.val :=
    P.supported.apart (by rw [val_free]; intro g _; simp)
  refine ⟨inf_le_left.trans_eq (val_free _), ?_,
    Ivl.badge_has ⟨(U).le,le_rfl⟩ small,
    j.hiK.badge j l, ?_⟩
  · exact (b.prod eu).map (fun p => p.1 ⊓ p.2) fun s =>
      ((F.ren s).iso.map_inf F.free.val _).symm
  · rw [bar, V.eval_inf b eu, V.eval_ext du, val_free, V.eval_free,
      sup_of_le_right le_sup_right, P.box_eq _ i, Post.cyl,
      Ivl.cyl_badge_hi small (A.bare_obj _) (A.bare_obj _) j.symm k l]
    rfl

variable {V P i} {x : F} {X : Cut S}

theorem FilmStrip.bar (h : A.Seams) (f : V.FilmStrip P i x X) (du : Apart P u) :
    V.FilmStrip P i (x ⊔ V.bar u) ((U).badge X badgeCut) := by
  rw [Ivl.badge_eq f.has small]
  exact f.sup h (V.film_bar P i h du)

end Square.Viewer
end OAI.NumberTheory.Langlands.BlochKato
