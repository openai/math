module

public import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
public import OAI.NumberTheory.BSD.C06.XP.Reassociate

/-!
# Reassociation of external products of cuts

* `BoxAssoc.assocIso_cut` via reassociation of external products of maps,
  applied to the tuple of inclusions.
* `BoxAssoc.Coherent.cut`, `BoxAssoc.Coherent.cyl`.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod.BoxAssoc
open AG
open RankCircuits.EC (Geo)

variable {C : Stage}

private theorem cut_of_square {S : LexChart} {L R : LexMod S C}
    {X : L.Cut} {Y : R.Cut} {e : L.Iso R} {d : X.sub.Iso Y.sub}
    (comm : e.hom.comp X.incl = Y.incl.comp d.hom) :
    e.cut X = Y := by
  refine Cut.ext fun U => ?_
  have := congrArg (fun f => (f.app U).range) comm
  rw [Hom.comp_app, Hom.comp_app, Obj.Hom.range_comp, Cut.incl_app, Obj.Cut.range_incl,
    Obj.Hom.range_comp, show (d.hom.app U).range = ⊤ from (d.app U).range_hom,
    Obj.Hom.map_top, Cut.incl_app, Obj.Cut.range_incl] at this
  exact this

variable {E : Geo} {s1 s2 s3 s12 s23 t : Scope} (h : BoxAssoc s1 s2 s3 s12 s23 t)

variable {F1 : LexMod (widthChart E s1) C}
variable {F2 : LexMod (widthChart E s2) C}
variable {F3 : LexMod (widthChart E s3) C}
variable {F12 : LexMod (widthChart E s12) C}
variable {F23 : LexMod (widthChart E s23) C}
variable {L R : LexMod (widthChart E t) C}

variable [C.Tensor] [C.TensorFlat]
variable [LexCutXP] [XPStageAPI] [LexCogenAPI]
variable [stage.GradeAPI] [stage.SetupAPI] [EncodeAPI] [MarkAPI]

variable (x : IsBox₂ F1 F2 F12) (y : IsBox₂ F2 F3 F23)
variable (l : IsBox₂ F12 F3 L) (r : IsBox₂ F1 F23 R)

theorem assocIso_cut (X : F1.Cut) (Y : F2.Cut) (Z : F3.Cut) :
    (h.assocIso x y l r).cut (l.cut (x.cut X Y) Z) = r.cut X (y.cut Y Z) :=
  cut_of_square (h.assocIso_map
    ((x.cutOK_of_box h.h12).subXP_incl X Y)
    ((y.cutOK_of_box h.h23).subXP_incl Y Z)
    ((l.cutOK_of_box h.left).subXP_incl _ _)
    ((r.cutOK_of_box h.right).subXP_incl _ _))

variable {h x y l}

theorem Coherent.cut {r : IsBox₂ F1 F23 L} (hc : h.Coherent x y l r)
    (X : F1.Cut) (Y : F2.Cut) (Z : F3.Cut) :
    l.cut (x.cut X Y) Z = r.cut X (y.cut Y Z) := by
  rw [← h.assocIso_cut x y l r, (h.assocIso_refl_iff ..).mpr hc, Iso.cut_refl]
  rfl

theorem Coherent.cyl {r : IsBox₂ F1 F23 L} (hc : h.Coherent x y l r)
    (X : F1.Cut) :
    l.cyl (x.cyl X) = r.cyl X :=
  (hc.cut X ⊤ ⊤).trans (congrArg _ (y.cutOK_of_box h.h23).cut_top)

end OAI.NumberTheory.BSD.LexMod.BoxAssoc
