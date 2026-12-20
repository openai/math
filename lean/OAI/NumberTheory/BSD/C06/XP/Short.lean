module

public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C06.LexCut.Short
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.GridDefs
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.C06.LexCut.Grid
import OAI.NumberTheory.BSD.Cat.ExactIso
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.LexMod.Short
open AG

variable {C : Stage} [C.Tensor] {E : Geo}
  {s t u : Scope} {F G H : LexMod (widthChart E s) C}
  {R : LexMod (widthChart E t) C} {F' G' H' : LexMod (widthChart E u) C}
  {p : F.Hom G} {q : G.Hom H} {p' : F'.Hom G'} {q' : G'.Hom H'}

variable [stage.GradeAPI]

private theorem eval_left (part : FParts₂ s t u)
    {x : IsBox₂ F R F'} {y : IsBox₂ G R G'} {z : IsBox₂ H R H'}
    (hp : x.IsMap y p R.id p') (hq : y.IsMap z q R.id q')
    {W V : Width} (hw : GoodWidthIn s W) (hv : GoodWidthIn t V)
    (h : (p.eval W).Short (q.eval W)) (flat : (R.eval V).Flat) :
    (p'.eval (W + V)).Short (q'.eval (W + V)) := by
  apply (Obj.Hom.short_iff_of_iso _ _ _
    (hp.split part W V hw hv) (hq.split part W V hw hv)).mpr
  let := flat.rightExact
  exact (R.eval V).tensRight.map_short h

private theorem eval_right (part : FParts₂ t s u)
    {x : IsBox₂ R F F'} {y : IsBox₂ R G G'} {z : IsBox₂ R H H'}
    (hp : x.IsMap y R.id p p') (hq : y.IsMap z R.id q q')
    {W V : Width} (hw : GoodWidthIn s W) (hv : GoodWidthIn t V)
    (h : (p.eval W).Short (q.eval W)) (flat : (R.eval V).Flat) :
    (p'.eval (V + W)).Short (q'.eval (V + W)) := by
  apply (Obj.Hom.short_iff_of_iso _ _ _
    (hp.split part V W hv hw) (hq.split part V W hv hw)).mpr
  let := flat.leftExact
  exact (R.eval V).tensLeft.map_short h

variable [stage.SetupAPI]

public theorem box_left_of_isMap (h : Short p q) (part : FParts₂ s t u)
    (good : F.HasGood) (flat : ∀ U, (R.obj U).Flat)
    {x : IsBox₂ F R F'} {y : IsBox₂ G R G'} {z : IsBox₂ H R H'}
    (hp : x.IsMap y p R.id p') (hq : y.IsMap z q R.id q') :
    Short p' q' := by
  apply of_grid (part.addGrid good.isGrid (IsGrid.all t))
  rintro _ ⟨W, hw, V, hv, rfl⟩
  exact eval_left part hp hq (Good.valid hw) hv (h.eval hw) (flat _)

public theorem box_right_of_isMap (h : Short p q) (part : FParts₂ t s u)
    (good : F.HasGood) (flat : ∀ U, (R.obj U).Flat)
    {x : IsBox₂ R F F'} {y : IsBox₂ R G G'} {z : IsBox₂ R H H'}
    (hp : x.IsMap y R.id p p') (hq : y.IsMap z R.id q q') :
    Short p' q' := by
  apply of_grid (part.addGrid (IsGrid.all t) good.isGrid)
  rintro _ ⟨V, hv, W, hw, rfl⟩
  exact eval_right part hp hq (Good.valid hw) hv (h.eval hw) (flat _)

variable [LexCogenAPI] [XPStageAPI]

public theorem box_left (h : Short p q) (part : FParts₂ s t u)
    (good : F.HasGood) (flat : ∀ U, (R.obj U).Flat)
    (x : IsBox₂ F R F') (y : IsBox₂ G R G') (z : IsBox₂ H R H') :
    Short (x.map y p R.id) (y.map z q R.id) :=
  box_left_of_isMap h part good flat
    (x.isMap_map y (part.boxDense E) _ _) (y.isMap_map z (part.boxDense E) _ _)

public theorem box_right (h : Short p q) (part : FParts₂ t s u)
    (good : F.HasGood) (flat : ∀ U, (R.obj U).Flat)
    (x : IsBox₂ R F F') (y : IsBox₂ R G G') (z : IsBox₂ R H H') :
    Short (x.map y R.id p) (y.map z R.id q) :=
  box_right_of_isMap h part good flat
    (x.isMap_map y (part.boxDense E) _ _) (y.isMap_map z (part.boxDense E) _ _)

end OAI.NumberTheory.BSD.LexMod.Short
