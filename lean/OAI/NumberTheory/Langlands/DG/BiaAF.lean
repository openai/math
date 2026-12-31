module

public import OAI.NumberTheory.Langlands.DG.Bia
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.BiAF
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Enhanced bifunctors as ordinary functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Bia

variable {A B : DGCat.{0}} {C : DGCat} (F : Bia A B C)

/-- The underlying bifunctor (with separate-variable arrows exactly as in
`Bia.left` and `Bia.right`). In particular, `F.bi.flip.obj Y` is definitionally
`(F.right Y).h`. -/
@[instance_reducible]
def bi : A.Obj ⥤ B.Obj ⥤ C.Obj where
  obj X := (F.left X).h
  map f := {
    app Y := (F.right Y).h.map f
    naturality _ _ g := F.swap_map f g
  }
  map_id _ := NatTrans.ext <| funext fun Y => (F.right Y).h.map_id _
  map_comp f f' := NatTrans.ext <| funext fun Y => (F.right Y).h.map_comp f f'

theorem bi_obj (X) : F.bi.obj X = (F.left X).h := rfl
theorem flip_bi_obj (Y) : F.bi.flip.obj Y = (F.right Y).h := rfl

end Bia

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]

/-- Underlying additive functor. -/
@[instance_reducible]
def DGCat.Obj.af (s : Enh A B) : AF A.triCat.ac B.triCat.ac :=
  TriCat.af s.h

namespace Bia

variable (F : Bia A B C)

/-- The same as `bi`, typed for triangle categories. -/
abbrev tri : A.triCat ⥤ B.triCat ⥤ C.triCat := F.bi

@[instance_reducible]
def biaf : BiAF A.triCat.ac B.triCat.ac C.triCat.ac where
  obj X Y := C.triCat.pack (F.obj (A.triCat.unpack X) (B.triCat.unpack Y))
  map f g := C.triCat.packMor (F.map f.untri g.untri)
  map_aid X Y := F.map_id (A.triCat.unpack X) (B.triCat.unpack Y)
  map_seq f f' g g' := F.map_comp f.untri f'.untri g.untri g'.untri
  add_map f f' g := F.map_add_left f.untri f'.untri g.untri
  map_add f g g' := F.map_add_right f.untri g.untri g'.untri

theorem biaf_left (X : A.triCat.ac) :
    F.biaf.left X = (F.left (A.triCat.unpack X)).af := by
  unfold BiAF.left DGCat.Obj.af TriCat.af
  congr 1
  funext _ _ g
  exact F.map_left _ g.untri

theorem biaf_right (Y : B.triCat.ac) :
    F.biaf.right Y = (F.right (B.triCat.unpack Y)).af := by
  unfold BiAF.right DGCat.Obj.af TriCat.af
  congr 1
  funext _ _ f
  exact F.map_right _ f.untri

theorem biaf_bpre {A' B' : DGCat.{0}} [Stable A'] [Stable B']
    (s : Enh A' A) (t : Enh B' B) :
    (F.bpre s t).biaf = F.biaf.pre s.af t.af := by
  unfold biaf BiAF.pre
  congr 1
  funext _ _ _ _ f g
  exact F.bpre_map s t f.untri g.untri

theorem biaf_bpost {C' : DGCat.{0}} [Stable C'] (s : Enh C C') :
    (F.bpost s).biaf = F.biaf.post s.af := by
  unfold biaf BiAF.post
  congr 1
  funext _ _ _ _ f g
  exact F.bpost_map s f.untri g.untri

variable {F}

def biai {G : Bia A B C} (η : F ≅ G) : BiAI F.biaf G.biaf where
  app X Y :=
    let e := (vert C (K := A.bar.tensor B.bar)
      (A.triCat.unpack X, B.triCat.unpack Y)).h.mapIso η
    ⟨C.triCat.packMor e.hom, C.triCat.packMor e.inv, e.hom_inv_id, e.inv_hom_id⟩
  natural f g := Bia.nat η.hom f.untri g.untri

end Bia
end OAI.NumberTheory.Langlands.DG
