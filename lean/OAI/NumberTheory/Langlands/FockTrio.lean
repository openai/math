module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.BiAF
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Switching to ordinary functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory

variable {C D E : TriCat.{0}}

/-- As a functor of triangle categories. -/
@[instance_reducible]
def AF.trio (F : AF C.ac D.ac) : C ⥤ D where
  obj X := D.unpack (F (C.pack X))
  map f := (F.map (C.packMor f)).untri
  map_id X := F.map_aid (C.pack X)
  map_comp f g := F.map_seq (C.packMor f) (C.packMor g)

instance (F : AF C.ac D.ac) : F.trio.Additive where
  map_add := by
    intro _ _ f g
    exact F.map_add (C.packMor f) (C.packMor g)

def AI.trio {F G : AF C.ac D.ac} (s : AI F G) : F.trio ≅ G.trio :=
  NatIso.ofComponents (fun X => (s.app (C.pack X)).untri)
    (fun f => s.natural (C.packMor f))

@[instance_reducible]
def BiAF.trio (F : BiAF C.ac D.ac E.ac) : C ⥤ D ⥤ E where
  obj X := (F.left (C.pack X)).trio
  map f := {
    app Y := (F.right (D.pack Y)).trio.map f
    naturality _ _ g := (F.leftAT (C.packMor f)).natural (D.packMor g)
  }
  map_id X := NatTrans.ext <| funext fun Y => (F.right (D.pack Y)).trio.map_id X
  map_comp f g := NatTrans.ext <| funext fun Y => (F.right (D.pack Y)).trio.map_comp f g

def AF.Tri (F : AF C.ac D.ac) : Prop :=
  TriCat.Exact F.trio

lemma AF.Tri.seq {F : AF C.ac D.ac} {G : AF D.ac E.ac} (h : F.Tri) (k : G.Tri) :
    (F.seq G).Tri :=
  fun _ _ _ _ _ t => k (h t)

lemma AF.Tri.reflect_iso {F G : AF C.ac D.ac} (e : AI F G) (h : G.Tri) : F.Tri :=
  TriCat.Exact.of_iso h e.trio.symm

structure BiAF.Tri (F : BiAF C.ac D.ac E.ac) : Prop where
  left (X) : (F.left X).Tri
  right (Y) : (F.right Y).Tri

namespace BiAF

lemma trio_obj (F : BiAF C.ac D.ac E.ac) (X) :
    F.trio.obj X = (F.left (C.pack X)).trio := rfl

lemma trio_flip_obj (F : BiAF C.ac D.ac E.ac) (Y) :
    F.trio.flip.obj Y = (F.right (D.pack Y)).trio := rfl

variable {F : BiAF C.ac D.ac E.ac}

lemma Tri.exact_obj (h : F.Tri) (X) : TriCat.Exact (F.trio.obj X) :=
  h.left (C.pack X)

lemma Tri.exact_flip (h : F.Tri) (Y) : TriCat.Exact (F.trio.flip.obj Y) :=
  h.right (D.pack Y)

end BiAF

lemma isIso_untri_trio {X Y : C.ac} (f : Mor X Y) :
    IsIso f.untri ↔ f.IsIso :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

def isoTrio {X Y : C.ac} (e : C.unpack X ≅ C.unpack Y) : IsoA X Y :=
  ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩

end OAI.NumberTheory.Langlands
