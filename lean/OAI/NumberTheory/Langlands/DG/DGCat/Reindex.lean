module

public import OAI.NumberTheory.Langlands.DG.Cat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


universe u v w

namespace DGCat

variable (C : DGCat.{u})

/-- Category induced on an object collection.
Please use a fresh type for α. -/
def reindex {α : Type v} (f : α → C.Obj) : DGCat where
  Obj := α
  hom X Y := C.hom (f X) (f Y)
  id X := C.id (f X)
  comp := C.comp
  id_deg _ := C.id_deg _
  d_id _ := C.d_id _
  comp_deg := C.comp_deg
  d_comp := C.d_comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

def reindexι {α : Type v} (f : α → C.Obj) : Strict (C.reindex f) C where
  obj := f
  map := .id _
  map_id _ := rfl
  map_comp _ _ := rfl

structure SubObj (P : C.Obj → Prop) where
  val : C.Obj
  property : P val

abbrev full (P : C.Obj → Prop) : DGCat := C.reindex (α := C.SubObj P) (·.1)

abbrev ι (P : C.Obj → Prop) : Strict (C.full P) C := C.reindexι _

end DGCat
end OAI.NumberTheory.Langlands.DG
