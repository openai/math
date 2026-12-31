module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Product groupoids -/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k] {ι : Type}
  {X Y : ι → Space k} (G : ∀ i, GD (X i))

/-- Product of groupoids. -/
def tuple : GD (Space.pi X) where
  arr := Space.pi (fun i => (G i).arr)
  src := Space.pi.map (fun i => (G i).src)
  tgt := Space.pi.map (fun i => (G i).tgt)
  id := Space.pi.map (fun i => (G i).id)
  inv := Space.pi.map (fun i => (G i).inv)
  comp a b h i := (G i).comp (a i) (b i) (congrFun h i)
  map_comp _ _ _ _ := funext fun j => (G j).map_comp ..
  src_id _ := funext fun j => (G j).src_id ..
  tgt_id _ := funext fun j => (G j).tgt_id ..
  src_inv _ := funext fun j => (G j).src_inv ..
  tgt_inv _ := funext fun j => (G j).tgt_inv ..
  src_comp _ _ _ := funext fun j => (G j).src_comp ..
  tgt_comp _ _ _ := funext fun j => (G j).tgt_comp ..
  id_comp _ _ _ := funext fun j => (G j).id_comp ..
  comp_id _ _ _ := funext fun j => (G j).comp_id ..
  comp_inv _ _ := funext fun j => (G j).comp_inv ..
  inv_comp _ _ := funext fun j => (G j).inv_comp ..
  assoc _ _ _ _ _ := funext fun j => (G j).assoc ..

def tupleProj (i : ι) : (tuple G).Map (G i) (Space.pi.π X i) where
  arr := Space.pi.π _ i
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

variable {G}

def tupleLift {Z} {L : GD Z} {f : ∀ i, Z ⟶ X i} (u : ∀ i, L.Map (G i) (f i)) :
    L.Map (tuple G) (Space.pi.lift f) where
  arr := Space.pi.lift (fun i => (u i).arr)
  src _ := funext fun i => (u i).src _
  tgt _ := funext fun i => (u i).tgt _
  comp _ _ _ := funext fun i => (u i).comp ..

def tupleMap {H : ∀ i, GD (Y i)} {f : ∀ i, X i ⟶ Y i} (u : ∀ i, (G i).Map (H i) (f i)) :
    (tuple G).Map (tuple H) (Space.pi.map f) :=
  tupleLift (fun i => (tupleProj _ i).trans (u i))

end OAI.NumberTheory.Langlands.AG.GD
