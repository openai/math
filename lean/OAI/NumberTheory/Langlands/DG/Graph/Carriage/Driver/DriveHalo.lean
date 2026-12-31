module

public import OAI.NumberTheory.Langlands.Driver
public import OAI.NumberTheory.Langlands.Halo
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Driver halo and ride upstairs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Graph.Carriage.Driver

open Orch
open scoped Ac

variable {Q : Graph} {A : Ac.{0}} [Tensor A]
    {r : Q.Carriage A}

section
variable {C D : DGCat.{0}} [Stable C] [Stable D] {v : Q.Rep C.Obj}
    {i : AF C.triCat.ac D.triCat.ac} {s : Orch D.triCat.ac A}
    (d : r.Driver (v.trace.post i) s)

def halo : Halo v i s where
  proxy := r.sit
  via := d.go

lemma good : d.halo.Good where
  edge e a := ⟨_,d.edge e a⟩
  map x _ _ f := ⟨_,d.push x f⟩
  assoc x a b := by
    obtain ⟨e,h⟩ := d.assoc x a b
    rw [← Mor.seq_assoc] at h
    exact ⟨_,h.symm⟩
  unit x := by
    obtain ⟨e,h⟩ := d.unit x
    exact ⟨_,(Mor.seq_aid _).trans h.symm⟩

end

variable {C D : Ac.{0}} {v : Q.Trace C}
    {i : AF C D} {t : Orch C A} {s : Orch D A} {good : t.Sound}
    (d : r.Driver (v.post i) s)

lemma rides (b : t.Bridge s i)
    (near : ∀ x a, i.Near ((b.square a).cmp.app (v.obj x)) (d.go x a))
    (sharp : ∀ {x y}, Q.edge x y → Function.Injective (@i.map (v.obj x) (v.obj y))) :
    r.Rides v (t.action good) := by
  choose g w using near
  have sq x a : i.map (g x a).hom = (b.go a (v.obj x)).hom ≫ₐ (d.go x a).hom := by
    rw [← w]
    change _ = ((b.square a).cmp.app (v.obj x)).inv ≫ₐ _
    rw [raₐ% IsoA.inv_hom]
  have sharp' x a y (e : Q.edge (r.sit x a) y) :
      Function.Injective (@i.map (t.obj a (v.obj x)) (v.obj y)) := by
    intro f h eq
    apply (g x a).inv_isIso.cancel_left.mp
    apply sharp e
    rw [AF.map_seq,AF.map_seq,eq]
  refine ⟨g,?_,?_⟩
  · intro x y e a
    rw [action_aid]
    apply sharp' x a _ (r.edge e a)
    erw [AF.map_seq,AF.map_seq,sq,sq,raₐ% Bridge.go_obj,Mor.seq_assoc]
    congr 1
    exact d.edge e a
  · intro x a c f
    rw [action_aid_left]
    apply sharp' x a _ (r.push x f)
    erw [AF.map_seq,AF.map_seq,sq,sq,raₐ% Bridge.go_map,Mor.seq_assoc]
    congr 1
    exact d.push x f

end OAI.NumberTheory.Langlands.DG.Graph.Carriage.Driver
