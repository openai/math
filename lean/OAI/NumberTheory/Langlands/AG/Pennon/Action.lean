module

public import OAI.NumberTheory.Langlands.AG.PennonBasic
public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.GD.Action
import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-!
# Equivariant sublines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Pennon
open GD
variable {G : GD X} (M : EQC G) {x y z : X A} {a b : G.arr A}

lemma turn_split (e : G.Edge a x y) : LeftSplit (M.act e) :=
  let u := LinearEquiv.ofBijective (M.act e) (M.act_bij e)
  ⟨u.symm.toLinearMap,u.symm_apply_apply⟩

def turn (e : G.Edge a x y) (l : Subline A (M.val.obj x)) :
    Subline A (M.val.obj y) :=
  .range l.rank ((turn_split M e).comp l.split)

lemma turn_mem (e : G.Edge a x y) {l : Subline A (M.val.obj x)} {v}
    (h : v ∈ l.sub) : M.act e v ∈ (turn M e l).sub :=
  ⟨⟨v,h⟩,rfl⟩

/-- The transformed line, over an explicit target. -/
def aloft (l : Pennon M.val A) (e : G.Edge a l.1 y) : Pennon M.val A :=
  ⟨y,turn M e l.2⟩

lemma aloft_eq (l : Pennon M.val A) (e : G.Edge a l.1 y) (e' : G.Edge a l.1 z) :
    aloft M l e = aloft M l e' := by
  obtain rfl := e.tgt.symm.trans e'.tgt
  rfl

def action : G.Action (π M.val) where
  act a l h := aloft M l ⟨h,rfl⟩
  app_act _ _ _ := rfl
  act_map φ a l h := by
    symm
    apply map_eq (G.tgt.naturality ..).symm
    rintro _ ⟨v,rfl⟩
    let e : G.Edge (G.arr.map φ a) (X.map φ l.1) _ := ⟨by rw [G.src.naturality,h];rfl,rfl⟩
    exact (M.map_act φ ⟨h,rfl⟩ e rfl (G.tgt.naturality ..).symm rfl v.val).symm ▸
      turn_mem M e (l.2.map_mem (M.val.isBC φ rfl) _ v.2)
  act_id x l h := by
    obtain rfl : x = l.1 := (G.src_id x).symm.trans h
    rw [aloft_eq M _ _ (G.edge_id _)]
    refine congrArg (Sigma.mk l.1) (l.2.unique ?_).symm
    intro v hv
    simpa using turn_mem M (l := l.2) (G.edge_id _) hv
  act_comp a b l e r := by
    let t : G.Edge (G.comp a b e) l.1 (G.tgt.app b) :=
      ⟨(G.src_comp ..).trans r,G.tgt_comp ..⟩
    rw [aloft_eq M _ _ t]
    refine congrArg (Sigma.mk _) (Subline.unique _ ?_)
    rintro _ ⟨v,rfl⟩
    exact M.act_act ⟨r,rfl⟩ ⟨e.symm,rfl⟩ t rfl v.val ▸
      turn_mem M _ (turn_mem M _ v.2)

lemma act_eq (l : Pennon M.val A) (e : G.Edge a l.1 y) :
    (action M).act a l e.src = aloft M l e :=
  aloft_eq ..

lemma act_mem {a : (action M).gd.arr A} {l l' : Pennon M.val A}
    (e : (action M).gd.Edge a l l') :
    ∀ v ∈ l.2.sub, M.act (e.push (action M).map) v ∈ l'.2.sub := by
  obtain ⟨rfl,rfl⟩ := e
  exact fun _ h => turn_mem M _ h

def esheet : EQC (action M).gd where
  val := sheet M.val
  act e := (M.act (e.push (action M).map)).restrict (act_mem M e)
  act_bij {_ l l'} _ e :=
    (((turn_split M (e.push (action M).map)).comp l.2.split).of_post
      l'.2.sub.subtype (fun _ => rfl)).bijective l.2.rank l'.2.rank
  act_act e i j h v := Subtype.ext (((EQC.pull (action M).map).obj M).act_act e i j h v.val)
  map_act φ e e' h h' t v :=
    Subtype.ext (((EQC.pull (action M).map).obj M).map_act φ e e' h h' t v.val)

def eincl : esheet M ⟶ (EQC.pull (action M).map).obj M :=
  ⟨incl M.val,fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.AG.Pennon
