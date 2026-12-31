module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shrine
public import OAI.NumberTheory.Langlands.AG.GD.Conjugate

/-!
SD Action arrow combinator.
-/

@[expose] public section
noncomputable section
open CategoryTheory


namespace OAI.NumberTheory.Langlands.AG.GD

open LatticeModifications
open Space

variable {k : Type} [CommRing k]
variable {X Y Z X' Y' : Space k} {G : GD X} {f : Y ⟶ X} {P : G.Action f}
variable {A : CommAlgCat.{0} k}

inductive Action.Flies (P : G.Action f) (a : G.arr A) (y : Y A) : Y A → Prop where
  | mk (e) : P.Flies a y (P.act a y e)

namespace Action.Flies

variable {a b : G.arr A} {x y z : Y A}

lemma edge (h : P.Flies a x y) : G.Edge a (f.app x) (f.app y) := by
  cases h; constructor
  · assumption
  · rw [Action.app_act]

lemma unique (h : P.Flies a x y) (g : P.Flies a x z) : y = z := by
  cases h; cases g; rfl

lemma inv (h : P.Flies a x y) : P.Flies (G.inv.app a) y x := by
  have h' := mk (P:=P) h.edge.inv.src
  cases h
  rwa [Action.inv_act] at h'

lemma comp (h : P.Flies a x y) (g : P.Flies b y z) (e) :
    P.Flies (G.comp a b e) x z := by
  have h' := mk (P:=P) (h.edge.comp g.edge).src
  cases h; cases g
  rwa [Action.act_comp] at h'


lemma push {H : GD X'} {g : Y' ⟶ X'} {Q : H.Action g} {u v} {F : G.Map H u}
    (e : P.Equivariant Q F v) (h : P.Flies a x y) :
    Q.Flies (F.arr.app a) (v.app x) (v.app y) := by
  cases h
  rw [e.act]
  exact mk _

end Action.Flies

lemma Action.flies (P : G.Action f) (a : P.gd.arr A) :
    P.Flies (P.map.arr.app a) (P.gd.src.app a) (P.gd.tgt.app a) := .mk a.2

def Action.liftComb (P : G.Action f) {I : GD Z} (y : Z ⟶ Y) {x} (F : I.Map G x)
    (h : ∀ {A} (a : I.arr A),
      P.Flies (F.arr.app a) (y.app (I.src.app a)) (y.app (I.tgt.app a))) :
    I.Map P.gd y where
  arr := pb.lift F.arr (I.src ≫ y) (by ext A a; exact (h a).edge.src)
  src _ := rfl
  tgt a := Action.Flies.unique (.mk _) (h a)
  comp a b e := Subtype.ext (Prod.ext (F.comp a b e) (congrArg y.app (I.src_comp a b e)))

/-- The tooth relation: followed by `c`, `a` gives `b`. -/
def Tooth (G : GD X) (a b c : G.arr A) : Prop :=
  ∃ e, G.comp a c e = b

namespace Tooth
variable {a b c : G.arr A}

lemma read (h : G.Tooth a b c) : ∃ e, G.comp b (G.inv.app c) e = a := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨by simp, by simp [GD.assoc]⟩

lemma unique {a'} (h : G.Tooth a b c) (h' : G.Tooth a' b c) : a = a' :=
  h.read.choose_spec.symm.trans h'.read.choose_spec

lemma flies (h : G.Tooth a b c) {x y z} (hb : P.Flies b x z) (hc : P.Flies c y z) :
    P.Flies a x y := by
  obtain ⟨e,rfl⟩ := h.read
  exact hb.comp hc.inv _

end Tooth

lemma exists_comb {I : GD Z} (s : Z ⟶ X) (p : Z ⟶ G.arr)
    (h : p ≫ G.src = s) (t : I.src ≫ p ≫ G.tgt = I.tgt ≫ p ≫ G.tgt) :
    ∃ F : I.Map G s, ∀ {A} (a : I.arr A),
      G.Tooth (F.arr.app a) (p.app (I.src.app a)) (p.app (I.tgt.app a)) := by
  let M := (Wall.shrine_record _ t).trans (G.fromDiscrete (𝟙 X))
  obtain ⟨F,b,e⟩ := M.conjugate s p (fun x => ⟨congrArg (·.app x) h,rfl⟩)
  refine ⟨F, fun a => ?_⟩
  rw [← e]
  refine ⟨by rw [F.tgt, (b.edge _).src], (b.natural a).symm.trans ?_⟩
  exact G.comp_id ..

end OAI.NumberTheory.Langlands.AG.GD
