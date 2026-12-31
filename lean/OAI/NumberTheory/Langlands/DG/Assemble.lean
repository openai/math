module

public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Perturb
public import OAI.NumberTheory.Langlands.DG.DGVertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

@[instance_reducible]
def DGCat.reindexCone {C : DGCat} {α : Type*} (s : α → C.Obj)
    (x y : α) (f : C.Z (s x) (s y)) (c : C.Cone f) (z : α) (e : c.obj = s z) :
    (C.reindex s).Cone (X := x) (Y := y) f := by
  obtain ⟨o,i,p,j,q,hp,hj,hq,d,pi,qj,pj,qi,t⟩ := c
  change o = s z at e
  subst o
  exact ⟨z,i,p,j,q,hp,hj,hq,d,pi,qj,pj,qi,t⟩

namespace Shape

variable {K : Shape} {D : DGCat}

/-- The perturbation formula on cochains. -/
def coneTau {x y z : K.Obj → D.Obj} (f : K.Co D x y) (i : K.Co D y z)
    (p : K.Co D z y) (j : K.Co D x z) (q : K.Co D z x)
    (α : K.Co D x x) (β : K.Co D y y) (F : K.Co D x y) : K.Co D z z :=
  conv (conv i β) p + conv (conv i (F-f) - conv j α) q

structure Good {z : K.Obj → D.Obj} (τ : K.Co D z z) : Prop where
  point (k) : val τ (K.point k) = 0
  mark {k l} (x : K.edge k l) (hx : K.marked x) :
    ∃ a : D.Z (z k) (z l), a.1 = val τ x ∧ CategoryTheory.IsIso (D.π a)

open Diag

variable {x y : Diag K D} (F : (K ⤇ D).Z x y)
    {f : (K.convolution D).Z x.ob y.ob} (c : (K.convolution D).Cone f)


@[instance_reducible]
def fromGoodTwist (T : (K.convolution D).Twist) (g : Good T.tau) : Diag K D :=
  ⟨_,_,T.deg,T.eqn,g.point,g.mark⟩

@[instance_reducible]
def fromGoodCone
    (d : (K.convolution D).twist.Cone (X := x.tw) (Y := y.tw) F)
    (g : Good (DGCat.Twist.tau d.obj)) : (K ⤇ D).Cone F :=
  (K.convolution D).twist.reindexCone MC.tw x y F d (fromGoodTwist d.obj g) rfl

theorem pertCone_tau :
    DGCat.Twist.tau (c.pertCone x.tw y.tw F).obj =
      coneTau f.1 c.i.1 c.p c.j c.q x.tau y.tau (co F.1) := rfl

@[instance_reducible]
def coneFrom
    (g : Good (coneTau f.1 c.i.1 c.p c.j c.q x.tau y.tau (co F.1))) :
    (K ⤇ D).Cone F :=
  fromGoodCone F (c.pertCone x.tw y.tw F) (by rw [pertCone_tau]; exact g)

end Shape
end OAI.NumberTheory.Langlands.DG
