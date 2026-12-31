module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Actions of an action groupoid -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Gr

open CategoryTheory Space

open GD

variable {k : Type} [CommRing k] {G B X Y : Space k} [Gr G]
variable {a : Ac G B} {f : X ⟶ B} {g : Y ⟶ B}

def articulate (P : a.gd.Action f) : Ac G X where
  act t x := P.act (t, f.app x) x rfl
  one_act _ := P.act_id _ _ rfl
  mul_act t u x := (P.act_comp (u, f.app x) (t, _) x rfl rfl).trans
    (P.act_congr (Prod.ext rfl (P.app_act ..).symm) rfl)
  natural φ t x := (P.act_map φ (t, f.app x) x rfl).symm.trans
    (P.act_congr (Prod.ext rfl (f.naturality ..).symm) rfl)

lemma articulate_equivariant (P : a.gd.Action f) :
    (articulate P).Equivariant a f := fun _ _ _ => P.app_act ..

def articulateMap (P : a.gd.Action f) : (articulate P).gd.Map P.gd (𝟙 X) where
  arr := pb.lift (Space.prod.map (𝟙 G) f) Space.prod.snd rfl
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

instance (P : a.gd.Action f) : IsIso (articulateMap P).arr := by
  refine ⟨Space.prod.lift (pb.fst a.gd.src f ≫ Space.prod.fst) (pb.snd ..), rfl, ?_⟩
  exact Space.hom_ext fun _ x => Subtype.ext (Prod.ext (Prod.ext rfl x.2.symm) rfl)

lemma articulate_eqv {P : a.gd.Action f} {Q : a.gd.Action g} {u : X ⟶ Y}
    (h : P.Equivariant Q (GD.refl _) u) :
    (articulate P).Equivariant (articulate Q) u :=
  fun _ t x => (h.act (t, f.app x) x rfl).trans
    (Q.act_congr (Prod.ext rfl (h.over x).symm) rfl)

namespace Ac.Equivariant

variable {b : Ac G X} {c : Ac G Y}

def jointAction (hf : b.Equivariant a f) : a.gd.Action f where
  act z x _ := b.act z.1 x
  app_act z _ h := (hf _ _).trans (congrArg (a.act z.1) h.symm)
  act_map _ _ _ _ := (b.natural ..).symm
  act_id _ _ _ := b.one_act _
  act_comp _ _ _ _ _ := b.mul_act ..

lemma articulate_jointAction (hf : b.Equivariant a f) : articulate hf.jointAction = b := rfl

lemma joint_eqv {u : X ⟶ Y} (hu : b.Equivariant c u)
    (hf : b.Equivariant a f) (hg : c.Equivariant a g) (w : u ≫ g = f) :
    hf.jointAction.Equivariant hg.jointAction (GD.refl _) u :=
  ⟨fun x => congrArg (·.app x) w, fun _ _ _ => hu _ _⟩

end Ac.Equivariant
end OAI.NumberTheory.Langlands.AG.Gr
