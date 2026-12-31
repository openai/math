module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-! # Zigzags along the domain of a partial graph map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

variable {G G' H H' : Graph} {C : Type} [SmallCategory C]

def domain (f : G.Dap G') : Graph where
  Obj := {v // f.ok v}
  edge v w := {e : G.edge v.val w.val // f.has e}

def front (f : G.Dap G') : (domain f).Map G :=
  ⟨fun v => v.val, fun e => e.val⟩

def rear (f : G.Dap G') : (domain f).Map G' :=
  ⟨fun v => f.obj v.val v.property,fun e => f.map e.val e.property _ _⟩

variable {f : G.Dap G'} {g : H.Dap H'} {X : G.Rep C} {X' : G'.Rep C}
  {Y : H.Rep C} {Y' : H'.Rep C}

def pane (p : f.Gloss X X') : X.pre (front f) ≅ X'.pre (rear f) :=
  Graph.Rep.isoMk (fun v => p.iso v.val v.property)
    (fun e => p.nat e.val e.property _ _)

lemma pane_symm (p : f.Gloss X X') (v : (domain f).Obj) :
    Graph.Rep.isoAt (pane p).symm v = (p.iso v.val v.property).symm := by
  have h : (Graph.Rep.isoAt (pane p).symm v).symm = p.iso v.val v.property := by ext; rfl
  exact congrArg Iso.symm h

theorem skim (p : f.Gloss X X') (q : g.Gloss Y Y')
    {x y u v} {hx hy hu hv}
    {l : X'.obj (f.obj x hx) ≅ Y'.obj (g.obj u hu)}
    {r : X'.obj (f.obj y hy) ≅ Y'.obj (g.obj v hv)}
    {e : G.edge x y} (he : f.has e)
    (t : Trail (domain g) ⟨u,hu⟩ ⟨v,hv⟩)
    (h : (t.map (rear g)).Costs Y' (l.inv ≫ X'.map (f.map e he hx hy) ≫ r.hom)) :
    (t.map (front g)).Costs Y
      ((p.iso x hx ≪≫ l ≪≫ (q.iso u hu).symm).inv ≫ X.map e ≫
        (p.iso y hy ≪≫ r ≪≫ (q.iso v hv).symm).hom) := by
  erw [Trail.costs_map] at h ⊢
  have eq :
      (p.iso x hx ≪≫ l ≪≫ (q.iso u hu).symm).inv ≫ X.map e ≫
          (p.iso y hy ≪≫ r ≪≫ (q.iso v hv).symm).hom =
      (q.iso u hu).hom ≫ (l.inv ≫ X'.map (f.map e he hx hy) ≫ r.hom) ≫ (q.iso v hv).inv := by
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc (X.map e), p.nat e he hx hy, Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg (t.Costs (Y.pre (front g))) eq).mpr (by
    have a := h.iso (pane q).symm
    erw [pane_symm,pane_symm] at a
    exact a)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
