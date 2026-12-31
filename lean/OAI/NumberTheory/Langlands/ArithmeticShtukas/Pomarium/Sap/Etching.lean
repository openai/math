module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Matching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Lace

/-! # Constructing a Panel via Lace -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle DG Cache Cuisine

variable [Serre.Available.{0}] {I : Type}
    {M : Machine I} {H : Hedge M} {V : Viewer M} {l : Lamps M}
    {X : DGCat.{0}} {B : DG.Graph} {a : B.Obj}
    {g : (H.grove.graph.box B).Rep X.Obj}
    {Φ : Raw H V ⥤ X.Obj}

variable {s p : Batch M.N} {D : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (bowl H.st.U l)}

/-- Group parameters when instantiating a reading square. -/
structure Tile {X Y : Type} [Category.{0} X] [Category.{0} Y]
    (E : X ⥤ Y) {B : DG.Graph} (g : B.Rep X) (v w : B.Obj) (f : B.edge v w)
    {b c : Y} (i : E.obj (g.obj v) ≅ b) (j : E.obj (g.obj w) ≅ c)
    (k : b ⟶ c) : Prop where
  square : E.map (g.map f) ≫ j.hom = i.hom ≫ k

/-- A specified map is the prescribed sandwich via the two isos.
We group parameters deliberately in these auxiliary structures:
passing such an assertion from one lemma to the next can be cheap
even if matching up full equational expressions over DG categories
leads to expensive definitionally-equal terms. -/
structure Sandwich {X Y : Type} [Category.{0} X] [Category.{0} Y]
    (E : X ⥤ Y) {a b u v : X} (i : u ≅ a) (j : v ≅ b)
    (k : E.obj u ⟶ E.obj v) (f : E.obj a ⟶ E.obj b) : Prop where
  eq : k = E.map i.hom ≫ f ≫ E.map j.inv

structure Etching (s p : Batch M.N) (D : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (bowl H.st.U l))
    (E : X.Obj ⥤ D.metal.C.Obj) (Hot : Raw H V → Prop)
    (g : (H.grove.graph.box B).Rep X.Obj) (a : B.Obj) where
  fits {v} : Hot v → Lace.fits H.st.U l s p v.grain
  take (v) : Hot v → (E.obj (g.obj (index v, a)) ≅
    D.up.obj (meal H.st.U l (Freight.stack s v.grain.box p)))
  natural {v w} (hv : Hot v) (hw : Hot w) (f : H.Arrow v.grain w.grain) :
    Tile E g (index v, a) (index w, a) (.horizontal f a)
      (take v hv) (take w hw) (D.up.map (Lace.line H.st.U l s p f.shoot))

namespace Etching

variable {E : X.Obj ⥤ D.metal.C.Obj}
    {Hot : Raw H V → Prop}
    (t : Etching (l := l) s p D E Hot g a) (r : Echo Φ (g.row a))

def iso (v) (hv : Hot v) :=
  E.mapIso (r.snap v) ≪≫ t.take v hv

lemma rowNatural {v w} (hv : Hot v) (hw : Hot w) (f : H.Arrow v.grain w.grain) :
    E.map (@(g.row a).map (index v) (index w) f) ≫ (t.take w hw).hom =
      (t.take v hv).hom ≫ D.up.map (Lace.line H.st.U l s p f.shoot) :=
  (t.natural hv hw f).square

set_option backward.isDefEq.respectTransparency.types false in
def panel : Panel Φ D.metal E Hot where
  line hv hw f :=
    (t.iso r _ hv).hom ≫ D.up.map (Lace.line H.st.U l s p f) ≫ (t.iso r _ hw).inv
  line_seq hv hw hz f g := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Lace.line_seq (t.fits hw), D.up.map_comp, Category.assoc]
  line_add hv hw f g := by
    rw [Lace.line_add, D.up.map_add, Preadditive.add_comp, Preadditive.comp_add]
  line_same hv hw _ _ a := by rw [Lace.line_same a]
  line_id hv := by
    rw [Lace.line_id, D.up.map_id, Category.id_comp, Iso.hom_inv_id]
  caught {v w} hv hw f := by
    suffices E.map (Φ.map (catchEdge v w f)) ≫ (t.iso r w hw).hom =
        (t.iso r v hv).hom ≫ D.up.map (Lace.line H.st.U l s p f.shoot) by
      rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [iso, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← E.map_comp, r.arrow, E.map_comp, Category.assoc, t.rowNatural hv hw,
      Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma line {v w} (hv : Hot v) (hw : Hot w) f :
    Sandwich E (r.snap v) (r.snap w) ((t.panel r).line hv hw f)
      ((t.take v hv).hom ≫ D.up.map (Lace.line H.st.U l s p f) ≫ (t.take w hw).inv) := by
  constructor
  simp only [panel, iso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc]

end Etching
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
