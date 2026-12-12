import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.DoubledStrings
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Maps of pointed cospans transport marked elements. A change of path colors induces a map of
composition diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

structure PointedTarget where
  src : DG.DGCat
  tgt : DG.DGCat
  arrow : src ⟶ tgt
  basepoint : tgt.Obj

namespace PointedTarget

abbrev PointedHom (x : PointedTarget) (a : x.src.Obj) :=
  GrassmannHomH x.tgt x.basepoint (x.arrow.obj a)

@[ext (flat := false)] structure Map (x y : PointedTarget) where
  src : x.src ⟶ y.src
  tgt : x.tgt ⟶ y.tgt
  comm : x.arrow ≫ tgt = src ≫ y.arrow
  preservesPoint : tgt.obj x.basepoint = y.basepoint

variable {x y z : PointedTarget} {a : x.src.Obj} {b : y.src.Obj}

namespace Map

def refl (x : PointedTarget) : Map x x := ⟨𝟙 _, 𝟙 _, rfl, rfl⟩

def comp (f : Map x y) (g : Map y z) : Map x z :=
  ⟨f.src ≫ g.src,f.tgt ≫ g.tgt,by rw [← assoc,f.comm,assoc,g.comm,assoc],
    (congrArg g.tgt.obj f.preservesPoint).trans g.preservesPoint⟩

theorem dst (f : Map x y) (h : f.src.obj a = b) :
    f.tgt.obj (x.arrow.obj a) = y.arrow.obj b :=
  (DGCat.obj_congr f.comm a).trans (congrArg y.arrow.obj h)

def send (f : Map x y) (h : f.src.obj a = b) (u : x.PointedHom a) : y.PointedHom b :=
  GrassmannH.arrow (DGCat.on f.tgt f.preservesPoint (f.dst h)) u

theorem refl_send (u : x.PointedHom a) : (refl x).send rfl u = u :=
  GrassmannH.arrow_id u

theorem send_comp (f : Map x y) (g : Map y z) {c : z.src.Obj}
    (h : f.src.obj a = b) (k : g.src.obj b = c) (u : x.PointedHom a) :
    g.send k (f.send h u) =
    (f.comp g).send ((congrArg g.src.obj h).trans k) u := by
  rw [send, send, ← GrassmannH.arrow_comp, DGCat.on_comp]
  rfl

theorem send_congr {f g : Map x y} {h : f.src.obj a = b} {k : g.src.obj a = b}
    (e : f.tgt = g.tgt) (u : x.PointedHom a) :
    f.send h u = g.send k u :=
  congrArg (fun v => GrassmannH.arrow v u) (DGCat.on_congr e ..)

theorem send_bijective (f : Map x y) (ff : DGCat.QuasiFullyFaithful f.tgt)
    (h : f.src.obj a = b) :
    Function.Bijective (f.send h) :=
  (GrassmannH.arrow_bij _).mpr (ff.on f.preservesPoint (f.dst h))

end Map
end PointedTarget

variable {J K : Type*} [Category* J] [HasProjections J] [Category* K] [HasProjections K]

structure PointedCospan (J : Type*) [Category* J] [HasProjections J] where
  src : J
  tgt : J
  base : J
  emptyBase : IsEmpty (Slot base)
  arrow : src ⟶ tgt
  active : Active arrow
  pointMap : base ⟶ tgt

namespace PointedCospan

def into {r : J ⥤ K} (x : PointedCospan J) (s : PreservesCuts r) : PointedCospan K :=
  ⟨_, _, _, s.blank _ x.emptyBase, r.map x.arrow, s.active x.active, r.map x.pointMap⟩

theorem pointMap_active (x : PointedCospan J) : Active x.pointMap :=
  fun i => False.elim (x.emptyBase.false i)

def evalDiagram (x : PointedCospan J) (X : SplitDiagram J DG.DGCat) : PointedTarget :=
  ⟨X.obj x.src, X.obj x.tgt, X.map x.active, (X.map x.pointMap_active).obj
      ((X.unit x.emptyBase).inv.obj ())⟩

def map (x : PointedCospan J) {X Y : SplitDiagram J DG.DGCat} (f : X ⟶ Y) :
    PointedTarget.Map (x.evalDiagram X) (x.evalDiagram Y) :=
  ⟨f.app x.src, f.app x.tgt, f.natural x.active,
    DGCat.obj_congr (show (X.unit x.emptyBase).inv ≫ X.map x.pointMap_active ≫ f.app x.tgt =
      (Y.unit x.emptyBase).inv ≫ Y.map x.pointMap_active by
        rw [f.natural, ← assoc]
        congr 1
        rw [← cancel_mono (Y.unit x.emptyBase).hom, assoc, f.unit]
        rw [Iso.inv_hom_id, Iso.inv_hom_id]) ()⟩

structure Map (x y : PointedCospan J) where
  src : x.src ⟶ y.src
  tgt : x.tgt ⟶ y.tgt
  base : x.base ⟶ y.base
  src_active : Active src
  tgt_active : Active tgt
  arrow_comm : x.arrow ≫ tgt = src ≫ y.arrow
  point_comm : x.pointMap ≫ tgt = base ≫ y.pointMap

variable {x y : PointedCospan J}

private theorem eq {a b : J} {f g : a ⟶ b} {af : Active f} {ag : Active g}
    (X : SplitDiagram J DG.DGCat) (e : f = g) :
    X.map af = X.map ag := by
  cases e; rfl

def Map.evalDiagram (f : Map x y) (X : SplitDiagram J DG.DGCat) :
    PointedTarget.Map (x.evalDiagram X) (y.evalDiagram X) where
  src := X.map f.src_active
  tgt := X.map f.tgt_active
  comm := (X.map_comp _ _).symm.trans ((eq X f.arrow_comm).trans (X.map_comp _ _))
  preservesPoint := by
    have ab : Active f.base := fun i => False.elim (x.emptyBase.false i)
    refine DGCat.obj_congr (show (X.unit x.emptyBase).inv ≫ X.map x.pointMap_active ≫
        X.map f.tgt_active =
      (X.unit y.emptyBase).inv ≫ X.map y.pointMap_active from ?_) ()
    rw [← X.map_comp, (eq X (ag := ab.comp y.pointMap_active) f.point_comm),
        X.map_comp ab y.pointMap_active, ← assoc]
    congr 1
    rw [← cancel_mono (X.unit y.emptyBase).hom, assoc, X.unit_natural ab x.emptyBase y.emptyBase,
      Iso.inv_hom_id, Iso.inv_hom_id]

end PointedCospan

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory

variable {V W U : Type} {j : V → W} {k : W → U}

namespace PathColor

abbrev Diagram (V : Type) := SplitDiagram (OrderedContext (PathColor V)) DG.DGCat

variable {X : Diagram V} {Y : Diagram W} {Z : Diagram U}

/-- Morphism across reindexing. -/
@[ext (flat := false)] structure DiagramMap (j : V → W) (X : Diagram V) (Y : Diagram W) where
  app (x) : X.obj x ⟶ Y.obj ((change j).obj x)
  nat {x y} {f : x ⟶ y} {f' : (change j).obj x ⟶ (change j).obj y}
      (e : (change j).map f = f') (a : Active f) (b : Active f') :
    X.map a ≫ app y = app x ≫ Y.map b
  unit {x} (hx : IsEmpty (Slot x)) :
    app x ≫ (Y.unit ((change_trim j).preservesSlots.blank x hx)).hom = (X.unit hx).hom
  split {x y z} {p : x ⟶ y} {q : x ⟶ z}
      {p' : (change j).obj x ⟶ (change j).obj y} {q' : (change j).obj x ⟶ (change j).obj z}
      (ep : (change j).map p = p') (eq : (change j).map q = q')
      (c : Cuts p q) (d : Cuts p' q') :
    app x ≫ Y.split d = X.split c ≫ (app y ⊗ₘ app z)

namespace DiagramMap

def hom (u : DiagramMap j X Y) :
    X ⟶ (change_trim j).preservesSlots.toPreservesCuts.pullObj Y where
  app := u.app
  natural _ := u.nat rfl _ _
  unit := u.unit
  split _ := u.split rfl rfl _ _

def ofHom (f : X ⟶ (change_trim j).preservesSlots.toPreservesCuts.pullObj Y) :
    DiagramMap j X Y where
  app := f.app
  nat e a _ := by subst e; exact f.natural a
  unit := f.unit
  split ep eq c _ := by subst ep; subst eq; exact f.split c

private theorem change_id {x y : OrderedContext (PathColor V)} (f : x ⟶ y) :
    (change id).map f = f :=
  hom_ext fun _ => change_order ..

def vertical {Y : Diagram V} (f : X ⟶ Y) : DiagramMap id X Y where
  app := f.app
  nat e a _ := by
    cases (change_id _).symm.trans e
    exact f.natural a
  unit := f.unit
  split ep eq c _ := by
    cases (change_id _).symm.trans ep
    cases (change_id _).symm.trans eq
    exact f.split c

def refl (X : Diagram V) : DiagramMap id X X :=
  vertical (𝟙 X)

private theorem change_comp {x y : OrderedContext (PathColor V)} (f : x ⟶ y) :
    (change k).map ((change j).map f) = (change (k ∘ j)).map f :=
  hom_ext fun i => by rw [change_order,change_order,change_order]

def comp (u : DiagramMap j X Y) (v : DiagramMap k Y Z) : DiagramMap (k ∘ j) X Z where
  app x := u.app x ≫ v.app _
  nat e a b := by
    erw [← assoc, u.nat rfl a ((change_trim j).preservesSlots.active a), assoc,
      v.nat ((change_comp (j := j) (k := k) _).trans e) ((change_trim j).preservesSlots.active a) b, assoc]
  unit {x} hx := by rw [assoc,v.unit ((change_trim j).preservesSlots.blank x hx),u.unit hx]
  split ep eq c d := by
    erw [assoc, v.split ((change_comp (j := j) (k := k) _).trans ep)
        ((change_comp (j := j) (k := k) _).trans eq)
      ((change_trim j).preservesSlots.cuts c) d,
      ← assoc, u.split rfl rfl c, assoc, tensorHom_comp_tensorHom]

def doubled (u : DiagramMap j X Y) :
    AlgebraDiagram.Map j ((double V).realize X) ((double W).realize Y) where
  app _ := u.app _
  maps := {
    nat f := u.nat (change_double_map j f) _ _
    split p := u.split (change_double_fst j p) (change_double_snd j p) _ _
    unit v := u.unit ((double V).blank v)
  }

def positive (u : DiagramMap j X Y) :
    AlgebraDiagram.Map j ((plus V).realize X) ((plus W).realize Y) where
  app _ := u.app _
  maps := {
    nat f := u.nat (change_edgeContext j f.hom) _ _
    split p := u.split (change_edgeContext j p.fst) (change_edgeContext j p.snd) _ _
    unit v := u.unit ((plus V).blank v)
  }

def negative (u : DiagramMap j X Y) :
    AlgebraDiagram.Map j ((minus V).realize X) ((minus W).realize Y) where
  app _ := u.app _
  maps := {
    nat f := u.nat (change_edgeContext_minus j f.hom) _ _
    split p := u.split (change_edgeContext_minus j p.fst) (change_edgeContext_minus j p.snd) _ _
    unit v := u.unit ((minus V).blank v)
  }

end DiagramMap

open VertexString

structure SingleEdge (V : Type) where
  color : Fin 2 → V

namespace SingleEdge

def relabel (j : V → W) (s : SingleEdge V) : SingleEdge W :=
  ⟨j ∘ s.color⟩

abbrev vertexString (s : SingleEdge V) : VertexString V := ⟨1, s.color⟩

abbrev src (s : SingleEdge V) := s.color 0

abbrev tgt (s : SingleEdge V) := s.color 1

abbrev literal (p q : V) : SingleEdge V := ⟨tune⟦p, q⟧.color⟩

abbrev loop (q : V) : VertexString V := ⟨1, fun _ => q⟩

def unit (q : V) : VertexString.ActiveMap false (one q) (loop q) :=
  ⟨⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => rfl⟩, rfl, fun _ => rfl⟩

def pair (s : SingleEdge V) : VertexString.ActiveMap false s.vertexString.palindrome (loop s.tgt) :=
  let f := VertexString.ActiveMap.toEndpoints s.vertexString.palindrome
  ⟨⟨f, f.mono, by
      intro i
      change Fin 2 at i
      fin_cases i
      · exact f.preservesColor 0
      exact f.preservesColor (Fin.last 1)⟩,
    f.first,fun _ => f.final⟩

def pointedCospan (s : SingleEdge V) : PointedCospan (OrderedContext (PathColor V)) where
  src := (double V).obj s.vertexString
  tgt := (plus V).obj (loop s.tgt)
  base := (plus V).obj (one s.tgt)
  emptyBase := (plus V).blank _
  arrow := (plus V).map s.pair
  active := (plus V).active _
  pointMap := (plus V).map (unit s.tgt)

abbrev pointedTarget (s : SingleEdge V) (X : Diagram V) : PointedTarget :=
  s.pointedCospan.evalDiagram X

theorem pointedCospan_order (s : SingleEdge V) (i) :
    InputOrder.order (s.pointedCospan.arrow.hom.term i) = [(0 : Fin 2), (1 : Fin 2)] := by
  change Fin 1 at i
  rw [Subsingleton.elim i 0]
  exact plus_order s.pair 0

theorem unit_order (s : SingleEdge V) (i) :
    InputOrder.order (s.pointedCospan.pointMap.hom.term i) = [] :=
  plus_order (unit s.tgt) i

theorem change_stack (s : SingleEdge V) (j : V → W) :
    (change j).map s.pointedCospan.arrow = (s.relabel j).pointedCospan.arrow :=
  PathColor.hom_ext fun _ => by rw [change_order,pointedCospan_order,pointedCospan_order]

theorem change_seed (s : SingleEdge V) (j : V → W) :
    (change j).map s.pointedCospan.pointMap = (s.relabel j).pointedCospan.pointMap :=
  PathColor.hom_ext fun _ => by rw [change_order,unit_order,unit_order]

end SingleEdge

def DiagramMap.compositionMap (u : DiagramMap j X Y) (s : SingleEdge V) :
    PointedTarget.Map (s.pointedTarget X) ((s.relabel j).pointedTarget Y) where
  src := u.app _
  tgt := u.app _
  comm := u.nat (s.change_stack j) s.pointedCospan.active _
  preservesPoint := by
    refine DGCat.obj_congr (show
        (X.unit s.pointedCospan.emptyBase).inv ≫ X.map s.pointedCospan.pointMap_active ≫ u.app s.pointedCospan.tgt =
        (Y.unit (s.relabel j).pointedCospan.emptyBase).inv ≫ Y.map (s.relabel j).pointedCospan.pointMap_active from ?_) ()
    erw [u.nat (s.change_seed j) _ (s.relabel j).pointedCospan.pointMap_active, ← assoc]
    congr 1
    erw [← cancel_mono (Y.unit (s.relabel j).pointedCospan.emptyBase).hom, assoc,
      u.unit s.pointedCospan.emptyBase, Iso.inv_hom_id, Iso.inv_hom_id]

end PathColor

end

end OAI.CategoryTheory.DG
