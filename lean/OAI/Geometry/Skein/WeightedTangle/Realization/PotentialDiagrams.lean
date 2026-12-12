import OAI.CategoryTheory.DG.RestrictionEquivalence
import OAI.CategoryTheory.DG.SimplicialCurvature.Basic
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction
import OAI.Geometry.Skein.WeightedTangle.SiteTransformations

/-!
Potential diagrams on site families admit morphisms, pullbacks and reflection. Compatibility on
disks and triviality at sites without ports are recorded separately.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.BigradedDG.Curved hiding assoc
open OAI.CategoryTheory.DG.SimplicialDGCat hiding entry
set_option backward.isDefEq.lazyProjDelta false
open OAI.CategoryTheory.DG.SimplicialCurvature.Resolution
attribute [local instance] DGCat.relativeDK

universe u v u' v' w t
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {P : K ⥤ J}
  {I : Type w} [Category.{t} I]

section
variable {G : SplitDiagram J DGCat}

structure PotentialIso (X Y : Resolution G) where
  e : X.diagram ≅ Y.diagram
  square (x : J) :
    X.vertexMap.app x ≫ vertexBase.map (e.hom.app x) = Y.vertexMap.app x

variable {X Y : Resolution G}

def PotentialIso.pull (w : PotentialIso X Y) (s : PreservesCuts P) :
    PotentialIso (X.pull s) (Y.pull s) :=
  ⟨(s.pull SimplicialCurvedCat).mapIso w.e, fun _ => w.square _⟩

def PotentialIso.symm (w : PotentialIso X Y) : PotentialIso Y X :=
  ⟨w.e.symm, fun x => by
    have id : w.e.hom.app x ≫ w.e.symm.hom.app x = 𝟙 _ :=
      congrArg (·.app x) w.e.hom_inv_id
    erw [← w.square, _root_.CategoryTheory.Category.assoc, ← vertexBase.map_comp, id, vertexBase.map_id, comp_id]⟩

def PotentialIso.link (w : PotentialIso X Y) : Map X Y :=
  ⟨𝟙 _, w.e.hom, fun x => (w.square x).trans (id_comp _).symm⟩

end

private def whiskerProjection
    {C : Type*} {D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D]
    (U : C ⥤ D) [U.Braided] (s : PreservesCuts P)
    (G : I ⥤ SplitDiagram J D) (E : I ⥤ SplitDiagram J C)
    (i : G ⟶ E ⋙ SplitDiagram.post J U) :
    G ⋙ s.pull D ⟶ (E ⋙ s.pull C) ⋙ SplitDiagram.post K U :=
  Functor.whiskerRight i _

private lemma exists_lifted_transformation
    [P.IsEquivalence] (s : PreservesSlots P)
    {C : Type*} {D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D]
    (U : C ⥤ D) [U.Braided]
    (G : I ⥤ SplitDiagram J D) (E : I ⥤ SplitDiagram J C)
    (f : G ⋙ s.pull D ⟶ (E ⋙ s.pull C) ⋙ SplitDiagram.post K U) :
    ∃ i, whiskerProjection U s.toPreservesCuts G E i = f := by
  have := s.isEquivalence_pull (C := D)
  let V := (Functor.whiskeringRight I _ _).obj (s.pull D)
  exact V.map_surjective (X := G) (Y := E ⋙ SplitDiagram.post J U) f

structure PotentialDiagram (G : I ⥤ SplitDiagram J DGCat) where
  E : I ⥤ SplitDiagram J SimplicialCurvedCat
  i : G ⟶ E ⋙ SplitDiagram.post J vertexBase

section
variable {G : I ⥤ SplitDiagram J DGCat}

def PotentialDiagram.pull (X : PotentialDiagram G) (s : PreservesCuts P) :
    PotentialDiagram (G ⋙ s.pull DGCat) :=
  ⟨X.E ⋙ s.pull SimplicialCurvedCat, whiskerProjection _ s _ _ X.i⟩

def PotentialDiagram.pre {F : I ⥤ SplitDiagram J DGCat} (X : PotentialDiagram G) (f : F ⟶ G) :
    PotentialDiagram F :=
  ⟨X.E, f ≫ X.i⟩

def PotentialDiagram.at' (X : PotentialDiagram G) (n : I) : Resolution (G.obj n) :=
  ⟨X.E.obj n, X.i.app n⟩

def PotentialDiagram.termFamily (X : PotentialDiagram G) {a b} (p : a ⟶ b) :
    Map (X.at' a) (X.at' b) :=
  ⟨G.map p, X.E.map p, fun x =>
    congrArg (·.app x) (X.i.naturality p).symm⟩

lemma PotentialDiagram.termFamily_id (X : PotentialDiagram G) (a) :
    X.termFamily (𝟙 a) = Map.id _ :=
  Map.ext (G.map_id a) (X.E.map_id a)

lemma PotentialDiagram.termFamily_comp (X : PotentialDiagram G) {a b c} (p : a ⟶ b) (q : b ⟶ c) :
    X.termFamily (p ≫ q) = (X.termFamily p).comp (X.termFamily q) :=
  Map.ext (G.map_comp p q) (X.E.map_comp p q)

def PotentialDiagram.ascend [P.IsEquivalence] (t : PreservesSlots P)
    (Y : PotentialDiagram (G ⋙ t.pull DGCat)) :
    Σ X : PotentialDiagram G, ∀ a, (PotentialIso (Y.at' a) ((X.at' a).pull t.toPreservesCuts)) := by
  have := t.isEquivalence_pull (C := SimplicialCurvedCat)
  have := t.isEquivalence_pull (C := DGCat)
  let W := (Functor.whiskeringRight I _ _).obj (t.pull SimplicialCurvedCat)
  let E := W.objPreimage Y.E
  let e : Y.E ≅ E ⋙ t.pull SimplicialCurvedCat := (W.objObjPreimageIso Y.E).symm
  choose i h using exists_lifted_transformation t vertexBase G E (Y.i ≫ Functor.whiskerRight e.hom _)
  refine ⟨⟨E, i⟩, fun a => ⟨e.app a, fun x => ?_⟩⟩
  exact congrArg (fun k => (k.app a).app x) h.symm

end

section
variable {G H : SplitDiagram J DGCat} {X : Resolution G} {Y : Resolution H}
  {V : DGCat ⥤ DGCat} {T : WithPotential ⥤ WithPotential} [V.Braided] [T.Braided]
  {r : TwistComparison V T}

/-- Belt at specified base. -/
def PotentialMorphism (r : TwistComparison V T) (X : Resolution G) (Y : Resolution H)
    (f : G ⟶ SplitDiagram.postObj V H) : Type _ :=
  { u : MapOver r X Y // u.base = f }

variable {f : G ⟶ SplitDiagram.postObj V H}

def PotentialMorphism.pull (w : PotentialMorphism r X Y f) (s : PreservesCuts P) :
    PotentialMorphism r (X.pull s) (Y.pull s) ((s.pull _).map f) := by
  obtain ⟨u, rfl⟩ := w
  exact ⟨u.pull s, rfl⟩

def PotentialMorphism.pre (w : PotentialMorphism r X Y f)
    {A B : SplitDiagram J DGCat} {a : A ⟶ G} {b : B ⟶ H} {v : A ⟶ SplitDiagram.postObj V B}
    (sq : a ≫ f = v ≫ (SplitDiagram.post J V).map b) :
    PotentialMorphism r (X.pre a) (Y.pre b) v := by
  obtain ⟨u, rfl⟩ := w
  exact ⟨u.pre v sq, rfl⟩

def PotentialMorphism.potentialIso (w : PotentialMorphism r X Y f)
    {X' : Resolution G} {Y' : Resolution H} (a : PotentialIso X X') (b : PotentialIso Y Y') :
    PotentialMorphism r X' Y' f := by
  obtain ⟨u, rfl⟩ := w
  have h : PotentialMorphism r X Y' u.base :=
    ⟨u.after b.link, (congrArg (u.base ≫ ·) ((SplitDiagram.post J V).map_id _)).trans (comp_id _)⟩
  obtain ⟨v, h⟩ := h
  refine ⟨⟨v.base, a.e.inv ≫ v.diagramMap, fun x => ?_⟩, h⟩
  have e : X'.vertexMap.app x ≫ vertexBase.map (a.e.inv.app x) = X.vertexMap.app x :=
    a.symm.square x
  change _ ≫ vertexBase.map (_ ≫ _) ≫ _ = _
  erw [vertexBase.map_comp, _root_.CategoryTheory.Category.assoc,
      ← _root_.CategoryTheory.Category.assoc, e, v.square]

def PotentialMorphism.detect [P.IsEquivalence] (s : PreservesSlots P)
    (w : PotentialMorphism r (X.pull s.toPreservesCuts) (Y.pull s.toPreservesCuts)
        ((s.pull _).map f)) :
    PotentialMorphism r X Y f := by
  obtain ⟨u, eq⟩ := w
  have := s.isEquivalence_pull (C := SimplicialCurvedCat)
  choose b d using (s.pull SimplicialCurvedCat).map_surjective
    (Y := SplitDiagram.postObj (post T) Y.diagram) u.diagramMap
  have here (z : K) :
      X.vertexMap.app (P.obj z) ≫ vertexBase.map (b.app (P.obj z)) ≫
        (vertexComparison r).app (Y.diagram.obj (P.obj z)) =
        f.app (P.obj z) ≫ V.map (Y.vertexMap.app (P.obj z)) := by
    have e := u.square z
    rw [eq, ← d] at e
    exact e
  refine ⟨⟨f, b, ?_⟩, rfl⟩
  intro y
  let z := P.objPreimage y
  let x := P.obj z
  let h := Active.fromIso (P.objObjPreimageIso y).hom
  have := G.map_iso h
  have xe :
      G.map h ≫ X.vertexMap.app y = X.vertexMap.app x ≫ vertexBase.map (X.diagram.map h) :=
    X.vertexMap.natural h
  have fe :
      G.map h ≫ f.app y = f.app x ≫ V.map (H.map h) :=
    f.natural h
  have ye :
      H.map h ≫ Y.vertexMap.app y = Y.vertexMap.app x ≫ vertexBase.map (Y.diagram.map h) :=
    Y.vertexMap.natural h
  have be :
      X.diagram.map h ≫ b.app y = b.app x ≫ (post T).map (Y.diagram.map h) :=
    b.natural h
  erw [← cancel_epi (G.map h), ← _root_.CategoryTheory.Category.assoc, xe,
      ← _root_.CategoryTheory.Category.assoc (G.map h), fe,
      _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, ← V.map_comp, ye, V.map_comp, ← _root_.CategoryTheory.Category.assoc (vertexBase.map _),
      ← vertexBase.map_comp, be, vertexBase.map_comp, _root_.CategoryTheory.Category.assoc, MapOver.vertexComparison_nat,
      ← _root_.CategoryTheory.Category.assoc (vertexBase.map (b.app _)), ← _root_.CategoryTheory.Category.assoc, here z, _root_.CategoryTheory.Category.assoc]

end

abbrev forgetPotential : SimplicialCurvedCat ⥤ DGCat := realizePotential ⋙ WithPotential.forget

lemma forget_natural {x y : SimplicialCurvedCat} (f : x ⟶ y) :
    vertexBase.map f ≫ WithPotential.forget.map (vertexMap.app y) =
      WithPotential.forget.map (vertexMap.app x) ≫ forgetPotential.map f :=
  (Functor.whiskerRight vertexMap WithPotential.forget).naturality f

section
variable {G : SplitDiagram J DGCat}

lemma entry_slide (X : Resolution G) {x y : J} {f : x ⟶ y} (h : Active f) :
    G.map h ≫ X.entry y = X.entry x ≫ forgetPotential.map (X.diagram.map h) := by
  have e := X.vertexMap.natural h
  unfold Resolution.entry
  erw [← _root_.CategoryTheory.Category.assoc, e, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc]
  exact congrArg (X.vertexMap.app x ≫ ·) (forget_natural _)

lemma PotentialIso.entry {X Y : Resolution G} (w : PotentialIso X Y) (x : J) :
    X.entry x ≫ forgetPotential.map (w.e.hom.app x) = Y.entry x := by
  unfold Resolution.entry
  erw [← w.square, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc]
  symm
  exact congrArg (X.vertexMap.app x ≫ ·) (forget_natural _)

def PotentialIso.iso {X Y : Resolution G} (w : PotentialIso X Y) (x : J) :
    X.diagram.obj x ≅ Y.diagram.obj x :=
  ⟨w.e.hom.app x, w.e.inv.app x,
    congrArg (·.app x) w.e.hom_inv_id, congrArg (·.app x) w.e.inv_hom_id⟩

lemma PotentialIso.preservesValidity {X Y : Resolution G} (w : PotentialIso X Y)
    (h : X.SegalResolution) :
    Y.SegalResolution := by
  refine ⟨h.segal, fun x => ?_⟩
  rw [← w.entry]
  exact WeakEq.comp (f := X.entry x) (h.dk x) (WeakEq.iso (forgetPotential.map (w.iso x).hom))

lemma reflectsValidity [P.EssSurj] (t : PreservesSlots P) (X : Resolution G)
    (h : (X.pull t.toPreservesCuts).SegalResolution) : X.SegalResolution := by
  refine ⟨(t.segal_pull_iff G).mp h.segal, fun x => ?_⟩
  have e := Active.fromIso (P.objObjPreimageIso x).hom
  have := G.map_iso e
  have := X.diagram.map_iso e
  change WeakEq (X.entry x)
  rw [← WeakEq.right (WeakEq.iso (G.map e)), entry_slide]
  exact WeakEq.comp (f := X.entry _) (h.dk (P.objPreimage x)) (WeakEq.iso _)

end

section
variable {G : SplitDiagram J DGCat} {X : Resolution G}
  {V : DGCat ⥤ DGCat} {T : WithPotential ⥤ WithPotential} [V.Braided] [T.Braided]
  {r : TwistComparison V T}

lemma jets {Y : Resolution G} (e : X.diagram = Y.diagram)
    (h : ∀ x, HEq (X.vertexMap.app x) (Y.vertexMap.app x)) : X = Y := by
  cases X; cases Y; cases e
  rename_i i j
  have p : i = j := SplitDiagram.Hom.ext (funext fun x => eq_of_heq (h x))
  cases p
  rfl

lemma jets_pull (X : Resolution G) (p : PreservesCuts P)
    {L : Type w} [Category.{t} L] [HasProjections L] {Q : L ⥤ K} (q : PreservesCuts Q) :
    (X.pull p).pull q = X.pull (q.comp p) :=
  jets rfl fun _ => .rfl

lemma jets_pre {A : SplitDiagram J DGCat} (X : Resolution G) (a : A ⟶ G) (p : PreservesCuts P) :
    (X.pre a).pull p = (X.pull p).pre ((p.pull DGCat).map a) :=
  jets rfl fun _ => .rfl

def PotentialMorphism.over {Q : K ⥤ J} {p : PreservesCuts P} {q : PreservesCuts Q} (e : P = Q)
    {B : SplitDiagram K DGCat} {Y : Resolution B}
    {f : B ⟶ SplitDiagram.postObj V (p.pullObj G)} (w : PotentialMorphism r Y (X.pull p) f)
    {A D : SplitDiagram K DGCat} {a : A ⟶ B} {d : D ⟶ q.pullObj G} {v : A ⟶
        SplitDiagram.postObj V D}
    (h : ∀ x, HEq (a.app x ≫ f.app x) (v.app x ≫ V.map (d.app x))) :
    PotentialMorphism r (Y.pre a) ((X.pull q).pre d) v := by
  subst Q
  exact w.pre (SplitDiagram.Hom.ext (funext fun x => eq_of_heq (h x)))

def PotentialMorphism.cross {p : PreservesCuts P}
    {R : K ⥤ K} {S : J ⥤ J} {m : PreservesCuts R} {n : PreservesCuts S}
    (e : P ⋙ S = R ⋙ P)
    {f : G ⟶ SplitDiagram.postObj V (n.pullObj G)} (w : PotentialMorphism r X (X.pull n) f)
    {A : SplitDiagram K DGCat} {a : A ⟶ p.pullObj G}
    {v : A ⟶ SplitDiagram.postObj V (m.pullObj A)}
    (h : ∀ x, HEq (a.app x ≫ f.app (P.obj x))
        (v.app x ≫ V.map (a.app (R.obj x)))) :
    PotentialMorphism r ((X.pull p).pre a) (((X.pull p).pre a).pull m) v := by
  have wp := w.pull p
  rewrite [jets_pull] at wp
  rewrite [jets_pre, jets_pull]
  exact PotentialMorphism.over (p := p.comp n) (q := m.comp p) (X := X) e wp
    (d := (m.pull DGCat).map a) h

end

section
variable {C : Type u} [Category.{v} C]
  {A B D Ai Bi Di : C}

structure Matched (f : A ⟶ B) (g : Ai ⟶ Bi) : Prop where
  left : A = Ai
  right : B = Bi
  eq : HEq f g

lemma Matched.refl (f : A ⟶ B) : Matched f f :=
  ⟨rfl, rfl, .rfl⟩

lemma Matched.of_eq {f g : A ⟶ B} (e : f = g) : Matched f g := by subst g; exact .refl _

lemma Matched.symm {f : A ⟶ B} {g : Ai ⟶ Bi} (e : Matched f g) : Matched g f :=
  ⟨e.left.symm, e.right.symm, e.eq.symm⟩

lemma Matched.trans {f : A ⟶ B} {g : Ai ⟶ Bi} {h : D ⟶ Di}
    (e : Matched f g) (d : Matched g h) : Matched f h :=
  ⟨e.left.trans d.left, e.right.trans d.right, e.eq.trans d.eq⟩

lemma Matched.comp {f : A ⟶ B} {g : B ⟶ D} {f' : Ai ⟶ Bi} {g' : Bi ⟶ Di}
    (e : Matched f f') (d : Matched g g') : Matched (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, k⟩ := e
  obtain ⟨-, rfl, l⟩ := d
  cases k; cases l; exact .refl _

lemma Matched.map {f : A ⟶ B} {g : Ai ⟶ Bi} (F : C ⥤ C) (e : Matched f g) :
    Matched (F.map f) (F.map g) := by
  obtain ⟨rfl, rfl, k⟩ := e; cases k; exact .refl _

lemma Matched.post_eqToHom (f : A ⟶ B) (e : B = D) :
    Matched (f ≫ eqToHom e) f := by
  subst D; exact .of_eq (comp_id _)

end

lemma app_matched {G H : SplitDiagram J DGCat} (f : G ⟶ H) {x y : J} (e : x = y) :
    Matched (f.app x) (f.app y) := by subst y; exact .refl _

def castTrans {G H G' H' : SplitDiagram J DGCat} (f : G ⟶ H)
    (s : G' = G) (t : H' = H)
    (app : ∀ x, G'.obj x ⟶ H'.obj x) (h : ∀ x, HEq (app x) (f.app x)) :
    G' ⟶ H' where
  app := app
  natural := by
    subst G'; subst H'; rw [funext (fun x => eq_of_heq (h x))]
    exact f.natural
  split := by
    subst G'; subst H'; rw [funext (fun x => eq_of_heq (h x))]
    exact f.split
  unit := by
    subst G'; subst H'; rw [funext (fun x => eq_of_heq (h x))]
    exact f.unit

lemma pull_same {Q : K ⥤ J} (p : PreservesCuts P) (q : PreservesCuts Q)
    (e : P = Q) (G : SplitDiagram J DGCat) :
    p.pullObj G = q.pullObj G := by subst Q; rfl

lemma post_pull_same {Q : K ⥤ J} (p : PreservesCuts P) (q : PreservesCuts Q)
    (e : P = Q) (G : SplitDiagram J DGCat) (V : DGCat ⥤ DGCat) [V.Braided] :
    SplitDiagram.postObj V (p.pullObj G) = q.pullObj (SplitDiagram.postObj V G) := by subst Q; rfl

section
variable {G : SplitDiagram J DGCat} {X : Resolution G}
  {V : DGCat ⥤ DGCat} {T : WithPotential ⥤ WithPotential} [V.Braided] [T.Braided]
  {r : TwistComparison V T}

def PotentialMorphism.across {Q : K ⥤ J} {p : PreservesCuts P} {q : PreservesCuts Q} (e : P = Q)
    {B : SplitDiagram K DGCat} {Y : Resolution B}
    {f : B ⟶ SplitDiagram.postObj V (p.pullObj G)}
    (h : ∀ g : B ⟶ SplitDiagram.postObj V (q.pullObj G),
       (∀ x, Matched (g.app x) (f.app x)) → PotentialMorphism r Y (X.pull q) g) :
    PotentialMorphism r Y (X.pull p) f := by
  subst Q
  exact h f fun _ => .refl _

def PotentialMorphism.cover [P.IsEquivalence] (p : PreservesSlots P)
    {R : K ⥤ K} {S : J ⥤ J} (m : PreservesCuts R) {n : PreservesCuts S}
    {f : G ⟶ SplitDiagram.postObj V (n.pullObj G)}
    (e : P ⋙ S = R ⋙ P)
    (h : ∀ g : p.pullObj G ⟶ SplitDiagram.postObj V (m.pullObj (p.pullObj G)),
      (∀ x, Matched (g.app x) (f.app (P.obj x))) →
      PotentialMorphism r (X.pull p.toPreservesCuts) ((X.pull p.toPreservesCuts).pull m) g) :
    PotentialMorphism r X (X.pull n) f := by
  apply PotentialMorphism.detect p
  rewrite [jets_pull]
  refine PotentialMorphism.across (q := m.comp p.toPreservesCuts) e ?_
  intro g hg
  have t := h g hg
  rewrite [jets_pull] at t
  exact t

end

variable {G H : I ⥤ SplitDiagram J DGCat}

lemma PotentialDiagram.pull_at (X : PotentialDiagram G) (p : PreservesCuts P) (a : I) :
    (X.pull p).at' a = (X.at' a).pull p :=
  jets rfl fun _ => .rfl

lemma PotentialDiagram.pre_at (X : PotentialDiagram G) (f : H ⟶ G) (a : I) :
    (X.pre f).at' a = (X.at' a).pre (f.app a) :=
  jets rfl fun _ => .rfl

def PotentialDiagram.span {L : Type*} [Category* L] [HasProjections L] {Q : K ⥤ L}
    [P.IsEquivalence] (p : PreservesSlots P) (q : PreservesCuts Q)
    {A : I ⥤ SplitDiagram L DGCat}
    (f : G ⋙ p.pull DGCat ⟶ A ⋙ q.pull DGCat)
    (Y : PotentialDiagram A) :
    Σ X : PotentialDiagram G, ∀ a, (PotentialIso
      (((Y.at' a).pull q).pre (f.app a)) ((X.at' a).pull p.toPreservesCuts)) := by
  obtain ⟨X, w⟩ := PotentialDiagram.ascend p ((Y.pull q).pre f)
  refine ⟨X, fun a => ?_⟩
  have t := w a
  rewrite [PotentialDiagram.pre_at, PotentialDiagram.pull_at] at t
  exact t

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.BigradedDG.Curved hiding assoc
open OAI.CategoryTheory.DG.SimplicialDGCat hiding entry
set_option backward.isDefEq.lazyProjDelta false
open OAI.CategoryTheory.DG.SimplicialCurvature.Resolution
attribute [local instance] DGCat.relativeDK

open Manifold.Gluing Set Function PhasedTangle FramedFamily
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}

namespace SiteFunctors

abbrev forgetSites : PreservesCuts project.totalMap :=
  project.strictOnSlots.preservesSlots.toPreservesCuts

abbrev siteFunctor (g : SiteTransformation) : PreservesCuts g.move :=
  g.sub.strictOnSlots.preservesSlots.toPreservesCuts

abbrev base : SpatialAlgebra.GlobalDiagram .bare ⥤ SplitDiagram SiteContexts DGCat :=
  forgetSites.pull DGCat

variable {F G : SpatialAlgebra.GlobalDiagram .bare}

def forgetWeights (G : SpatialAlgebra.GlobalDiagram .bare) :
    base.obj G ⟶ (siteFunctor SiteTransformation.forgetWeights).pullObj (base.obj G) :=
  castTrans (𝟙 (base.obj G)) rfl
    (pull_same ((siteFunctor SiteTransformation.forgetWeights).comp forgetSites) forgetSites
        SiteTransformation.forgetWeights_project G)
    (fun _ => 𝟙 _) (fun _ => .rfl)

def reweight (G : SpatialAlgebra.GlobalDiagram .bare) (r : Reweighting) :
    base.obj G ⟶ (siteFunctor (.reweighting r)).pullObj (base.obj G) :=
  castTrans (𝟙 (base.obj G)) rfl
    (pull_same ((siteFunctor (.reweighting r)).comp forgetSites) forgetSites
        (SiteTransformation.reweighting_project r) G)
    (fun _ => 𝟙 _) (fun _ => .rfl)

/-- With explicit identity post. -/
abbrev reweightOver (G : SpatialAlgebra.GlobalDiagram .bare) (r : Reweighting) :=
  mapOverId (reweight G r)

/-- Stage ray on Hall. -/
def reflect (m : SpatialAlgebra.Mirror G) :
    base.obj G ⟶ SplitDiagram.postObj DGCat.opp ((siteFunctor SiteTransformation.minus).pullObj
        (base.obj G)) :=
  castTrans (base.map m.hom) rfl
    (post_pull_same ((siteFunctor SiteTransformation.minus).comp forgetSites)
      (forgetSites.comp (SpatialAlgebra.reversal .bare).preservesCuts) SiteTransformation.minus_project G DGCat.opp)
    (fun x => m.component (project.totalMap.obj x)) (fun _ => .rfl)

/-- The bending coefficient for positive rescaling by k. -/
def turn (k : ℝ) (h : 0 < k) : ℂˣ :=
  (Units.map Complex.ofRealHom (Units.mk0 k h.ne'))⁻¹

def ReflectionAndScaling (m : SpatialAlgebra.Mirror G) (X : Resolution (base.obj G)) : Type _ :=
  PotentialMorphism TwistComparison.opposite X (X.pull (siteFunctor SiteTransformation.minus))
    (reflect m) ×
  ∀ (k : ℝ) (h : 0 < k),
    PotentialMorphism (TwistComparison.scale (turn k h)) X
      (X.pull (siteFunctor (.reweighting (.scale k h)))) (reweightOver G (.scale k h))

end SiteFunctors

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.BigradedDG.Curved hiding assoc
open OAI.CategoryTheory.DG.SimplicialDGCat hiding entry
set_option backward.isDefEq.lazyProjDelta false
open OAI.CategoryTheory.DG.SimplicialCurvature.Resolution
attribute [local instance] DGCat.relativeDK

open Manifold.Gluing Set Function PhasedTangle FramedFamily
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}

open SiteFunctors PortAction OAI.CategoryTheory.StrictBar

def HasNoPorts (x : SiteContexts) : Prop :=
  ∀ (i : Fin x.fiber.len) (p), ((x.fiber.color i).s p).count = 0

abbrev corner (s : Site M) : SiteContexts :=
  ⟨.op Topology.Prism.unit, ⟨1, fun _ => SiteFamily.const s⟩⟩

def HasTrivialPotential (P : SimplicialCurvedCat) : Prop := ZeroAtVertex P ∧ IsoTransitions P

namespace PotentialConditions

variable {G S : SpatialAlgebra.GlobalDiagram .bare} (X : Resolution (base.obj G))

/-- Actual stage object viewed at a corner. -/
abbrev embeddingAtSite (v : S ⟶ G) (s : Site M) :
    (SpatialAlgebra.actual S s.boundary).toCategory ⟶ (base.obj G).obj (corner s) :=
  actualInclusion S s.boundary ≫ (base.map v).app (corner s)

def CorrectOnDisk (a : StrandDot S) (v : S ⟶ G) : Prop :=
  ∀ (s : Site Manifold.Collars.planeCylinder) (z : DecoratedTangle s.boundary) {ε : ℝ}, 0 < ε →
    ∃ (p : ℕ → ℝ) (u : PortInsertions s ε z),
      (∀ i : s.ports, p i = (s.port i).weight) ∧
      let j := embeddingAtSite v s ≫ X.entry (corner s)
      mapClass j rfl (u.weightedAction a p) =
        (realizePotential.obj (X.diagram.obj (corner s))).P.cls (j.obj z)

def TrivialWithoutPorts : Prop :=
  ∀ x, HasNoPorts x → HasTrivialPotential (X.diagram.obj x)

structure RealizesPotentials (m : SpatialAlgebra.Mirror G) (a : StrandDot S) (v : S ⟶ G) where
  valid : X.SegalResolution
  equivariant : ReflectionAndScaling m X
  trivialWithoutPorts : TrivialWithoutPorts X
  realizesDots : CorrectOnDisk X a v

end PotentialConditions

lemma HasTrivialPotential.map {P Q : SimplicialCurvedCat} (h : HasTrivialPotential P) (e : P ≅ Q) :
    HasTrivialPotential Q := by
  constructor
  · let g := e.app SimplicialDGCat.root
    intro z
    let y := g.inv.hom.obj z
    have zy : z = g.hom.hom.obj y :=
      congrArg (fun f => f.hom.obj z) g.inv_hom_id.symm
    have s := g.hom.sends y
    rw [h.1, Algebra.BigradedComplex.CochainMap.map_zero] at s
    rw [zy]; exact s.symm
  · intro _ _ f
    have := h.2 f
    suffices IsIso (e.hom.app _ ≫ Q.map f) from
      IsIso.of_isIso_comp_left (e.hom.app _) (Q.map f)
    rw [← e.hom.naturality]; infer_instance

end

end OAI.Geometry.Skein.WeightedTangle.Realization
