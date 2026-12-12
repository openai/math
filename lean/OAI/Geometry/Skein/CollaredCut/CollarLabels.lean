import OAI.CategoryTheory.DG.DerivedDiagrams
import OAI.Geometry.Skein.CollaredCut.LabeledCuts
import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope

/-!
A collared cut determines a diagram of boundary labels and changes of collar coordinates. Excision
is expressed by comparison of the resulting cocones.
-/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily
open OAI.CategoryTheory.DG SpatialAlgebra _root_.CategoryTheory Opposite
open Set Filter
open scoped _root_.Topology

variable {h : PhaseMode} {P Q : Topology.Prism}

structure Label (h : PhaseMode) (Y : OpenManifold 2) [T2Space Y.X] (P : Topology.Prism) where
  pointLabel : P → PhasedPoints h Y
  piecewiseSmooth : BoundaryPlot (fun p => boundaryOfBeads (pointLabel p))

namespace Label

variable {Y : OpenManifold 2} [T2Space Y.X]

@[ext]
lemma ext {a b : Label h Y P} (e : ∀ p, a.pointLabel p = b.pointLabel p) : a = b := by
  cases a; cases b; cases funext e; rfl

def steady (P : Topology.Prism) (a : PhasedPoints h Y) : Label h Y P :=
  ⟨fun _ => a, BoundaryPlot.const _⟩

def pull (a : Label h Y P) (r : Q ⟶ P) : Label h Y Q :=
  ⟨fun q => a.pointLabel (r q), a.piecewiseSmooth.reindex (Topology.Prism.piecewiseLinear _)⟩

/-- Action on levels. -/
def shift (h : PhaseMode) (Y : OpenManifold 2) [T2Space Y.X] :
    IndexedCat (fun P : Topology.Prismᵒᵖ => LabeledScale (Label h Y P.unop)) where
  act f := LabeledScale.map (fun a => a.pull f.unop)
  id_act _ := rfl
  comp_act _ _ := rfl

end Label

structure UniformEnds {M : Manifold.Collars.CollaredPiece 2} {K : Type}
    (b : K → Background h M) (s : K → Field (Inner M)) : Prop where
  small : ∀ᶠ x in atInfinity M, ∀ k, s k x = 0
  collar : ∀ᶠ z in nearBoundary M, ∀ k, MatchesBoundary M (b k).boundary.field (s k) z

lemma UniformEnds.pre {M : Manifold.Collars.CollaredPiece 2} {K J : Type}
    {b : K → Background h M} {s : K → Field (Inner M)} (h : UniformEnds b s) (f : J → K) :
    UniformEnds (b ∘ f) (s ∘ f) :=
  ⟨h.small.mono (fun _ h k => h (f k)), h.collar.mono (fun _ h k => h (f k))⟩

/-- The through window for one excision. -/
structure CutCollar (h : PhaseMode) where
  z : PhasedSite h
  Y : OpenManifold 2
  [sep : T2Space Y.X]
  band : Y.X × Band → z.piece.inside.X
  localDiffeoAt (x) : LocalDiffeoAt (Y.prod openBand) (Inner z.piece) band x
  inj : Function.Injective band
  proper (u v : Band) : IsClosed (band '' (Prod.snd ⁻¹' Icc u v))
  exists_zeroOnCollar : ∃ s : Field (Inner z.piece),
    UniformEnds (fun _ : Unit => site z) (fun _ => s) ∧ ∀ x, s (band x) = 0

attribute [instance] CutCollar.sep

namespace CutCollar

variable (G : CutCollar h)

abbrev Signature := site G.z

def target (P : Topology.Prism) : Color (allSignatures h) P :=
  ⟨_, fun _ => G.Signature, fun _ => mem_univ _, BackgroundPlot.const _⟩

abbrev point (P : Topology.Prism) : TermContext (Color (allSignatures h) P) :=
  ⟨1, fun _ => G.target P⟩

abbrev LabelFamily (P : Topology.Prism) := Label h G.Y P

/-- Cut wall. -/
def cutLocus (s : CutScale) : Set G.z.piece.inside.X :=
  G.band '' (Prod.snd ⁻¹' range s.height)

def ConstantNear {K : Type} (a : K → Field (Inner G.z.piece))
    (r : Band) (d : K → PhasedPoints h G.Y) :=
  ∀ᶠ t in 𝓝 r, ∀ k y,
    gaugePull (G.Y.prod openBand) G.band 1 (a k) (y, t) =
      gaugePull (G.Y.prod openBand) Prod.fst 1 (boundaryOfBeads (d k)).field (y, t)

/-- Through all cuts at once. -/
def Strict (a : P → Field (Inner G.z.piece)) (l : LabeledScale (G.LabelFamily P)) :=
  ∀ i, G.ConstantNear a (l.cutScale.height i) (l.label i).pointLabel

/-- Criterion on one closure operation. -/
structure Cut (l : LabeledScale (G.LabelFamily P))
    {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {b : P → (i : ι) → Background h (M i)}
    (op : (p : P) → Insertion (b p) G.Signature) : Prop where
  fixed (p q : P) (i) : (op p).placements i = (op q).placements i
  cover (p : P) : (⋃ i, range ((op p).placements i).f) = (G.cutLocus l.cutScale)ᶜ
  plain (p : P) (i) : (b p i).phases = 1
  gauge (p : P) (i) : (op p).gauges i = 1
  realization : ∃ s : P → Field (Inner G.z.piece),
    UniformEnds (fun _ => G.Signature) s ∧
    (∀ i, UniformEnds (fun p => b p i)
      (fun p => gaugePull (Inner (M i)) ((op p).placements i).f 1 (s p))) ∧
    G.Strict s l ∧
    ∀ p a, EqOn ((op p).insert a).field (s p) (G.cutLocus l.cutScale)

end CutCollar

structure CutDiagram (G : CutCollar h) extends
    (Label.shift h G.Y).Change (IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h)))
      (𝟭 _) where
  active (P : Topology.Prism) {l m} (f : l ⟶ m) : Active ((fiberMap (op P)).map f)
  close (P : Topology.Prism) (l : LabeledScale (G.LabelFamily P)) :
    (fiberMap (op P)).obj l ⟶ G.point P
  active_close (P : Topology.Prism) (l) : Active (close P l)
  natural (P : Topology.Prism) {l m} (f : l ⟶ m) :
    (fiberMap (op P)).map f ≫ close P m = close P l
  reindex {P Q : Topology.Prism} (r : Q ⟶ P) (l : LabeledScale (G.LabelFamily P)) :
    ((IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h))).act r.op).map (close P l) =
      eqToHom (toChange.agree r.op l) ≫
        close Q (((Label.shift h G.Y).act r.op).obj l)
  cut (P : Topology.Prism) (l : LabeledScale (G.LabelFamily P)) :
    G.Cut l ((close P l).term 0).op

universe v u
variable {C : Type u} [Category.{v} C] [Relative C] {G : CutCollar h}

namespace CutDiagram

variable (D : CutDiagram G) (F : ActiveCat (Index (allSignatures h)) ⥤ C)

abbrev fiberIncl (h : PhaseMode) (P : Topology.Prism) :=
  Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h)))
    (op P)

/-- Stationary-prism part of the diagram. -/
def fiberDiagram (D : CutDiagram G) (P : Topology.Prism) :
    LabeledScale (G.LabelFamily P) ⥤ ActiveCat (Index (allSignatures h)) where
  obj l := ⟨(fiberIncl h P).obj ((D.fiberMap (op P)).obj l)⟩
  map f := ⟨(fiberIncl h P).map ((D.fiberMap (op P)).map f), D.active P f⟩
  map_id l := ActiveCat.Hom.ext ((D.fiberMap (op P) ⋙ fiberIncl h P).map_id l)
  map_comp f g := ActiveCat.Hom.ext ((D.fiberMap (op P) ⋙ fiberIncl h P).map_comp f g)

def uncut (G : CutCollar h) (P : Topology.Prism) : ActiveCat (Index (allSignatures h)) :=
  ⟨(fiberIncl h P).obj (G.point P)⟩

def cutMap (P : Topology.Prism) (l : LabeledScale (G.LabelFamily P)) :
    (D.fiberDiagram P).obj l ⟶ uncut G P :=
  ⟨(fiberIncl h P).map (D.close P l), D.active_close P l⟩

lemma map_cutMap {l m : LabeledScale (G.LabelFamily P)} (f : l ⟶ m) :
    (D.fiberDiagram P).map f ≫ D.cutMap P m = D.cutMap P l :=
  ActiveCat.Hom.ext ((Functor.map_comp _ _ _).symm.trans
    (congrArg (fiberIncl h P).map (D.natural P f)))

/-- Restrict to constant labels at the unit prism. -/
def constant (G : CutCollar h) :=
  LabeledScale.map (Label.steady (h := h) (Y := G.Y) Topology.Prism.unit)

def vertex (D : CutDiagram G) (F : ActiveCat (Index (allSignatures h)) ⥤ C) :
    LabeledScale (PhasedPoints h G.Y) ⥤ C :=
  constant G ⋙ D.fiberDiagram Topology.Prism.unit ⋙ F

def vertexClose :
    D.vertex F ⟶ (CategoryTheory.Functor.const _).obj (F.obj (uncut G Topology.Prism.unit)) where
  app l := F.map (D.cutMap Topology.Prism.unit ((constant G).obj l))
  naturality _ _ f := by
    change F.map ((D.fiberDiagram Topology.Prism.unit).map ((constant G).map f)) ≫ F.map _ =
      F.map _ ≫ 𝟙 _
    rw [Category.comp_id, ← F.map_comp, map_cutMap]

end CutDiagram

section

open _root_.CategoryTheory.Functor
variable {I : Type} [SmallCategory I]
  {X Y Z : I ⥤ C} {x y z : C}

/-- Two cocones are isomorphic. -/
def IsomorphicCocones (t : DerivedHom X ((const I).obj x)) (s : DerivedHom Y ((const I).obj y)) :=
  ∃ (a : DerivedHom X Y) (b : DerivedHom x y), IsIso a ∧ IsIso b ∧
    a ≫ s = t ≫ hoConst I b

namespace IsomorphicCocones

variable {t : DerivedHom X ((const I).obj x)}
  {s : DerivedHom Y ((const I).obj y)} {r : DerivedHom Z ((const I).obj z)}

lemma symm (h : IsomorphicCocones t s) : IsomorphicCocones s t := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨inv a, inv b, inferInstance, inferInstance, ?_⟩
  rw [← cancel_epi a, IsIso.hom_inv_id_assoc,
      ← Category.assoc, e, Category.assoc, ← HoAction.comp]
  simp

lemma trans (h : IsomorphicCocones t s) (k : IsomorphicCocones s r) : IsomorphicCocones t r := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  obtain ⟨c, d, hc, hd, f⟩ := k
  exact ⟨a ≫ c, b ≫ d, inferInstance, inferInstance, by
    rw [Category.assoc, f, ← Category.assoc, e, Category.assoc, HoAction.comp]⟩

lemma of_we {t : X ⟶ (const I).obj x} {s : Y ⟶ (const I).obj y}
    (a : X ⟶ Y) (b : x ⟶ y) (ha : WeakEq a) (hb : WeakEq b)
    (e : ∀ i, a.app i ≫ s.app i = t.app i ≫ b) :
    IsomorphicCocones (ho t) (ho s) :=
  ⟨ho a, ho b, ha.isIso, hb.isIso, by
    rw [hoConst_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (NatTrans.ext (funext e))⟩

lemma move (h : IsomorphicCocones t s) (k : IsHocolim t) : IsHocolim s := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  have q := k.post b
  rw [← e] at q
  simpa using q.pre (inv a)

end IsomorphicCocones
end

/-- Spatial excision. -/
def Excises (F : ActiveCat (Index (allSignatures h)) ⥤ C) :=
  ∀ {G : CutCollar h} (D : CutDiagram G)
    {X : VertexString (PhasedPoints h G.Y) ⥤ C} {x : C}
    (t : DerivedHom X ((CategoryTheory.Functor.const _).obj x)),
    IsomorphicCocones (res (LabeledScale.forget _) t) (ho (D.vertexClose F)) →
    IsHocolim t

end

end OAI.Geometry.Skein.CollaredCut
