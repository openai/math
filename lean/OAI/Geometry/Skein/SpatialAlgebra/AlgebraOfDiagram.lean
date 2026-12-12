import OAI.CategoryTheory.DG.SplitColimits
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraAction
import OAI.Geometry.Skein.SpatialAlgebra.LocalDiagrams
import OAI.Geometry.Skein.SpatialAlgebra.OperadAction

/-!
A local diagram induces a spatial algebra on its enhancements. Identification of the fibers
transports the operations between models.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open Index
variable {A B : SpatialAlgebra.Algebra T} {X Y : SplitDiagram (Index T) MarkedDG}
variable {I K : Type} [Finite I] [Finite K]
variable {u : I → Color T P} {d : K → Color T P}
variable {F : LaxLabels.{w} MarkedDG} {x y : Index T}

structure AlgebraIdentification (A : SpatialAlgebra.Algebra T)
    (X : SplitDiagram (Index T) MarkedDG) where
  strong : X.Strong
  singletonIso {P : Topology.Prism} (c : Color T P) : A.cat c ≅ X.obj (singleton c)
  step {P Q : Topology.Prism} (c : Color T P) (r : Q ⟶ P) :
    A.pull c r ≫ (singletonIso (c.pull r)).hom = (singletonIso c).hom ≫ OperadAction.stepMap X c r
  sq {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P}
    (m : OperationFamily u c) :
    (A.action m).CommSquare (OperadAction.action strong m) (fun i => (singletonIso (u i)).hom) (singletonIso c).hom

attribute [reassoc] AlgebraIdentification.step

namespace AlgebraIdentification

variable (r : AlgebraIdentification A X)

def read (b : SectionLabels X F x) (s : P ⟶ x.cell)
    (n : Operation (x.pull s).colors c) : F.obj (A.cat c) :=
  F.map (r.singletonIso c).inv (b.get (intoSingleton x s n))

def sectionComponentLabels (b : SectionLabels X F x) (i : x.Pos) : F.obj (A.cat (x.colors i)) :=
  F.map (r.singletonIso (x.colors i)).inv (b.get (projectComponent x i))

lemma hom_read (b : SectionLabels X F x) (s : P ⟶ x.cell)
    (n : Operation (x.pull s).colors c) :
    F.map (r.singletonIso c).hom (r.read b s n) = b.get (intoSingleton x s n) := by
  simp [read]

lemma singletonIso_sectionComponentLabels (b : SectionLabels X F x) (i : x.Pos) :
    F.map (r.singletonIso (x.colors i)).hom (r.sectionComponentLabels b i) = b.get (projectComponent x i) := by
  simp [sectionComponentLabels]

lemma sectionComponentLabels_bijective (x : Index T) (F : LaxLabels.{w} MarkedDG) :
    Function.Bijective (r.sectionComponentLabels (x := x) (F := F)) := by
  constructor
  · intro b b' e
    apply (slotProjections_projectComponent x).ext r.strong
    intro i
    rw [← r.singletonIso_sectionComponentLabels, e, r.singletonIso_sectionComponentLabels]
  · intro z
    obtain ⟨b, h⟩ := (slotProjections_projectComponent x).exists_get r.strong F
      (fun i => F.map (r.singletonIso _).hom (z i))
    exact ⟨b, funext fun i => F.map_injective (r.singletonIso _).hom (by rw [singletonIso_sectionComponentLabels, h])⟩

def table (x : Index T) :
    Multimap (fun i => A.cat (x.colors i)) (X.obj x) :=
  ((slotProjections_projectComponent x).pack r.strong).pre (fun _ => (r.singletonIso _).hom)

instance (x : Index T) : IsIso (r.table x).hom := by
  let e :=
    (A.tensorInputs x.colors).iso (IndexedTensor.choose _) (fun i => r.singletonIso (x.colors i))
  have : IsIso (e.hom.app Set.univ) := ⟨⟨e.inv.app Set.univ,
    congrArg (fun f => f.app Set.univ) e.hom_inv_id,
    congrArg (fun f => f.app Set.univ) e.inv_hom_id⟩⟩
  change IsIso (e.hom.app Set.univ ≫ ((slotProjections_projectComponent x).pack r.strong).hom)
  infer_instance

lemma table_eval (b : SectionLabels X F x) :
    (r.table x).eval F (r.sectionComponentLabels b) = b.value := by
  simp only [table, Multimap.pre_eval, singletonIso_sectionComponentLabels, SlotProjections.pack_eval]

lemma read_var (b : SectionLabels X F x) (s : P ⟶ x.cell) (i : x.Pos) :
    r.read b s (.var _ i) =
      F.map (A.pull (x.colors i) s) (r.sectionComponentLabels b i) := by
  apply F.map_injective (r.singletonIso ((x.colors i).pull s)).hom
  rw [r.hom_read, ← F.map_comp, r.step, F.map_comp, r.singletonIso_sectionComponentLabels]
  exact (OperadAction.step_spot b s i).symm

lemma read_useOperations (m : OperationFamily u c) (b : SectionLabels X F x) (s : P ⟶ x.cell)
    (w : ∀ i, Operation (x.pull s).colors (u i)) (h : DisjointUses w) :
    r.read b s (m.useOperations w h) = (A.action m).eval F (fun i => r.read b s (w i)) := by
  apply F.map_injective (r.singletonIso c).hom
  rw [r.hom_read, (r.sq m).eval]
  simp only [r.hom_read]
  exact (OperadAction.eval r.strong m b s w h).symm

lemma read_eq (b : SectionLabels X F x) (s : P ⟶ x.cell)
    (n : Operation (x.pull s).colors c) :
    r.read b s n = (A.partialAction n).evalLabels F
      (fun i => F.map (A.pull (x.colors i) s) (r.sectionComponentLabels b i)) := by
  rw [Algebra.partialAction_toArrow]
  conv_lhs => rw [← n.sub_var, Operation.sub, Operation.part, r.read_useOperations]
  simp only [r.read_var]

lemma go (b : SectionLabels X F x) (f : x ⟶ y) (i : y.Pos) :
    r.sectionComponentLabels (b.push f) i = (A.partialAction (Index.operations f i)).evalLabels F
      (fun j => F.map (A.pull (x.colors j) f.base.unop) (r.sectionComponentLabels b j)) := by
  rw [← r.read_eq, sectionComponentLabels, SectionLabels.push_get]
  have eq : f ≫ projectComponent y i = intoSingleton x f.base.unop (Index.operations f i) :=
    event_spot _ _ (Index.disjointUses f) i
  rw [eq]
  rfl

@[reassoc] lemma unary (t : Unary a b) :
    A.unary t ≫ (r.singletonIso b).hom = (r.singletonIso a).hom ≫ X.map t.active_toArrow := by
  rw [← OperadAction.unary r.strong]
  exact (r.sq t).unary

/-- Morphism criterion. -/
lemma map_sq (q : AlgebraIdentification B Y) (f : X ⟶ Y)
    (app : ∀ {P : Topology.Prism} (c : Color T P), A.cat c ⟶ B.cat c)
    (comm : ∀ {P : Topology.Prism} (c : Color T P),
      app c ≫ (q.singletonIso c).hom = (r.singletonIso c).hom ≫ f.app (singleton c))
    (m : OperationFamily u c) :
    (A.action m).CommSquare (B.action m) (fun i => app (u i)) (app c) := by
  apply Multimap.CommSquare.of_eval
  intro F z
  apply F.map_injective (q.singletonIso c).hom
  rw [← F.map_comp, comm, (q.sq m).eval]
  simp only [← F.map_comp, comm]
  exact ((r.sq m).comp (OperadAction.map r.strong q.strong f m)).eval ..

end AlgebraIdentification

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

variable {A : EnhancedFamily T} {X : SplitDiagram (Index T) MarkedDG}
variable {I K : Type} [Finite I] [Finite K]
variable {u : I → Color T P} {d : K → Color T P}
variable {F : LaxLabels.{w} MarkedDG}

/-- Setup for transfer. -/
structure FiberIdentification (A : EnhancedFamily T) (X : SplitDiagram (Index T) MarkedDG) where
  strong : X.Strong
  fiberIso {P : Topology.Prism} (c : Color T P) : A.cat c ≅ X.obj (singleton c)
  step {P Q : Topology.Prism} (c : Color T P) (r : Q ⟶ P) :
    A.pull c r ≫ (fiberIso (c.pull r)).hom = (fiberIso c).hom ≫ OperadAction.stepMap X c r

namespace FiberIdentification

variable (b : FiberIdentification A X)

def inducedAction (m : OperationFamily u c) : Multimap (fun i => A.cat (u i)) (A.cat c) :=
  ((OperadAction.action b.strong m).pre (fun i => (b.fiberIso (u i)).hom)).post (b.fiberIso c).inv

lemma sq (m : OperationFamily u c) :
    (b.inducedAction m).CommSquare (OperadAction.action b.strong m)
      (fun i => (b.fiberIso (u i)).hom) (b.fiberIso c).hom := by
  apply Multimap.CommSquare.of_eval
  intros
  simp [inducedAction, Multimap.post_eval, Multimap.pre_eval]

def Fits : Prop :=
  ∀ {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P}
    (m : OperationFamily u c) (x : ∀ i, ObjectFamily (u i)),
    (OperadAction.action b.strong m).obj (fun i => (b.fiberIso (u i)).hom.obj (x i)) =
      (b.fiberIso c).hom.obj (m.evaluate x)

lemma inducedAction_pull (m : OperationFamily u c) (r : Q ⟶ P) :
    (b.inducedAction m).CommSquare (b.inducedAction (m.pull r)) (fun i => A.pull (u i) r)
      (A.pull c r) := by
  apply Multimap.CommSquare.of_eval
  intro F z
  apply F.map_injective (b.fiberIso (c.pull r)).hom
  rw [← F.map_comp, b.step, (b.sq _).eval]
  simp only [← F.map_comp, b.step]
  exact ((b.sq m).comp (OperadAction.pull b.strong m r)).eval ..

def toAlgebra (h : b.Fits) : SpatialAlgebra.Algebra T where
  toEnhancedFamily := A
  action := b.inducedAction
  action_obj {P I _ u c} m x := by
    apply MarkedDG.objectLabels.map_injective (b.fiberIso c).hom
    exact ((b.sq m).eval MarkedDG.objectLabels x).trans (h m x)
  action_unit u i := by
    apply Multimap.ext_eval
    intro F z
    apply F.map_injective (b.fiberIso (u i)).hom
    rw [(b.sq _).eval, OperadAction.action_unit, Multimap.var_eval, Multimap.var_eval]
  action_subst {P I K _ _ u c L _ r} m d hr w := by
    apply Multimap.ext_eval
    intro F z
    apply F.map_injective (b.fiberIso c).hom
    rw [(b.sq _).eval, OperadAction.action_subst, Multimap.subst_eval,
      Multimap.subst_eval, (b.sq _).eval]
    simp only [Multimap.CommSquare.eval (b.sq _)]
  action_pull := b.inducedAction_pull

def algebraIdentification (h : b.Fits) : AlgebraIdentification (b.toAlgebra h) X where
  strong := b.strong
  singletonIso := b.fiberIso
  step := b.step
  sq := b.sq

end FiberIdentification

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open Index
attribute [local instance] DGCat.relativeDK

variable {F G : SpatialAlgebra.Diagram T} {I : Type} [Finite I] {u : I → Color T P}
  {x y : Index T}

def namedDiagram (F : SpatialAlgebra.Diagram T) : SplitDiagram (Index T) MarkedDG :=
  (SplitDiagram.post _ MarkedDG.Q).obj (labelledDiagram F)

def reflectMap (f : F ⟶ G) : namedDiagram F ⟶ namedDiagram G :=
  (SplitDiagram.post _ MarkedDG.Q).map (labelledDiagramMap f)

lemma reflect_split (F : SpatialAlgebra.Diagram T) {z : Index T} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) :
    (namedDiagram F).split c = MarkedDG.strict ((labelledDiagram F).split c) :=
  comp_id _

def globalDiagramReflect (F : SpatialAlgebra.Diagram T) (n : ObjectTuple x) :
    SectionLabels (namedDiagram F) MarkedDG.objectLabels x where
  get f := actOnObjects f n
  active := by intros; rfl
  unit := by intros; rfl
  split := by intros; rfl

def singletonIso (F : SpatialAlgebra.Diagram T) (c : Color T P) :
    (enhancedFamily F).cat c ≅ (namedDiagram F).obj (singleton c) :=
  asIso (MarkedDG.Q.map (enterFiber F c))

@[reassoc] lemma singletonIso_map (f : F ⟶ G) (c : Color T P) :
    MarkedDG.strict (fiberMap f c) ≫ (singletonIso G c).hom =
      (singletonIso F c).hom ≫ (reflectMap f).app (singleton c) :=
  (MarkedDG.strict_comp (fiberMap f c) (enterFiber G c)).symm.trans
    (MarkedDG.strict_comp (enterFiber F c) ((labelledDiagramMap f).app (singleton c)))

namespace IsLocal
variable (s : IsLocal F)

lemma strong (s : IsLocal F) : (namedDiagram F).Strong := by
  intro x y z p q c
  rw [reflect_split]
  exact ((MarkedDG.dk_strict _).mpr (s.labelledDiagram.segal c)).qff.isIso (actOnObjects_split c)

private def fiberIdentification (s : IsLocal F) :
    FiberIdentification (enhancedFamily F) (namedDiagram F) where
  strong := s.strong
  fiberIso := singletonIso F
  step c r :=
    (MarkedDG.strict_comp (SpatialAlgebra.fiberPull _ c r) (enterFiber _ _)).symm.trans
      (MarkedDG.strict_comp (enterFiber F c) ((SpatialAlgebra.labelledDiagram F).map ((singleton c).active_step r)))

lemma operadAction_obj (m : OperationFamily u c) (z : ∀ i, ObjectFamily (u i)) :
    (OperadAction.action s.strong m).obj (fun i => (z i).singleton) = (m.evaluate z).singleton := by
  let x := origin T
  let b := globalDiagramReflect F (x := x) (fun i => Fin.elim0 i)
  let r := Topology.Prism.const P (Topology.Prism.point Topology.Prism.unit)
  exact OperadAction.eval s.strong m b r (fun i => .null _ (z i)) (fun _ _ _ h => h.elim)

private lemma fits : s.fiberIdentification.Fits := fun m x => s.operadAction_obj m x

def algebra (s : IsLocal F) : SpatialAlgebra.Algebra T :=
  s.fiberIdentification.toAlgebra s.fits

def algebraIdentification (s : IsLocal F) : AlgebraIdentification s.algebra (namedDiagram F) :=
  s.fiberIdentification.algebraIdentification s.fits

lemma action_sq (m : OperationFamily u c) :
    (s.algebra.action m).CommSquare (OperadAction.action s.strong m)
      (fun i => (singletonIso F (u i)).hom) (singletonIso F c).hom :=
  s.algebraIdentification.sq m

lemma unary (t : Unary a b) : s.algebra.unary t = MarkedDG.strict (fiberUnary F t) := by
  rw [← cancel_mono (singletonIso F b).hom]
  exact (s.algebraIdentification.unary t).trans
    ((MarkedDG.strict_comp (enterFiber F a) ((SpatialAlgebra.labelledDiagram F).map t.active_toArrow)).symm.trans
      (MarkedDG.strict_comp (fiberUnary F t) (enterFiber F b)))

def algebraMap (s : IsLocal F) (t : IsLocal G) (f : F ⟶ G) :
    s.algebra ⟶ t.algebra where
  toHom := (fibers T).map f
  action_sq m := s.algebraIdentification.map_sq t.algebraIdentification (reflectMap f)
    (fun c => MarkedDG.strict (fiberMap f c)) (singletonIso_map f) m

end IsLocal

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

variable {h' : PhaseMode} {V : Signatures h'} {S : Decorations V}
variable {I : Type} [Finite I] {u : I → Color T P}
variable {F : SpatialAlgebra.Diagram T} {G : SpatialAlgebra.Diagram S}

open Index

namespace SyntaxMap

variable (e : SyntaxMap T S)

abbrev recolor (c : Color T P) : Color S P :=
  e.send (Opposite.op P) c

/-- `OperationFamily` map compatible with `SyntaxMap` on indexes. -/
structure Action where
  operationFamily {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P} :
    OperationFamily u c → OperationFamily (fun i => e.recolor (u i)) (e.recolor c)
  spot (x : Index T) (i : x.Pos) :
    e.totalMap.map (projectComponent x i) = projectComponent (e.totalMap.obj x) i
  arrow (x : Index T) {I : Type} [Finite I] {c : Color T x.cell}
    (r : I ≃ x.Pos) (m : OperationFamily (fun i => x.colors (r i)) c) :
    e.totalMap.map (operationArrow x r m) = operationArrow (e.totalMap.obj x) r (operationFamily m)

namespace Action

variable {e} (a : Action e)

abbrev marks (e : SyntaxMap T S) := e.strictOnSlots.preservesSlots.toPreservesCuts

lemma operadAction {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    {Y : SplitDiagram (Index S) C} (s : Y.Strong) (m : OperationFamily u c) :
    OperadAction.action (s.pull (marks e)) m =
      OperadAction.action s (a.operationFamily m) := by
  induction u using OperadAction.enumerate with
  | step d r =>
    let x := atCell d
    apply Multimap.ext_eval
    intro F z
    obtain ⟨b, h⟩ := (slotProjections_reindex (e.totalMap.obj x) r).exists_get s F z
    have hb (i : I) :
        (b.restrict (x := x) (marks e)).get (projectComponent x (r i)) = z i := by
      rw [SectionLabels.restrict_get, a.spot]
      exact h i
    calc
      _ = (b.restrict (marks e)).get (operationArrow x r m) := by
        rw [← funext hb]; exact OperadAction.spot_eval _ x r r.injective m _
      _ = b.get (operationArrow (e.totalMap.obj x) r (a.operationFamily m)) := by rw [SectionLabels.restrict_get, a.arrow]
      _ = _ := by
        rw [← funext h]
        exact (OperadAction.spot_eval _ _ r r.injective (a.operationFamily m) b).symm

private def post (f : labelledDiagram F ⟶ (marks e).pullObj (labelledDiagram G)) :
    namedDiagram F ⟶ (marks e).pullObj (namedDiagram G) :=
  (SplitDiagram.post _ MarkedDG.Q).map f

open OAI.CategoryTheory.DG.MarkedDG (strict)

lemma reflect_sq (s : IsLocal F) (t : IsLocal G)
    (f : labelledDiagram F ⟶ (marks e).pullObj (labelledDiagram G))
    (m : OperationFamily u c) :
    (OperadAction.action s.strong m).CommSquare (OperadAction.action t.strong (a.operationFamily m))
      (fun i => strict (f.app (singleton (u i)))) (strict (f.app (singleton c))) := by
  erw [← a.operadAction t.strong m]
  exact OperadAction.map s.strong (t.strong.pull _) (Action.post f) m

lemma sq (s : IsLocal F) (t : IsLocal G)
    (f : labelledDiagram F ⟶ (marks e).pullObj (labelledDiagram G))
    (h : ∀ {P : Topology.Prism} (c : Color T P),
      (fiber F c).toCategory ⟶ (fiber G (e.recolor c)).toCategory)
    (comm : ∀ {P : Topology.Prism} (c : Color T P),
      h c ≫ enterFiber G (e.recolor c) =
        enterFiber F c ≫ f.app (singleton c))
    (m : OperationFamily u c) :
    (s.algebra.action m).CommSquare (t.algebra.action (a.operationFamily m))
      (fun i => strict (h (u i))) (strict (h c)) := by
  have fac {P : Topology.Prism} (c : Color T P) :
      strict (h c) ≫ (singletonIso G (e.recolor c)).hom =
        (singletonIso F c).hom ≫ strict (f.app (singleton c)) :=
    (MarkedDG.strict_comp (h c) (enterFiber G _)).symm.trans
      ((congrArg strict (comm c)).trans (MarkedDG.strict_comp ..))
  apply Multimap.CommSquare.of_eval
  intro χ z
  apply χ.map_injective (singletonIso G (e.recolor c)).hom
  rw [← χ.map_comp, fac, (t.action_sq (a.operationFamily m)).eval]
  simp only [← χ.map_comp, fac]
  exact ((s.action_sq m).comp (a.reflect_sq s t f m)).eval ..

end Action
end SyntaxMap

end

end OAI.Geometry.Skein.SpatialAlgebra
