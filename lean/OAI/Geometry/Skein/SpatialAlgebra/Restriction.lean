import OAI.Geometry.Skein.SpatialAlgebra.LocalDiagrams
import OAI.Geometry.Skein.SpatialAlgebra.PrismModel

/-!
Restriction of a spatial diagram to decorated colors recovers the single-color enhancements and
unary actions.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat
universe u v
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L R : Manifold.Collars.CollaredPiece 2}
variable {P Q : Topology.Prism}

variable {b : Background h M} {c : Background h N} {d : Background h L}
variable {ι κ : Type}

abbrev GlobalDiagram (h : PhaseMode) := SpatialAlgebra.Diagram (allSignatures h)

def constantFamily (P : Topology.Prism) (b : Background h M) : Color (allSignatures h) P where
  i := M
  signature _ := b
  allowed _ := trivial
  pp := .const b

def constantFamilyObjectFamily (P : Topology.Prism) (a : DecoratedTangle b) :
    ObjectFamily (constantFamily P b) :=
  ⟨fun _ => a, .const a⟩

def constantFamilyOperationFamily (P : Topology.Prism) [Finite ι]
    {B : ι → Manifold.Collars.CollaredPiece 2} {u : ∀ i, Background h (B i)}
    (f : Insertion u c) :
    OperationFamily (fun i => constantFamily P (u i)) (constantFamily P c) :=
  plainOperationFamily (fun _ => f) (InsertionFamily.const f).plot

abbrev vertex (b : Background h M) := constantFamily Topology.Prism.unit b

abbrev ofObject (a : DecoratedTangle b) : ObjectFamily (vertex b) :=
  constantFamilyObjectFamily Topology.Prism.unit a

lemma ofObject_bijective (b : Background h M) :
    Function.Bijective (ofObject (b := b)) := by
  let p := Topology.Prism.unit.point
  refine ⟨fun x y e => congrArg (fun n => ObjectFamily.get n p) e,
    fun n => ⟨n.get p, ObjectFamily.ext fun q => ?_⟩⟩
  rw [Topology.Prism.unit_eq q p]
  rfl

abbrev vertexUnary (f : PhasedTangle.Unary b c) : SpatialAlgebra.Unary (vertex b) (vertex c) :=
  constantFamilyOperationFamily Topology.Prism.unit f

variable (F : GlobalDiagram h)

/-- The vertex fiber reindexed by decorated tangles. -/
def actual (b : Background h M) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (DecoratedTangle b) :=
  (fiber F (vertex b)).restrict ofObject

def toVertexFiber (b : Background h M) :
    (actual F b).toCategory ⟶ (fiber F (vertex b)).toCategory :=
  inducedInclusion (A := (fiber F (vertex b)).toCategory) ofObject

instance (b : Background h M) : IsIso (toVertexFiber F b) :=
  iso_inducedInclusion (A := (fiber F (vertex b)).toCategory) _ (ofObject_bijective b)

/-- Strict unary action. -/
def push (f : PhasedTangle.Unary b c) :
    (actual F b).toCategory ⟶ (actual F c).toCategory :=
  liftToInduced (A := (fiber F (vertex c)).toCategory) ofObject
    (toVertexFiber F b ≫ fiberUnary F (vertexUnary f)) (applyUnary f) (fun _ => rfl)

@[reassoc] lemma push_enter (f : PhasedTangle.Unary b c) :
    push F f ≫ toVertexFiber F c =
      toVertexFiber F b ≫ fiberUnary F (vertexUnary f) := rfl

@[reassoc] lemma push_self (b : Background h M) :
    push F (selfOp b) = 𝟙 _ := by
  rw [← cancel_mono (toVertexFiber F b), push_enter, id_comp]
  rw [show vertexUnary (selfOp b) = Unary.id (vertex b) from rfl,
      fiberUnary_id, comp_id]

@[reassoc] lemma push_nest (f : PhasedTangle.Unary b c) (g : PhasedTangle.Unary c d) :
    push F (nest g f) = push F f ≫ push F g := by
  rw [← cancel_mono (toVertexFiber F d), push_enter, assoc, push_enter, push_enter_assoc,
    show vertexUnary (nest g f) = (vertexUnary f).seq (vertexUnary g) from rfl, fiberUnary_seq]

variable {a a' : Color (allSignatures h) P}

def sample (a : Color (allSignatures h) P) (p : P) :
    (fiber F a).toCategory ⟶ (actual F (a.signature p)).toCategory :=
  liftToInduced (A := (fiber F (vertex (a.signature p))).toCategory) ofObject
    (fiberPull F a (Topology.Prism.const Topology.Prism.unit p)) (fun n => n.get p) (fun _ => rfl)

@[reassoc] lemma sample_enter (a : Color (allSignatures h) P) (p : P) :
    sample F a p ≫ toVertexFiber F (a.signature p) =
      fiberPull F a (Topology.Prism.const Topology.Prism.unit p) := rfl

@[reassoc] lemma sample_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) (q : Q) :
    fiberPull F a r ≫ sample F (a.pull r) q = sample F a (r q) := by
  erw [← cancel_mono (toVertexFiber F (a.signature (r q))), assoc, sample_enter,
    sample_enter]
  exact (fiberPull_comp ..).symm

@[reassoc] lemma sample_push (f : SpatialAlgebra.Unary a a') (p : P) :
    sample F a p ≫ push F (f.op p) =
      fiberUnary F f ≫ sample F a' p := by
  rw [← cancel_mono (toVertexFiber F (a'.signature p)), assoc, push_enter,
    sample_enter_assoc, assoc, sample_enter]
  exact (fiberUnary_pull ..).symm

lemma IsLocal.sample {F : GlobalDiagram h} (s : IsLocal F)
    (a : Color (allSignatures h) P) (p : P) :
    DKEquivalence (sample F a p) := by
  rw [← weakEq_dk, ← WeakEq.left (WeakEq.iso (toVertexFiber F (a.signature p))), sample_enter]
  exact s.fiberPull ..

/-- Extend constantly by pullback. -/
def extendConstant (b : Background h M) (P : Topology.Prism) :
    (actual F b).toCategory ⟶ (fiber F (constantFamily P b)).toCategory :=
  toVertexFiber F b ≫ fiberPull F (vertex b) (Topology.Prism.const P Topology.Prism.unit.point)

@[reassoc] lemma extendConstant_pull (b : Background h M) (r : Q ⟶ P) :
    extendConstant F b P ≫ fiberPull F (constantFamily P b) r = extendConstant F b Q := by
  unfold extendConstant
  exact (assoc ..).trans (congrArg (_ ≫ ·)
    (fiberPull_comp F (vertex b) (Topology.Prism.const P Topology.Prism.unit.point) r).symm)

@[reassoc] lemma extendConstant_sample (b : Background h M) (p : P) :
    extendConstant F b P ≫ sample F (constantFamily P b) p = 𝟙 _ := by
  erw [← cancel_mono (toVertexFiber F b), assoc, sample_enter, extendConstant_pull, id_comp]
  unfold extendConstant
  have e : Topology.Prism.const Topology.Prism.unit Topology.Prism.unit.point = 𝟙 _ :=
    Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..
  -- Avoid dependent rewrite via comparing maps.
  let act :
      (Topology.Prism.unit ⟶ Topology.Prism.unit) → ((fiber F (vertex b)).toCategory ⟶
          (fiber F (vertex b)).toCategory) :=
    fiberPull F (vertex b)
  have w :
      fiberPull F (vertex b) (Topology.Prism.const Topology.Prism.unit Topology.Prism.unit.point) =
      fiberPull F (vertex b) (𝟙 Topology.Prism.unit) := by
    exact congrArg act e
  erw [w, fiberPull_id, comp_id]

@[reassoc] lemma push_extendConstant (f : PhasedTangle.Unary b c) (P : Topology.Prism) :
    push F f ≫ extendConstant F c P =
      extendConstant F b P ≫ fiberUnary F (constantFamilyOperationFamily P f) := by
  unfold extendConstant
  erw [push_enter_assoc, fiberUnary_pull, assoc]; rfl

lemma IsLocal.extendConstant {F : GlobalDiagram h} (s : IsLocal F) (b : Background h M)
    (P : Topology.Prism) :
    DKEquivalence (extendConstant F b P) :=
  WeakEq.comp (WeakEq.iso (toVertexFiber F b)) (s.fiberPull ..)

def dimPull (h : PhaseMode) : GlobalDiagram .bare ⥤ GlobalDiagram h :=
  (tight_dim h).toPreservesCuts.pull _

abbrev Color.dim (a : Color (allSignatures h) P) : Color (allSignatures .bare) P :=
  (ForgetfulDomain.all _).color a

abbrev ObjectFamily.dim (n : ObjectFamily a) : ObjectFamily a.dim :=
  (ForgetfulDomain.all _).objectFamily n

abbrev Unary.dim (f : SpatialAlgebra.Unary a a') : SpatialAlgebra.Unary a.dim a'.dim :=
  (ForgetfulDomain.all _).unary f

def renameDim (h : PhaseMode) : Relabelling (dim h) :=
  ⟨fun n => (ForgetfulDomain.all _).objectTuple n,
    fun f n => (ForgetfulDomain.all _).actOnObjects f n⟩

lemma dim_toArrow (f : SpatialAlgebra.Unary a a') :
    (dim h).map f.toArrow = f.dim.toArrow :=
  ForgetfulDomain.map_toArrow ..

lemma dim_step {x : Index (allSignatures h)} (p : P ⟶ x.cell) :
    (dim h).map (x.step p) = ((dim h).obj x).step p :=
  ForgetfulDomain.map_step ..

abbrev ForgetPhase (F : GlobalDiagram h) (G : GlobalDiagram .bare) :=
  (F ⟶ (dimPull h).obj G)

namespace ForgetPhase
variable {F} {G : GlobalDiagram .bare} (e : ForgetPhase F G)

def globalDiagramDim : ForgetPhase (labelledDiagram F) (labelledDiagram G) :=
  (renameDim h).send (tight_dim h).toPreservesCuts e

def diagramArrow (x : Index (allSignatures h)) :
    (labelledDiagram F).obj x ⟶ (labelledDiagram G).obj ((dim h).obj x) :=
  e.globalDiagramDim.app x

@[reassoc] lemma labelledDiagramArrow_ptr (x : Index (allSignatures h)) :
    e.diagramArrow x ≫ (labelInclusion G).app _ =
      (labelInclusion F).app x ≫ e.app x :=
  (renameDim h).sendApp_inclusion (tight_dim h).toPreservesCuts e x

@[reassoc] lemma labelledDiagramArrow_natural {x y : Index (allSignatures h)}
    {f : x ⟶ y} (hf : Active f) :
    (labelledDiagram F).map hf ≫ e.diagramArrow y =
      e.diagramArrow x ≫ (labelledDiagram G).map ((tight_dim h).active hf) :=
  e.globalDiagramDim.natural hf

def fiberArrow (a : Color (allSignatures h) P) :
    (fiber F a).toCategory ⟶ (fiber G a.dim).toCategory :=
  liftToInduced (A := (labelledDiagram G).obj (singleton a.dim)) ObjectFamily.singleton
    (enterFiber F a ≫ e.diagramArrow _) ObjectFamily.dim (fun _ => rfl)

@[reassoc] lemma fiberArrow_enter (a : Color (allSignatures h) P) :
    e.fiberArrow a ≫ enterFiber G a.dim =
      enterFiber F a ≫ e.diagramArrow _ := rfl

@[reassoc] lemma fiberArrow_unary (f : SpatialAlgebra.Unary a a') :
    fiberUnary F f ≫ e.fiberArrow a' =
      e.fiberArrow a ≫ fiberUnary G f.dim := by
  erw [← cancel_mono (enterFiber G a'.dim), assoc, assoc, fiberArrow_enter, fiberUnary_enter,
    fiberUnary_enter_assoc, fiberArrow_enter_assoc, labelledDiagramArrow_natural]
  simp only [dim_toArrow]

@[reassoc] lemma fiberArrow_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    fiberPull F a r ≫ e.fiberArrow (a.pull r) =
      e.fiberArrow a ≫ fiberPull G a.dim r := by
  erw [← cancel_mono (enterFiber G (a.pull r).dim), assoc, assoc, fiberArrow_enter, fiberPull_enter,
    fiberPull_enter_assoc, fiberArrow_enter_assoc, labelledDiagramArrow_natural]
  simp only [dim_step]

def forgetPhase (b : Background h M) :
    (actual F b).toCategory ⟶ (actual G b.forget).toCategory :=
  liftToInduced (A := (fiber G (vertex b.forget)).toCategory) ofObject
    (toVertexFiber F b ≫ e.fiberArrow (vertex b)) DecoratedTangle.forget (fun _ => rfl)

@[reassoc] lemma forgetPhase_enter (b : Background h M) :
    e.forgetPhase b ≫ toVertexFiber G b.forget =
      toVertexFiber F b ≫ e.fiberArrow (vertex b) := rfl

@[reassoc] lemma forgetPhase_push (f : PhasedTangle.Unary b c) :
    push F f ≫ e.forgetPhase c = e.forgetPhase b ≫ push G f.forget := by
  erw [← cancel_mono (toVertexFiber G c.forget), assoc, assoc,
    forgetPhase_enter, push_enter, push_enter_assoc, forgetPhase_enter_assoc, fiberArrow_unary]
  rfl

@[reassoc] lemma forgetPhase_sample (a : Color (allSignatures h) P) (p : P) :
    sample F a p ≫ e.forgetPhase (a.signature p) =
      e.fiberArrow a ≫ sample G a.dim p := by
  erw [← cancel_mono (toVertexFiber G (a.signature p).forget), assoc, assoc,
    forgetPhase_enter, sample_enter, sample_enter_assoc, fiberArrow_pull]

@[reassoc] lemma forgetPhase_extendConstant (b : Background h M) (P : Topology.Prism) :
    extendConstant F b P ≫ e.fiberArrow (constantFamily P b) =
      e.forgetPhase b ≫ extendConstant G b.forget P := by
  unfold extendConstant
  erw [forgetPhase_enter_assoc, assoc, fiberArrow_pull]
  rfl

lemma dk_labelledDiagramArrow (s : IsLocal F) (t : IsLocal G) (x : Index (allSignatures h)) :
    DKEquivalence (e.diagramArrow x) ↔ DKEquivalence (e.app x) := by
  rw [← weakEq_dk, ← WeakEq.left ((weakEq_labelInclusion G).mpr t.labelsEssSurj ((dim h).obj x)),
    labelledDiagramArrow_ptr, WeakEq.right ((weakEq_labelInclusion F).mpr s.labelsEssSurj x), weakEq_dk]

lemma dk_fiberArrow (s : IsLocal F) (t : IsLocal G) (a : Color (allSignatures h) P) :
    DKEquivalence (e.fiberArrow a) ↔ DKEquivalence (e.app (singleton a)) := by
  erw [← weakEq_dk, ← WeakEq.left (WeakEq.iso (enterFiber G a.dim)),
    fiberArrow_enter, WeakEq.right (WeakEq.iso (enterFiber F a)),
    weakEq_dk, dk_labelledDiagramArrow e s t]

lemma dk_forgetPhase (s : IsLocal F) (t : IsLocal G) (b : Background h M) :
    DKEquivalence (e.forgetPhase b) ↔ DKEquivalence (e.app (singleton (vertex b))) := by
  erw [← weakEq_dk, ← WeakEq.left (WeakEq.iso (toVertexFiber G b.forget)),
    forgetPhase_enter, WeakEq.right (WeakEq.iso (toVertexFiber F b)),
    weakEq_dk, dk_fiberArrow e s t]

end ForgetPhase

lemma Color.dim_bare (a : Color (allSignatures .bare) P) :
    a.dim = a := by
  rcases a with ⟨i, s, allow, p⟩
  have h : (fun x => (s x).forget) = s :=
    funext fun _ => Background.unphased_ext rfl
  dsimp only [Color.dim, ForgetfulDomain.color]
  congr 1

lemma dim_bare_obj (x : Index (allSignatures .bare)) :
    (dim .bare).obj x = x :=
  congrArg (fun c : x.Pos → Color (allSignatures .bare) x.cell => Index.atCell ⟨_, c⟩)
    (funext fun i => (x.colors i).dim_bare)

lemma operation_dim_dim {u : ι → Color (allSignatures h) P}
    (z : Operation (fun i => (u i).dim) a.dim) :
    (ForgetfulDomain.all _).operation z = z := by
  rcases z with ⟨s, v⟩
  exact congrArg (Operation.mk s)
    (OperationFamily.ext (fun p => Insertion.unphased_ext (fun _ => rfl) rfl) rfl)

lemma dim_dim_map {x y : Index (allSignatures h)}
    (f : (dim h).obj x ⟶ (dim h).obj y) :
    (dim .bare).map f = f :=
  Index.ext rfl fun i => operation_dim_dim
    (u := (x.pull f.base.unop).colors) (a := y.colors i)
    (Index.operations f i)

lemma dim_bare : dim .bare = 𝟭 _ := by
  refine CategoryTheory.Functor.ext dim_bare_obj ?_
  intro x y
  obtain ⟨x, rfl⟩ : ∃ x', (dim .bare).obj x' = x := ⟨_, dim_bare_obj x⟩
  obtain ⟨y, rfl⟩ : ∃ y', (dim .bare).obj y' = y := ⟨_, dim_bare_obj y⟩
  intro f
  change _ = 𝟙 _ ≫ f ≫ 𝟙 _
  exact (dim_dim_map f).trans (by simp)

lemma dimPull_bare : dimPull .bare = 𝟭 _ := by
  have aux {R : Index (allSignatures .bare) ⥤ Index (allSignatures .bare)} (s : PreservesCuts R)
      (e : R = 𝟭 _) :
      s.pull DGCat = 𝟭 _ := by cases e; rfl
  exact aux (tight_dim _).toPreservesCuts dim_bare

def forgetPhaseBare (G : GlobalDiagram .bare) : ForgetPhase G G :=
  eqToHom (show G = (dimPull .bare).obj G by rw [dimPull_bare]; rfl)

instance (G : GlobalDiagram .bare) : IsIso (forgetPhaseBare G) := by
  unfold forgetPhaseBare
  infer_instance

lemma forgetPhaseBare_app (G : GlobalDiagram .bare) (x : Index (allSignatures h)) :
    (forgetPhaseBare G).app ((dim h).obj x) = 𝟙 _ := by
  have aux {G H : GlobalDiagram .bare} (e : G = H) (y) :
      SplitDiagram.Hom.app (eqToHom e) y = eqToHom (show G.obj y = H.obj y by rw [e]) := by
    cases e;rfl
  unfold forgetPhaseBare
  erw [aux]
  rfl

lemma forgetPhaseBare_labelledDiagramArrow (G : GlobalDiagram .bare) (x : Index (allSignatures h)) :
    (forgetPhaseBare G).diagramArrow ((dim h).obj x) = 𝟙 _ := by
  refine labelInclusion_ext G (fun n => funext fun i => ObjectFamily.ext
      fun _ => DecoratedTangle.unphased_ext rfl) ?_
  erw [ForgetPhase.labelledDiagramArrow_ptr, id_comp, forgetPhaseBare_app, comp_id]
  rfl

lemma forgetPhaseBare_fiberArrow (G : GlobalDiagram .bare) (a : Color (allSignatures h) P) :
    (forgetPhaseBare G).fiberArrow a.dim = 𝟙 _ := by
  erw [← cancel_mono (enterFiber G _), ForgetPhase.fiberArrow_enter, id_comp,
    forgetPhaseBare_labelledDiagramArrow G (singleton a), comp_id]
  rfl

lemma forgetPhaseBare_forgetPhase (G : GlobalDiagram .bare) (b : Background h M) :
    (forgetPhaseBare G).forgetPhase b.forget = 𝟙 _ := by
  erw [← cancel_mono (toVertexFiber G _), ForgetPhase.forgetPhase_enter, id_comp,
    forgetPhaseBare_fiberArrow G (vertex b), comp_id]
  rfl

instance forgetPhaseBare_forgetPhase_iso (G : GlobalDiagram .bare) (b : Background .bare M) :
    IsIso ((forgetPhaseBare G).forgetPhase b) := by
  obtain ⟨b, rfl⟩ : ∃ c : Background .bare M, c.forget = b :=
    ⟨b, Background.unphased_ext rfl⟩
  erw [forgetPhaseBare_forgetPhase]
  exact IsIso.id _

section Cover
variable {x y : Index (allSignatures h)}
open Index

/-- Full cover by slots at one parameter, with actual fills possible. -/
structure Covers (f : x ⟶ y) (p : y.cell) : Prop where
  occupied (i : x.Pos) :
    Nonempty (DecoratedTangle ((x.colors i).signature (f.base.unop p)))
  total (i : y.Pos) (z : (y.colors i).chamber.inside.X) :
    ∃ j, z ∈ Set.range ((((operations f i).op p).placements j).f)

def CoverGeneratedLocal : Prop :=
  ∀ {x y : Index (allSignatures h)} {f : x ⟶ y} (hf : Active f) {p : y.cell},
    Covers f p → DKEquivalence (F.map hf)

variable {F}

lemma coverGeneratedLocal_iff {G : GlobalDiagram h} {a : F ⟶ G} (w : WeakEq a) :
    CoverGeneratedLocal F ↔ CoverGeneratedLocal G := by
  have e {x y : Index (allSignatures h)} {f : x ⟶ y} (hf : Active f) :
      DKEquivalence (F.map hf) ↔ DKEquivalence (G.map hf) := by
    rw [← weakEq_dk, ← WeakEq.left (w y), a.natural, WeakEq.right (w x), weakEq_dk]
  exact ⟨fun s _ _ _ hf _ c => (e hf).mp (s hf c),
    fun s _ _ _ hf _ c => (e hf).mpr (s hf c)⟩

lemma CoverGeneratedLocal.labelledDiagram (g : CoverGeneratedLocal F) (s : IsLocal F) :
    CoverGeneratedLocal (labelledDiagram F) :=
  (coverGeneratedLocal_iff ((weakEq_labelInclusion F).mpr s.labelsEssSurj)).mpr g

end Cover

structure PhasePair where
  globalDiagram (h : PhaseMode) : GlobalDiagram h
  isLocal (h : PhaseMode) : IsLocal (globalDiagram h)
  forgetPhase : ForgetPhase (globalDiagram .lifted) (globalDiagram .bare)

namespace PhasePair
variable (S : PhasePair)

def erasing : (h : PhaseMode) → ForgetPhase (S.globalDiagram h) (S.globalDiagram .bare)
  | .lifted => S.forgetPhase
  | .bare => forgetPhaseBare (S.globalDiagram .bare)

def Covered : Prop := ∀ h, CoverGeneratedLocal (S.globalDiagram h)

abbrev on (b : Background h M) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (DecoratedTangle b) :=
  actual (S.globalDiagram h) b

abbrev forgetPhaseBackground (b : Background h M) :
    (S.on b).toCategory ⟶ (S.on b.forget).toCategory :=
  (S.erasing h).forgetPhase b

@[reassoc] lemma forgetPhaseBackground_push (f : PhasedTangle.Unary b c) :
    push (S.globalDiagram h) f ≫ S.forgetPhaseBackground c =
      S.forgetPhaseBackground b ≫ push (S.globalDiagram .bare) f.forget :=
  ForgetPhase.forgetPhase_push ..

instance (b : Background .bare M) : IsIso (S.forgetPhaseBackground b) :=
  forgetPhaseBare_forgetPhase_iso ..

lemma forgetPhaseBackground_forget (b : Background h M) :
    S.forgetPhaseBackground b.forget = 𝟙 _ :=
  forgetPhaseBare_forgetPhase ..

end PhasePair

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Functor
open EnhancedSewing PhasedTangle
universe u v
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U}
variable {P Q : Topology.Prism}

attribute [local instance] DGCat.relativeDK
variable {a b : Color T P}
variable {ι : Type} {u : ι → Color T P}

def Operation.out (n : Operation u b) :
    Operation (fun i => (u i).out) b.out :=
  ⟨n.used, n.operationFamily.out⟩

def present (T : Decorations U) : SyntaxMap T (allSignatures h) where
  send _ := Color.out
  map _ := {
    term := Operation.out
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl }
  nat _ := rfl

def restrictSignatures (T : Decorations U) : GlobalDiagram h ⥤ SpatialAlgebra.Diagram T :=
  (present T).strictOnSlots.preservesSlots.toPreservesCuts.pull _

def outObjectTuple {x : Index T} :
    ObjectTuple x ≃ ObjectTuple ((present T).totalMap.obj x) where
  toFun n i := ObjectFamily.out (n i)
  invFun n i := ObjectFamily.out.symm (n i)
  left_inv _ := rfl
  right_inv _ := rfl

def forgetLabels (T : Decorations U) : Relabelling (present T).totalMap :=
  ⟨fun n => outObjectTuple n, fun _ _ => rfl⟩

lemma homotopical_restrictSignatures (T : Decorations U) :
    Homotopical (restrictSignatures T) :=
  (present T).strictOnSlots.preservesSlots.toPreservesCuts.homotopical_pull _

variable (F : GlobalDiagram h)

lemma mark_restrictSignatures {x : Index T} (n : ObjectTuple x) :
    mark ((restrictSignatures T).obj F) n = mark F (outObjectTuple n) :=
  mark_pull (present T).strictOnSlots.preservesSlots.toPreservesCuts (forgetLabels T) F n

lemma IsLocal.restrictSignatures {F : GlobalDiagram h} (s : IsLocal F) (T : Decorations U) :
    IsLocal ((restrictSignatures T).obj F) := by
  refine ⟨s.segal.pull (present T).strictOnSlots.preservesSlots.toPreservesCuts,
      fun x _ p => s.prismLocal ((present T).totalMap.obj x) p, fun x a => ?_⟩
  obtain ⟨n, k⟩ := s.labelsEssSurj ((present T).totalMap.obj x) a
  obtain ⟨n, rfl⟩ := outObjectTuple.surjective n
  exact ⟨n, (mark_restrictSignatures F n).symm ▸ k⟩

def restrictFiber (a : Color T P) :
    (fiber ((restrictSignatures T).obj F) a).toCategory ⟶ (fiber F a.out).toCategory :=
  fiberBridge ObjectFamily.out (𝟙 (F.obj (singleton a.out))) (fun n => mark_restrictSignatures F n.singleton)

instance (a : Color T P) : IsIso (restrictFiber F a) :=
  iso_fiberBridge _ _ _ ObjectFamily.out.bijective (IsIso.id _)

@[reassoc] lemma restrictFiber_fiberInclusion (a : Color T P) :
    restrictFiber F a ≫ fiberInclusion F a.out = fiberInclusion ((restrictSignatures T).obj F) a := by
  unfold restrictFiber
  erw [fiberBridge_fiberInclusion, comp_id]

@[reassoc] lemma restrictFiber_pull (a : Color T P) (r : Q ⟶ P) :
    fiberPull ((restrictSignatures T).obj F) a r ≫ restrictFiber F (a.pull r) =
      restrictFiber F a ≫ fiberPull F a.out r := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, restrictFiber_fiberInclusion F (a.pull r), fiberPull_fiberInclusion,
      fiberPull_fiberInclusion,
    restrictFiber_fiberInclusion_assoc]; rfl

@[reassoc] lemma restrictFiber_unary (f : SpatialAlgebra.Unary a b) :
    fiberUnary ((restrictSignatures T).obj F) f ≫ restrictFiber F b =
      restrictFiber F a ≫ fiberUnary F f.out := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, restrictFiber_fiberInclusion F b, fiberUnary_fiberInclusion, fiberUnary_fiberInclusion, restrictFiber_fiberInclusion_assoc]; rfl

@[reassoc] lemma restrictFiber_map {F G : GlobalDiagram h} (v : F ⟶ G) (a : Color T P) :
    fiberMap ((restrictSignatures T).map v) a ≫ restrictFiber G a =
      restrictFiber F a ≫ fiberMap v a.out := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, restrictFiber_fiberInclusion G a, fiberMap_fiberInclusion, fiberMap_fiberInclusion, restrictFiber_fiberInclusion_assoc]; rfl

@[reassoc] lemma DecorationMap.restrictFiber {T' : Decorations U} (r : DecorationMap T T')
    (a : Color T P) :
    r.fiberMap ((restrictSignatures T').obj F) a ≫ restrictFiber F (r.color a) =
      restrictFiber F a := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  refine Eq.trans ?_ (restrictFiber_fiberInclusion F a).symm
  exact (assoc ..).trans ((congrArg (_ ≫ ·) (restrictFiber_fiberInclusion F (r.color a))).trans
    (r.fiberMap_fiberInclusion ((restrictSignatures T').obj F) a))

def restrictLabels (T : Decorations U) :
    labelledDiagram ((restrictSignatures T).obj F) ⟶ (restrictSignatures T).obj (labelledDiagram F) :=
  (forgetLabels T).send (G := F) (present T).strictOnSlots.preservesSlots.toPreservesCuts (𝟙 _)

@[reassoc] lemma restrictFiber_enter (a : Color T P) :
    restrictFiber F a ≫ enterFiber F a.out =
      enterFiber ((restrictSignatures T).obj F) a ≫ (restrictLabels F T).app (singleton a) := by
  rfl

end

end OAI.Geometry.Skein.SpatialAlgebra
