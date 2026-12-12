import OAI.CategoryTheory.DG.MoritaMultimap
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraOfDiagram
import OAI.Geometry.Skein.SpatialAlgebra.BinaryAction

/-!
The algebra action descends to actual configurations and commutes with changes of decoration and
phase forgetting.
-/

/-! Naturality for changes of decorations and erasure. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

variable {I K : Type} [Finite I] {u : I → Color T P}
open Index

lemma OperationFamily.operation_via_total (d : K → Color T P) (r : I → K)
    (hr : Function.Injective r)
    (m : OperationFamily (fun i => d (r i)) c) :
    m.operation d r hr = m.total.sub _ ((disjointUses_var d).pre hr) :=
  (OperationFamily.operation_sub (fun i => d (r i)) id Function.injective_id m
      (fun i => Operation.var d (r i)) ((disjointUses_var d).pre hr)).symm

namespace ForgetfulDomain

variable (s : ForgetfulDomain U)

lemma operation_operation (d : K → Color T P) (r : I → K) (hr : Function.Injective r)
    (m : OperationFamily (fun i => d (r i)) c) :
    s.operation (m.operation d r hr) = (s.operationFamily m).operation (s.color ∘ d) r hr := by
  rw [OperationFamily.operation_via_total, OperationFamily.operation_via_total, s.sub, s.total]
  simp only [s.var]
  rfl

def action (T : Decorations U) : SyntaxMap.Action (s.syntaxMap T) where
  operationFamily m := s.operationFamily m
  spot := s.map_projectComponent
  arrow x _ _ _ r m :=
    Index.ext rfl (fun _ => s.operation_operation x.colors r r.injective m)

end ForgetfulDomain

namespace ForgetPhase

variable {F : GlobalDiagram h} {G : GlobalDiagram .bare} (e : ForgetPhase F G)
variable (s : IsLocal F) (t : IsLocal G) {u : I → Color (allSignatures h) P}
  {c : Color (allSignatures h) P}

lemma action_sq (m : OperationFamily u c) :
    (s.algebra.action m).CommSquare (t.algebra.action ((ForgetfulDomain.all _).operationFamily m))
      (fun i => MarkedDG.strict (e.fiberArrow (u i))) (MarkedDG.strict (e.fiberArrow c)) :=
  ((ForgetfulDomain.all _).action (allSignatures h)).sq s t e.globalDiagramDim
    (fun _ => e.fiberArrow _) (fun _ => e.fiberArrow_enter _) m

end ForgetPhase

namespace DecorationMap
variable {T' : Decorations U} (s : DecorationMap T T')

lemma operation_operation (d : K → Color T P) (r : I → K) (hr : Function.Injective r)
    (m : OperationFamily (fun i => d (r i)) c) :
    s.operation (m.operation d r hr) = (s.operationFamily m).operation (s.color ∘ d) r hr := by
  rw [OperationFamily.operation_via_total, OperationFamily.operation_via_total, s.sub, s.total]
  simp only [s.var]
  rfl

def action : SyntaxMap.Action s.syntaxMap where
  operationFamily m := s.operationFamily m
  spot := s.map_projectComponent
  arrow x _ _ _ r m :=
    Index.ext rfl (fun _ => s.operation_operation x.colors r r.injective m)

variable (G : SpatialAlgebra.Diagram T')

def send_restrictDiagram :
    labelledDiagram (s.restrictDiagram.obj G) ⟶ s.restrictDiagram.obj (labelledDiagram G) :=
  s.shiftLabels.send (G := G) s.tight.toPreservesCuts (𝟙 _)

lemma fiberMap_enter (c : Color T P) :
    s.fiberMap G c ≫ enterFiber G (s.color c) =
      enterFiber (s.restrictDiagram.obj G) c ≫ (s.send_restrictDiagram G).app (singleton c) := by
  rfl

lemma fiberMap_action (t : IsLocal G) (m : OperationFamily u c) :
    ((s.isLocal_restrictDiagram G t).algebra.action m).CommSquare
      (t.algebra.action (s.operationFamily m))
      (fun i => MarkedDG.strict (s.fiberMap G (u i))) (MarkedDG.strict (s.fiberMap G c)) :=
  s.action.sq (s.isLocal_restrictDiagram G t) t (s.send_restrictDiagram G)
    (fun c => s.fiberMap G c) (s.fiberMap_enter G) m

lemma fiberMap_partialAction (t : IsLocal G) (n : Operation u c) :
    ((s.isLocal_restrictDiagram G t).algebra.partialAction n).CommSquare
      (t.algebra.partialAction (s.operation n))
      (fun i => MarkedDG.strict (s.fiberMap G (u i))) (MarkedDG.strict (s.fiberMap G c)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F x
  rw [Algebra.partialAction_toArrow, Algebra.partialAction_toArrow]
  exact (s.fiberMap_action G t n.operationFamily).eval F _

end DecorationMap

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

open BinaryArrow Index

variable {d : Bool → Color T P}

lemma BinaryArrow.chord_eq (m : OperationFamily d c) :
    binaryOp m = m.useOperations (inputVar d) (BinaryArrow.disjointUses d) :=
  m.operation_sub _ id Function.injective_id _ (BinaryArrow.disjointUses d)

namespace OperadAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : SplitDiagram (Index T) C} {F : LaxLabels.{w} C}

lemma binaryAction_eval (s : X.Strong) (m : OperationFamily d c)
    (b : SectionLabels X F (binaryArrow d)) :
    F.map (action s m).binary (F.pair (b.get (lhs d)) (b.get (rhs d))) =
      b.get (BinaryArrow.arrow m) := by
  let u := fun i => b.get (intoSingleton (binaryArrow d) (𝟙 P) (inputVar d i))
  have hu : Multimap.binaryFamily (B := fun i => F.obj (X.obj (singleton (d i))))
      (b.get (lhs d)) (b.get (rhs d)) = u := by
    funext i
    cases i <;> rfl
  rw [Multimap.binary_eval, hu, BinaryArrow.arrow, BinaryArrow.chord_eq]
  exact eval s m b _ _ _

@[reassoc] lemma split_binaryAction (s : X.Strong) (m : OperationFamily d c) :
    X.split (cuts d) ≫ (action s m).binary = X.map (BinaryArrow.active m) := by
  apply s.hom_ext
  intro F b
  rw [b.active_value, F.map_comp, SectionLabels.value, b.split, id_comp, id_comp, binaryAction_eval]

end OperadAction

namespace IsLocal

variable {F : SpatialAlgebra.Diagram T} (s : IsLocal F)

lemma reflect_binary (m : OperationFamily d c) :
    (OperadAction.action s.strong m).binary = s.labeledPair m := by
  have := s.strong (cuts d)
  rw [← cancel_epi ((namedDiagram F).split (cuts d)), OperadAction.split_binaryAction,
      reflect_split]
  exact (s.labeledPair_pre m).symm

lemma binaryAction (m : OperationFamily d c) : s.algebra.binaryAction m = s.fiberPair m := by
  rw [← cancel_mono (singletonIso F c).hom]
  refine (s.action_sq m).binary.trans ?_
  rw [s.reflect_binary m]
  exact (s.fiberPair_enter m).symm

end IsLocal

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
open MonoidalCategory

def restrictionAction (T : Decorations U) : SyntaxMap.Action (present T) where
  operationFamily m := m.out
  spot _ _ := rfl
  arrow _ _ _ _ _ _ := rfl

namespace IsLocal
variable {F : GlobalDiagram h} (s : IsLocal F)
variable {ι : Type} [Finite ι] {u : ι → Color T P} {c : Color T P}

open OAI.CategoryTheory.DG.MarkedDG (strict)

lemma restrictFiber_action (m : OperationFamily u c) :
    ((s.restrictSignatures T).algebra.action m).CommSquare
      (s.algebra.action m.out)
      (fun i => strict (restrictFiber F (u i))) (strict (restrictFiber F c)) :=
  (restrictionAction T).sq (s.restrictSignatures T) s (restrictLabels F T)
    (restrictFiber F) (restrictFiber_enter F) m

lemma restrictFiber_partialAction (n : Operation u c) :
    ((s.restrictSignatures T).algebra.partialAction n).CommSquare
      (s.algebra.partialAction n.out)
      (fun i => strict (restrictFiber F (u i))) (strict (restrictFiber F c)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro χ x
  rw [Algebra.partialAction_toArrow, Algebra.partialAction_toArrow]
  exact (s.restrictFiber_action n.operationFamily).eval χ _

end IsLocal

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG

variable {h : PhaseMode} {F : GlobalDiagram h} {I : Type} [Finite I]
variable {L N : Manifold.Collars.CollaredPiece 2} {M : I → Manifold.Collars.CollaredPiece 2}
variable {b : ∀ i, Background h (M i)} {c : Background h N}

open scoped OAI.CategoryTheory.DG.Multimap
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_id)

abbrev includeVertex (F : GlobalDiagram h) (c : Background h N) :
    (actual F c).indexed ⟶ (fiber F (vertex c)).indexed :=
  strict (toVertexFiber F c)

local instance includeVertex_isIso : IsIso (includeVertex F c) :=
  inferInstanceAs (IsIso (MarkedDG.Q.map (toVertexFiber F c)))

namespace IsLocal
variable (s : IsLocal F)

def extendedAction (p : Insertion b c) :
    Multimap (fun i => (actual F (b i)).indexed) (actual F c).indexed :=
  ((s.algebra.action (constantFamilyOperationFamily Topology.Prism.unit p)).pre
      (fun i => includeVertex F (b i))).post
    (inv (includeVertex F c))

lemma extendedAction_sq (p : Insertion b c) :
    (s.extendedAction p).CommSquare (s.algebra.action
        (constantFamilyOperationFamily Topology.Prism.unit p))
      (fun i => includeVertex F (b i)) (includeVertex F c) := by
  apply Multimap.CommSquare.of_eval
  intros
  rw [extendedAction, Multimap.post_eval, Multimap.pre_eval, ← LaxLabels.map_comp, IsIso.inv_hom_id,
      LaxLabels.map_id]

lemma extendedAction_obj (p : Insertion b c) (x : ∀ i, DecoratedTangle (b i)) :
    (s.extendedAction p).obj x = p.insert x :=
  (ofObject_bijective _).1
    (((s.extendedAction_sq p).eval MarkedDG.objectLabels x).trans (s.algebra.action_obj _
          (fun i => ofObject (x i))))

lemma extendedAction_unary {d : Background h L} (p : PhasedTangle.Unary d c) :
    (s.extendedAction p).unary = strict (push F p) := by
  rw [← cancel_mono (includeVertex F c), (s.extendedAction_sq p).unary]
  erw [includeVertex, includeVertex, ← strict_comp, push_enter, strict_comp, ← s.unary]
  rfl

lemma extendedAction_binary {T : Bool → Manifold.Collars.CollaredPiece 2}
    {u : ∀ i, Background h (T i)} (p : Insertion u c) :
    (s.extendedAction p).binary = s.pair p := by
  rw [← cancel_mono (includeVertex F c), (s.extendedAction_sq p).binary,
    s.pair_enter, ← s.binaryAction]
  rfl

lemma extendedAction_unit [Subsingleton I] (b : ∀ i, Background h (M i)) (i : I) :
    s.extendedAction (.unit b i) = .var _ i := by
  apply Multimap.ext_eval
  intro X x
  apply X.map_injective (includeVertex F (b i))
  rw [(s.extendedAction_sq _).eval]
  erw [show constantFamilyOperationFamily Topology.Prism.unit (.unit b i) =
      OperationFamily.unit _ i from rfl, s.algebra.action_unit]
  rw [Multimap.var_eval, Multimap.var_eval]

lemma extendedAction_subst {K : Type} [Finite K] {T : K → Manifold.Collars.CollaredPiece 2}
    {J : I → Type} [∀ i, Finite (J i)] {r : ∀ i, J i → K}
    (p : Insertion b c) (u : ∀ k, Background h (T k)) (hr : InputPartition r)
    (q : ∀ i, Insertion (fun j => u (r i j)) (b i)) :
    s.extendedAction (p.subst u hr q) =
      (s.extendedAction p).subst r (fun i => s.extendedAction (q i)) hr := by
  apply Multimap.ext_eval
  intro X x
  apply X.map_injective (includeVertex F c)
  rw [(s.extendedAction_sq _).eval, Multimap.subst_eval, (s.extendedAction_sq p).eval]
  have step :
      constantFamilyOperationFamily Topology.Prism.unit (p.subst u hr q) =
        (constantFamilyOperationFamily Topology.Prism.unit p).subst (fun k => vertex (u k)) hr
          (fun i => constantFamilyOperationFamily Topology.Prism.unit (q i)) := rfl
  erw [step, s.algebra.action_subst, Multimap.subst_eval]
  simp_rw [(s.extendedAction_sq _).eval]

end IsLocal
namespace ForgetPhase
variable {G : GlobalDiagram .bare}

private lemma includeVertex_forgetPhase (e : ForgetPhase F G) (c : Background h N) :
    strict (e.forgetPhase c) ≫ includeVertex G c.forget =
      includeVertex F c ≫ strict (e.fiberArrow (vertex c)) :=
  (strict_comp ..).symm.trans (strict_comp (toVertexFiber F c) (e.fiberArrow (vertex c)))

lemma extendedAction_sq (e : ForgetPhase F G) (s : IsLocal F) (t : IsLocal G) (p : Insertion b c) :
    (s.extendedAction p).CommSquare (t.extendedAction p.forget)
      (fun i => strict (e.forgetPhase (b i))) (strict (e.forgetPhase c)) := by
  apply Multimap.CommSquare.of_eval
  intro X x
  apply X.map_injective (includeVertex G c.forget)
  rw [← X.map_comp, e.includeVertex_forgetPhase, X.map_comp, (s.extendedAction_sq _).eval,
    (e.action_sq s t _).eval, (t.extendedAction_sq _).eval]
  have w (i : I) :=
    congrArg (fun a => X.map a (x i)) (e.includeVertex_forgetPhase (b i))
  simp only [X.map_comp] at w
  simp_rw [w]
  rfl

end ForgetPhase

namespace IsLocal

variable (s : IsLocal F) {P : Topology.Prism}

private lemma includeVertex_sample (a : Color (allSignatures h) P) (p : P) :
    strict (SpatialAlgebra.sample F a p) ≫ includeVertex F (a.signature p) =
      s.algebra.pull a (Topology.Prism.const Topology.Prism.unit p) :=
  (strict_comp ..).symm

lemma sample_sq {u : I → Color (allSignatures h) P} {a : Color (allSignatures h) P}
    (m : OperationFamily u a) (p : P) :
    (s.algebra.action m).CommSquare (s.extendedAction (m.op p))
      (fun i => strict (SpatialAlgebra.sample F (u i) p))
        (strict (SpatialAlgebra.sample F a p)) := by
  apply Multimap.CommSquare.of_eval
  intro X x
  apply X.map_injective (includeVertex F (a.signature p))
  rw [← X.map_comp, s.includeVertex_sample, (s.algebra.action_pull _ _).eval,
      (s.extendedAction_sq _).eval]
  simp only [← X.map_comp, s.includeVertex_sample]
  rfl

include s in
lemma constantFamily_sample_arrowEquivalence (c : Background h N) (p q : P) :
    MarkedDG.EquivalentArrows (strict (SpatialAlgebra.sample F (constantFamily P c) p))
      (strict (SpatialAlgebra.sample F (constantFamily P c) q)) := by
  apply ((MarkedDG.dk_strict _).mpr (s.extendConstant c P)).morita.cancel
  apply MarkedDG.EquivalentArrows.of_eq
  exact (strict_comp ..).symm.trans
    ((congrArg strict ((extendConstant_sample F c p).trans (extendConstant_sample F c q).symm)).trans
      (strict_comp (SpatialAlgebra.extendConstant F c P) (SpatialAlgebra.sample F _ q)))

lemma extendedAction_constantFamily
    (m : OperationFamily (fun i => constantFamily P (b i)) (constantFamily P c))
    (p q : P) :
    (s.extendedAction (m.op p)).EquivalentArrows (s.extendedAction (m.op q)) :=
  (Multimap.CommutesUpToIso.of_commSquare (s.sample_sq m p)).unique
    ((Multimap.CommutesUpToIso.of_commSquare (s.sample_sq m q)).congr
      (fun _ => s.constantFamily_sample_arrowEquivalence _ q p) (s.constantFamily_sample_arrowEquivalence _ q p))
    (fun _ => ((MarkedDG.dk_strict _).mpr (s.sample _ p)).morita)

private lemma edge :
    Reparam (FramedFamily.vec ℝ) FramedFamily.R (id : unitInterval → unitInterval) :=
  SmoothChangeOn.reparam (show SmoothChangeOn (FramedFamily.vec ℝ) FramedFamily.R unitInterval
      unitInterval id from
    ⟨Set.mapsTo_id _, fun x _ => (FramedFamily.smoothAt_id (A := FramedFamily.R) (x := x)).smoothGermWithin⟩)

lemma extendedAction_path (p : unitInterval → Insertion b c)
    (hp : InsertionFamily FramedFamily.R (s := unitInterval) p) :
    (s.extendedAction (p 0)).EquivalentArrows (s.extendedAction (p 1)) :=
  s.extendedAction_constantFamily (P := Topology.Prism.interval) (plainOperationFamily p
      (hp.reparam edge).plot) 0 1

include s in
lemma actual_like (a : unitInterval → DecoratedTangle c) (ha : DecoratedTangleFamily FramedFamily.R
      (s := unitInterval) a) :
    (actual F c).bundled.Isomorphic (a 0) (a 1) :=
  (s.constantFamily_sample_arrowEquivalence c (P := Topology.Prism.interval) 0 1).obj_iso
    ⟨a, (ha.reparam edge).plot⟩

end IsLocal

namespace CoverGeneratedLocal

variable {P : Topology.Prism} {u : I → Color (allSignatures h) P} {a : Color (allSignatures h) P}

private lemma transfer {X X' : I → MarkedDG} {Y Y' : MarkedDG}
    {q : Multimap X Y} {r : Multimap X' Y'} {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'}
    (e : q.CommSquare r f g) [∀ i, IsIso (f i)] [IsIso g]
    (d : MarkedDG.DKEquivalence r.hom) : MarkedDG.DKEquivalence q.hom :=
  (MarkedDG.dk_of_iso g).of_comp_left (show MarkedDG.DKEquivalence (q.post g).hom from by
    rw [e]; exact (Multimap.dk_tensorMap (fun _ => MarkedDG.dk_of_iso _)).comp d)

private lemma event_covers (x : Index (allSignatures h)) (e : I ≃ x.Pos)
    {c : Color (allSignatures h) x.cell} (m : OperationFamily (fun i => x.colors (e i)) c)
    (p : x.cell)
    (occ : ∀ i, Nonempty (DecoratedTangle ((x.colors (e i)).signature p)))
    (cover : ∀ z, ∃ i, z ∈ Set.range ((m.op p).placements i).f) :
    Covers (operationArrow x e m) p where
  occupied i := by obtain ⟨j,rfl⟩ := e.surjective i; exact occ j
  total _ z := by
    obtain ⟨i, hz⟩ := cover z
    refine ⟨⟨e i, ⟨i, rfl⟩⟩, ?_⟩
    have eqn := m.leg_operation x.colors e e.injective p i
    exact (congrArg
      (fun l : Leg (allSignatures _) (x.colors (e i)).i c.i => z ∈ Set.range l.embedding.f) eqn).mpr hz

lemma algebra_dk (g : CoverGeneratedLocal F) (s : IsLocal F) (m : OperationFamily u a) (p : P)
    (occ : ∀ i, Nonempty (DecoratedTangle ((u i).signature p)))
    (cover : ∀ z, ∃ i, z ∈ Set.range ((m.op p).placements i).f) :
    MarkedDG.DKEquivalence (s.algebra.action m).hom := by
  induction u using OperadAction.enumerate with
  | step d e =>
    apply transfer (s.action_sq m)
    rw [OperadAction.pack s.strong (Index.atCell d) e m]
    apply MarkedDG.DKEquivalence.comp (MarkedDG.dk_of_iso _)
    exact (MarkedDG.dk_strict _).mpr
      (g.labelledDiagram s (active_operationArrow _ _ _) (event_covers (Index.atCell d) e m p occ cover))

lemma extendedAction_dk (g : CoverGeneratedLocal F) (s : IsLocal F) (p : Insertion b c)
    (occ : ∀ i, Nonempty (DecoratedTangle (b i)))
    (cover : ∀ z, ∃ i, z ∈ Set.range (p.placements i).f) :
    MarkedDG.DKEquivalence (s.extendedAction p).hom :=
  transfer (s.extendedAction_sq p) (g.algebra_dk s _ Topology.Prism.unit.point occ cover)

lemma extendedAction_ff (g : CoverGeneratedLocal F) (s : IsLocal F) (p : Insertion b c)
    (cover : ∀ z, ∃ i, z ∈ Set.range (p.placements i).f) :
    MarkedDG.QuasiFullyFaithful (s.extendedAction p).hom := by
  intro x y
  obtain ⟨t, _⟩ := Multimap.tensorObject_bijective.2 x
  exact (g.extendedAction_dk s p (fun i => ⟨t i⟩) cover).qff x y

end CoverGeneratedLocal

end Geometry.Skein.SpatialAlgebra
namespace CategoryTheory.DG.MarkedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y : MarkedDG}

/-- Scalar endomorphisms on cohomology. -/
def HasScalarEnd (X : MarkedDG) (x : X.Obj) : Prop :=
  Function.Bijective (fun c : ℂ => c • X.dg.one x)

lemma HasScalarEnd.map {x : X.Obj} (h : HasScalarEnd X x) {f : X ⟶ Y} (hf : QuasiFullyFaithful f) :
    HasScalarEnd Y (f.obj x) := by
  unfold HasScalarEnd at *
  have eq : (fun c : ℂ => c • Y.dg.one (f.obj x)) =
      f.map ∘ (fun c => c • X.dg.one x) := by
    funext c
    dsimp only [Function.comp_apply]
    rw [map_smul, f.map_one]
  rw [eq]
  exact (hf x x).comp h

lemma HasScalarEnd.unit : HasScalarEnd (𝟙_ MarkedDG) () := by
  change Function.Bijective (fun c : ℂ => c • Morita.scalarAlgebra.one ())
  constructor
  · intro a b e
    dsimp only at e
    rw [Morita.IndexedCategory.one, ← Cochain.cl_smul, ← Cochain.cl_smul] at e
    obtain ⟨_, h⟩ := ((Morita.scalarAlgebra.homComplex () ()).cl_eq ..).mp e
    change (0 : ℂ) = a*1 - b*1 at h
    simpa using sub_eq_zero.mp h.symm
  · intro z
    obtain ⟨x, _, rfl⟩ := (Morita.scalarAlgebra.homComplex () ()).surj z
    refine ⟨x, ?_⟩
    dsimp only
    rw [Morita.IndexedCategory.one, ← Cochain.cl_smul]
    exact Cochain.cl_congr _ (mul_one (show ℂ from x))

lemma HasScalarEnd.nullaryTensor {I : Type} [IsEmpty I] {T : I → MarkedDG}
    (x : (Multimap.tensorObj T).Obj) :
    HasScalarEnd _ x := by
  let B := (IndexedTensor.choose T).diagram
  let e : 𝟙_ MarkedDG ≅ Multimap.tensorObj T :=
    B.unit.symm ≪≫ eqToIso (congrArg B.obj (by ext i; exact isEmptyElim i))
  obtain ⟨u, rfl⟩ := (obj_bij_of_iso e.hom).2 x
  exact HasScalarEnd.unit.map (dk_of_iso e.hom).qff

end CategoryTheory.DG.MarkedDG
namespace Geometry.Skein.SpatialAlgebra
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG

lemma CoverGeneratedLocal.hasScalarEnd_of_empty {h : PhaseMode} {F : GlobalDiagram h}
    {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
    (g : CoverGeneratedLocal F) (s : IsLocal F) (a : DecoratedTangle c) (e : IsEmpty N.inside.X) :
    MarkedDG.HasScalarEnd (actual F c).indexed a := by
  let p : Insertion (fun _ : Empty => c) c := .null _ a
  rw [← show (s.extendedAction p).obj (fun _ => a) = a from s.extendedAction_obj _ _]
  rw [← Multimap.obj_hom]
  exact MarkedDG.HasScalarEnd.map (f := (s.extendedAction p).hom)
    (MarkedDG.HasScalarEnd.nullaryTensor _)
    (g.extendedAction_ff s p (fun z => (e.false z).elim))

end Geometry.Skein.SpatialAlgebra

end

end OAI
