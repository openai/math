import OAI.Geometry.Skein.DiskComposition
import OAI.Geometry.Skein.SpatialAlgebra.CohomologicalTrace
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram
import OAI.Geometry.Skein.SpatialAlgebra.Reflection

/-!
Calibration identifies the cohomological action of a spatial diagram with the cylinder model and
specifies its restriction to disks.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
variable {b : Background h M} {c : Background h N} {x y z w : DecoratedTangle b}

variable {F : GlobalDiagram h} (s : IsLocal F)

lemma IsLocal.unary_cylinderAlgebra (f : PhasedTangle.Unary b c) :
    s.cylinderAlgebra.unary f = CohomologyCat.Q.map (push F f) := rfl

lemma IsLocal.binary_cylinderAlgebra {R : Bool → Manifold.Collars.CollaredPiece 2}
    {d : ∀ i, Background h (R i)}
    (f : Insertion d c) :
    s.cylinderAlgebra.binary f = (s.pair f).cohomology :=
  CohomologyCat.slots_ext
    (fun y => (s.cylinderAlgebra.binary_slotL f y).trans (s.pair_mat_slotL f y).symm)
    (fun x => (s.cylinderAlgebra.binary_slotR f x).trans (s.pair_mat_slotR f x).symm)

namespace ForgetPhase
variable {G : GlobalDiagram .bare} (t : IsLocal G) (e : ForgetPhase F G)

lemma prismTransport (p q : P) (n : ObjectFamily (constantColor b P)) :
    (CohomologyCat.Q.map (e.forgetPhase b)).arrowUnit (s.prismTransport p q n) =
      t.prismTransport (b := b.forget) p q n.dim := by
  have a := (s.mat_prismTransport b p q).post (CohomologyCat.Q.map (e.forgetPhase b))
  have g :=
    (t.mat_prismTransport b.forget p q).pre (CohomologyCat.Q.map (e.fiberArrow (constantColor b P)))
  erw [← Functor.map_comp, ← Functor.map_comp, forgetPhase_sample, forgetPhase_sample,
    Functor.map_comp, Functor.map_comp] at a
  refine s.mat_prismTransport_ext a g (fun x => ?_) n
  rw [s.prismTransport_constantObject, map_one]
  exact (t.prismTransport_constantObject p q x.forget).symm

lemma pathTransport (j : ObjectPath x y) :
    (CohomologyCat.Q.map (e.forgetPhase b)).arrowUnit (s.pathTransport j) =
      t.pathTransport j.forget :=
  e.prismTransport s t _ _ (objectOverPath j)

private lemma tag_join {I : Type} {A : Morita.IndexedCategory I} {i j i' j' : I}
    (p : i = i') (q : j = j') (a : A.cohomHom i j) :
    tag (castHom p q a) = tag a := by cases p; cases q; rfl

def phaseForgetful : PhaseForgetful s.cylinderAlgebra t.cylinderAlgebra where
  map {_ b} := (CohomologyCat.Q.map (e.forgetPhase b)).map
  mul {_ b} := (CohomologyCat.Q.map (e.forgetPhase b)).map_mul
  send {_ _ b c} _ _ f a := tag_inj (by
    rw [tag_join]
    let E := congrArg CohomologyCat.Q.map (e.forgetPhase_push f)
    rw [Functor.map_comp, Functor.map_comp] at E
    exact congrArg (fun g => g.monoidMap (tag a)) E)
  trace {_ b} _ _ j := tag_inj (by
    change (CohomologyCat.Q.map (e.forgetPhase b)).monoidMap (tag (s.cylinderAlgebra.trace j)) = _
    rw [s.tag_trace, t.tag_trace]
    exact congrArg Units.val (e.pathTransport s t j))

end ForgetPhase

section
variable {I : Type} {A : Morita.IndexedCategory I} {i j : I} {t : ArrowUnit A}

def isLocalBack (h : RepresentsIso i j t) : ArrowUnit A.op :=
  ofIso h.inv.iso.opp

lemma isLocalBack_iso (h : RepresentsIso i j t) (a : Morita.CohomologyIso A i j)
    (ha : ofIso a = t) :
    isLocalBack h = ofIso a.symm.opp := by
  have e : h.inv.iso = a.symm :=
    ofIso_inj (h.inv.arrowUnit_iso.trans (congrArg Inv.inv ha).symm)
  rw [isLocalBack, e]

lemma isLocalBack_one (h : RepresentsIso i j t) (e : t = 1) :
    isLocalBack h = 1 := by
  subst t
  obtain rfl := representsIso_one.mp h
  rw [isLocalBack_iso h (.refl _ _) (ofIso_refl _)]
  exact ofIso_refl _

lemma isLocalBack_congr {i' j' : I} (h : RepresentsIso i j t) (g : RepresentsIso i' j' t)
    (a : i = i') (b : j = j') :
    isLocalBack h = isLocalBack g := by subst i j; rfl

end

lemma IsLocal.says_prismTransport (p q : P) (n : ObjectFamily (constantColor b P)) :
    RepresentsIso (n.get p) (n.get q) (s.prismTransport p q n) :=
  (s.via_prismTransport b p q).representsIso n

lemma IsLocal.prismTransport_opp (b : Background h M) (p q : P) :
    CohomologyCat.Comparison (CohomologyCat.opp.map (CohomologyCat.Q.map
          (SpatialAlgebra.sample F (constantColor b P) p)))
      (CohomologyCat.opp.map (CohomologyCat.Q.map (SpatialAlgebra.sample F (constantColor b P) q)))
      (fun n => isLocalBack (s.says_prismTransport (b := b) p q n)) := by
  have v := s.via_prismTransport b p q
  have g := (MarkedDG.comparison_opposite (fun n => (v.representsIso n).inv.iso)
    (v.symm.congr fun n => (v.representsIso n).inv.arrowUnit_iso.symm)).cohomology
  rw [MarkedDG.cohomology_opp, MarkedDG.cohomology_opp, CohomologyCat.strict_cohomology,
      CohomologyCat.strict_cohomology] at g
  exact g

namespace Mirror
variable (u : Mirror F)

lemma prismTransport (p q : P) (n : ObjectFamily (constantColor b P)) :
    (CohomologyCat.Q.map (u.flip b)).arrowUnit (s.prismTransport p q n) =
      isLocalBack (s.says_prismTransport (b := b.opposite) p q n.minus) := by
  have a := (s.mat_prismTransport b p q).post (CohomologyCat.Q.map (u.flip b))
  have g :=
    (s.prismTransport_opp b.opposite p q).pre (CohomologyCat.Q.map (u.headwise (constantColor b P)))
  erw [← Functor.map_comp, ← Functor.map_comp, flip_sample, flip_sample,
    Functor.map_comp, Functor.map_comp] at a
  refine s.mat_prismTransport_ext a g (fun x => ?_) n
  rw [s.prismTransport_constantObject, map_one]
  exact (isLocalBack_one _ (s.prismTransport_constantObject p q x.opposite)).symm

lemma pathTransport (j : ObjectPath x y) :
    (CohomologyCat.Q.map (u.flip b)).arrowUnit (s.pathTransport j) =
      isLocalBack (s.says_pathTransport j.minus) :=
  (u.prismTransport s _ _ (objectOverPath j)).trans
    (isLocalBack_congr _ (s.says_pathTransport j.minus) j.minus.start j.minus.finish)

def cylinderReflection : Reflection s.cylinderAlgebra where
  map {_ b} := (CohomologyCat.Q.map (u.flip b)).map
  mul {_ b} _ _ _ a g i j ha hg := by
    let f := CohomologyCat.Q.map (u.flip b)
    change f.map _ = _
    refine (f.map_mul a g).trans ?_
    rw [koszulSign_comm]
    exact CohomologyCat.op_mul (X := (actual F b.opposite).asBimoduleObject)
      (f.map.map_degree hg) (f.map.map_degree ha)
  send {_ _ b c} _ _ f a := by
    have E := congrArg CohomologyCat.Q.map (u.flip_push f)
    rw [Functor.map_comp, Functor.map_comp] at E
    have eq := congrArg (fun g => tag (g.map a)) E
    have hh := tag_inj eq
    exact hh
  trace {_ b} _ _ j := by
    let t := s.cylinderAlgebra.iso j.minus
    suffices tag ((CohomologyCat.Q.map (u.flip b)).map (s.cylinderAlgebra.trace j)) =
        (ofIso t.symm.opp).val by
      have hh : (CohomologyCat.Q.map (u.flip b)).map (s.cylinderAlgebra.trace j) = t.symm.opp.val :=
        tag_inj this
      exact hh
    rw [← isLocalBack_iso (s.says_pathTransport j.minus) t (s.tone_iso _),
      ← u.pathTransport s]
    change (CohomologyCat.Q.map (u.flip b)).monoidMap (tag (s.cylinderAlgebra.trace j)) = _
    rw [s.tag_trace]
    rfl

end Mirror

namespace PhasePair

abbrev phaseForgetful (S : PhasePair) (h : PhaseMode) :
    PhaseForgetful (S.cylinderAlgebra h) (S.cylinderAlgebra .bare) :=
  (S.erasing h).phaseForgetful (S.isLocal h) (S.isLocal .bare)

abbrev Reflection.cylinderReflection {S : PhasePair} (R : S.Reflection) (h : PhaseMode) :
    CylinderMovie.Reflection (S.cylinderAlgebra h) :=
  (R.mirror h).cylinderReflection (S.isLocal h)

end PhasePair

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie TangleCategory Skein
  SpatialAlgebra

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N}
variable {x y : DecoratedTangle b} {A B : CylinderAlgebra h}

namespace CylinderMovie.AlgebraMap
open OAI.CategoryTheory.DG.ArrowMonoid
variable {D : Domain h} (f : AlgebraMap D A B)

def surface (hb : D b) : A.homologyCategory b ⟶ B.homologyCategory b where
  obj x := x
  map := f.map hb
  map_one := f.one hb
  map_mul := f.mul hb

@[reassoc] lemma unary_surface (hb : D b) (hc : D c) (u : PhasedTangle.Unary b c) :
    A.unary u ≫ f.surface hc = f.surface hb ≫ B.unary u :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ a => congrArg tag (f.send hb hc u a))

variable {Y : Bool → Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (Y i)}

@[reassoc] lemma binary_surface (hd : ∀ i, D (d i)) (hc : D c) (u : Insertion d c) :
    A.binary u ≫ f.surface hc =
      (f.surface (hd false) ⊗ₘ f.surface (hd true)) ≫ B.binary u := by
  apply CohomologyCat.slots_ext
  · intro y
    rw [← assoc, A.binary_slotL, unary_surface f (hd false),
      ← assoc _ (_ ⊗ₘ _), CohomologyCat.factorL_nat, assoc, B.binary_slotL]
    rfl
  · intro x
    rw [← assoc, A.binary_slotR, unary_surface f (hd true),
      ← assoc _ (_ ⊗ₘ _), CohomologyCat.factorR_nat, assoc, B.binary_slotR]
    rfl

lemma tone_iso (hb : D b) (j : ObjectPath x y) :
    (f.surface hb).arrowUnit (ArrowUnit.ofIso (A.iso j)) = ArrowUnit.ofIso (B.iso j) :=
  Units.ext (congrArg tag (f.trace hb j))

end CylinderMovie.AlgebraMap

def CylinderMovie.PhaseForgetful.surface {C : CylinderAlgebra .bare} (d : PhaseForgetful A C)
    (b : Background h M) :
    A.homologyCategory b ⟶ C.homologyCategory b.forget where
  obj := DecoratedTangle.forget
  map := d.map
  map_one := d.one
  map_mul := d.mul

namespace CylinderMovie.AlgebraMap

def FullyFaithfulOnDisks (f : AlgebraMap anywhere A B) : Prop :=
  ∀ (b : Background h diskCylinder), CohomologyCat.QuasiFullyFaithful (f.surface (b := b) trivial)

lemma FullyFaithfulOnDisks.iso {f : AlgebraMap anywhere A B} (p : f.FullyFaithfulOnDisks)
    (b : Background h diskCylinder) :
    IsIso (f.surface (b := b) trivial) :=
  (p b).isIso Function.bijective_id

end CylinderMovie.AlgebraMap

namespace SpatialAlgebra

variable [HasMovieOperations] {K : BallOperations} {S : PhasePair}

structure Calibration (k : CylinderModels K) (R : S.Reflection) where
  forward (h : PhaseMode) : AlgebraMap anywhere (k.obj h) (S.cylinderAlgebra h)
  fullyFaithfulOnDisks (h : PhaseMode) : (forward h).FullyFaithfulOnDisks
  cylinderReflection {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
    (a : (k.obj h).Hom x y) :
    (forward h).map trivial ((k.reflection h).map a) =
      (R.cylinderReflection h).map ((forward h).map trivial a)
  dim {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
    (a : (k.obj h).Hom x y) :
    (forward .bare).map trivial ((k.phaseForgetful h).map a) =
      (S.phaseForgetful h).map ((forward h).map trivial a)

namespace Calibration
variable {k : CylinderModels K} {R : S.Reflection} (n : Calibration k R)

def map (b : Background h M) :
    (k.obj h).homologyCategory b ⟶ (actual (S.globalDiagram h) b).asBimoduleObject :=
  (n.forward h).surface trivial

variable {Y : Bool → Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (Y i)}

@[reassoc] lemma pair (u : Insertion d c) :
    (k.obj h).binary u ≫ n.map c =
      (n.map (d false) ⊗ₘ n.map (d true)) ≫ ((S.isLocal h).pair u).cohomology := by
  rw [← IsLocal.binary_cylinderAlgebra]
  exact (n.forward h).binary_surface (fun _ => trivial) trivial u

instance (b : Background h diskCylinder) : IsIso (n.map b) :=
  (n.fullyFaithfulOnDisks h).iso b

end Calibration
end SpatialAlgebra

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie
open OAI.CategoryTheory.DG.DGCat

variable {h : PhaseMode} {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2}
variable {A : CylinderAlgebra h} {o : PrismExtension A}
variable {F G : GlobalDiagram h}

structure CalibrationMap (A : CylinderAlgebra h) {F : GlobalDiagram h} (s : IsLocal F) where
  cylinderMap : AlgebraMap anywhere A s.cylinderAlgebra
  fullyFaithfulOnDisks : cylinderMap.FullyFaithfulOnDisks

variable {s : IsLocal F} {t : IsLocal G}

abbrev diskDiagram (F : GlobalDiagram h) := (restrictSignatures (diskSignatures h)).obj F

abbrev DiskHistory (o : PrismExtension A) (F : GlobalDiagram h) :=
  History o (diskDiagram F)

def diskRestriction (F : GlobalDiagram h) (a : Color (diskSignatures h) P) (p : P) :
    (fiber (diskDiagram F) a).toCategory ⟶ (actual F (a.signature p)).toCategory :=
  restrictFiber F a ≫ sample F a.out p

@[reassoc] lemma diskRestriction_pull (F : GlobalDiagram h) (a : Color (diskSignatures h) P)
    (r : Q ⟶ P) (q : Q) :
    fiberPull (diskDiagram F) a r ≫ diskRestriction F (a.pull r) q =
      diskRestriction F a (r q) := by
  erw [diskRestriction, diskRestriction, restrictFiber_pull_assoc F a r, sample_pull F a.out r q]

@[reassoc] lemma diskRestriction_unary (F : GlobalDiagram h) {a b : Color (diskSignatures h) P}
    (f : SpatialAlgebra.Unary a b) (p : P) :
    fiberUnary (diskDiagram F) f ≫ diskRestriction F b p =
      diskRestriction F a p ≫ push F (f.op p) := by
  erw [diskRestriction, diskRestriction, restrictFiber_unary_assoc F f, ← sample_push F f.out,
      assoc]
  rfl

abbrev Possible (b : Background h diskCylinder) := Nonempty (DecoratedTangle b)

abbrev diskColor (b : Background h diskCylinder) (p : Possible b) :
    Color (diskSignatures h) Topology.Prism.unit :=
  ⟨(), fun _ => b, fun _ => p, .const _⟩

private lemma pin_sample (F : GlobalDiagram h) (b : Background h M) :
    sample F (vertex b) Topology.Prism.unit.point ≫ toVertexFiber F b = 𝟙 _ := by
  have e :
      Topology.Prism.const Topology.Prism.unit Topology.Prism.unit.point =
        𝟙 Topology.Prism.unit := by
    exact Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..
  erw [sample_enter, e, fiberPull_id F (vertex b)]

instance (F : GlobalDiagram h) (b : Background h M) :
    IsIso (sample F (vertex b) Topology.Prism.unit.point) :=
  have : IsIso (sample F (vertex b) Topology.Prism.unit.point ≫ toVertexFiber F b) :=
    by rw [pin_sample]; infer_instance
  IsIso.of_isIso_comp_right _ (toVertexFiber F b)

instance (F : GlobalDiagram h) (b : Background h diskCylinder) (p : Possible b) :
    IsIso (diskRestriction F (diskColor b p) Topology.Prism.unit.point) :=
  inferInstanceAs (IsIso (restrictFiber F (diskColor b p) ≫ sample F
        (vertex b) Topology.Prism.unit.point))

lemma diskRestriction_vertex (F : GlobalDiagram h) (b : Background h diskCylinder)
    (p : Possible b) :
    diskRestriction F (diskColor b p) Topology.Prism.unit.point ≫ toVertexFiber F b =
      restrictFiber F (diskColor b p) := by
  erw [diskRestriction, assoc, pin_sample F b, comp_id]

namespace CalibrationMap

variable (r : CalibrationMap A s)

def fiberMap (b : Background h M) : A.homologyCategory b ⟶ (actual F b).asBimoduleObject :=
  r.cylinderMap.surface trivial

instance (b : Background h diskCylinder) : IsIso (r.fiberMap b) :=
  r.fullyFaithfulOnDisks.iso b

def RealizesHistory (E : DiskHistory o F) : Prop :=
  ∀ {P} (a : Color (diskSignatures h) P) (p : P),
    E.evaluateAt a p ≫ r.fiberMap (a.signature p) = CohomologyCat.Q.map (diskRestriction F a p)

end CalibrationMap

namespace DiskHistory

variable (E : DiskHistory o F)

private lemma stroke_exists (b : Background h diskCylinder) :
    ∃ f : A.homologyCategory b ⟶ (actual F b).asBimoduleObject,
      f.obj = id ∧ IsIso f ∧
      ∀ p : Possible b,
        E.evaluateAt (diskColor b p) Topology.Prism.unit.point ≫ f =
          CohomologyCat.Q.map (diskRestriction F (diskColor b p) Topology.Prism.unit.point) := by
  by_cases p : Possible b
  · let g := E.evaluateAt (diskColor b p) Topology.Prism.unit.point
    let w := diskRestriction F (diskColor b p) Topology.Prism.unit.point
    let f := inv g ≫ CohomologyCat.Q.map w
    refine ⟨f, ?_, by infer_instance, fun _ => IsIso.hom_inv_id_assoc g _⟩
    funext x
    exact congrArg (fun k => k.obj x) (IsIso.inv_hom_id g)
  · let f : A.homologyCategory b ⟶ (actual F b).asBimoduleObject :=
      { obj := id
        map := fun {x} => (p ⟨x⟩).elim
        map_one := fun x => (p ⟨x⟩).elim
        map_mul := fun {x} => (p ⟨x⟩).elim }
    have ff : CohomologyCat.QuasiFullyFaithful f := fun x => (p ⟨x⟩).elim
    exact ⟨f, rfl, ff.isIso Function.bijective_id, fun q => (p q).elim⟩

def diskMap (b : Background h diskCylinder) :
    A.homologyCategory b ⟶ (actual F b).asBimoduleObject :=
  (HomologyFunctor.over (stroke_exists E b).choose id
    (congrFun (stroke_exists E b).choose_spec.1)).hom

instance (b : Background h diskCylinder) : IsIso (E.diskMap b) := by
  erw [diskMap, HomologyFunctor.over_hom]
  exact (stroke_exists E b).choose_spec.2.1

@[reassoc] lemma stroke_diskColor (b : Background h diskCylinder) (p : Possible b) :
    E.evaluateAt (diskColor b p) Topology.Prism.unit.point ≫ E.diskMap b =
      CohomologyCat.Q.map (diskRestriction F (diskColor b p) Topology.Prism.unit.point) := by
  erw [diskMap, HomologyFunctor.over_hom]
  exact (stroke_exists E b).choose_spec.2.2 p

@[reassoc] lemma evaluateAt_pull (a : Color (diskSignatures h) P) (r : Q ⟶ P) (q : Q) :
    CohomologyCat.Q.map (fiberPull (diskDiagram F) a r) ≫ E.evaluateAt (a.pull r) q =
      E.evaluateAt a (r q) := by
  erw [← CohomologyCat.strict_cohomology]
  exact E.pull_evaluateAt a r q

@[reassoc] lemma evaluateAt_stroke (a : Color (diskSignatures h) P) (p : P) :
    E.evaluateAt a p ≫ E.diskMap (a.signature p) = CohomologyCat.Q.map (diskRestriction F a p) := by
  let r := Topology.Prism.const Topology.Prism.unit p
  erw [← evaluateAt_pull E a r Topology.Prism.unit.point, assoc,
    stroke_diskColor E (a.signature p) (a.allowed p), ← Functor.map_comp, diskRestriction_pull F a r]

  rfl

@[reassoc] lemma stroke_push {b c : Background h diskCylinder} (f : PhasedTangle.Unary b c) :
    A.unary f ≫ E.diskMap c =
      E.diskMap b ≫ CohomologyCat.Q.map (push F f) := by
  by_cases p : Possible b
  · have q : Possible c := Nonempty.map (applyUnary f) p
    let u : SpatialAlgebra.Unary (diskColor b p) (diskColor c q) :=
      plainOperationFamily (fun _ => f) (InsertionFamily.const f).plot
    erw [← cancel_epi (E.evaluateAt (diskColor b p) Topology.Prism.unit.point),
      ← E.unary_evaluateAt_assoc u Topology.Prism.unit.point,
      stroke_diskColor E c q, ← assoc, stroke_diskColor E b p,
      ← Functor.map_comp, diskRestriction_unary, Functor.map_comp]
    rfl
  · exact CohomologyCat.ext (fun x => (p ⟨x⟩).elim) (fun x => (p ⟨x⟩).elim)

lemma receives_iff (r : CalibrationMap A s) :
    r.RealizesHistory E ↔ ∀ b : Background h diskCylinder, r.fiberMap b = E.diskMap b := by
  refine ⟨fun h b => ?_, fun e _ a p => ?_⟩
  · by_cases p : Possible b
    · exact (cancel_epi _).mp ((h (diskColor b p) Topology.Prism.unit.point).trans
          (E.stroke_diskColor b p).symm)
    · exact CohomologyCat.ext (fun x => (p ⟨x⟩).elim) (fun x => (p ⟨x⟩).elim)
  · rw [e]; exact E.evaluateAt_stroke a p

end DiskHistory

namespace DiskHistory

variable (E : DiskHistory o F) (s : IsLocal F)
variable {b : Background h diskCylinder}

open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid

lemma trace_stationary (p q : P) (n : ObjectFamily (constantColor b P)) :
    (E.diskMap b).arrowUnit (o.interval p q n) = s.prismTransport p q n := by
  let x := n.get p
  let a : Color (diskSignatures h) P := ⟨(), fun _ => b, fun _ => ⟨x⟩, .const _⟩
  let k : ObjectFamily a := ObjectFamily.out.symm n
  let l : ObjectFamily a := ObjectFamily.out.symm (constantObject x P)
  obtain ⟨_, t, _⟩ := (E.dk a p).qff.arrowUnit_surj (i := k) (j := l) (representsIso_one.mpr rfl)
  have lv : CohomologyCat.Comparison (E.evaluateAt a p) (E.evaluateAt a q)
      (fun m : ObjectFamily a => o.interval p q m.out) :=
    (o.via b p q).pre (E.link a)
  have u := lv.post (E.diskMap b)
  erw [E.evaluateAt_stroke a p, E.evaluateAt_stroke a q] at u
  have v := (s.mat_prismTransport b p q).pre (CohomologyCat.Q.map (restrictFiber F a))
  erw [← Functor.map_comp, ← Functor.map_comp] at v
  refine mul_right_cancel ((u.natural_arrowUnit t).trans
    (Eq.trans ?_ (v.natural_arrowUnit t).symm))
  refine congrArg (_ * ·) ?_
  change (E.diskMap b).arrowUnit (o.interval p q (constantObject x P)) = s.prismTransport p q
    (constantObject x P)
  rw [o.transport_constant, map_one, s.prismTransport_constantObject]

lemma trace_pathTransport {x y : DecoratedTangle b} (j : ObjectPath x y) :
    (E.diskMap b).arrowUnit (ofIso (A.iso j)) = ofIso (s.cylinderAlgebra.iso j) := by
  rw [← o.interval_eq_ofIso j (objectOverPath j) (fun _ => rfl)]
  exact (E.trace_stationary s ..).trans (s.tone_iso j).symm

end DiskHistory

abbrev diskDomain : Domain h := fun {M} _ => M = diskCylinder

lemma exists_diskMap {B : CylinderAlgebra h}
    (f : ∀ b : Background h diskCylinder, A.homologyCategory b ⟶ B.homologyCategory b)
    (obj : ∀ b x, (f b).obj x = x)
    (nat : ∀ {b c} (u : PhasedTangle.Unary b c), A.unary u ≫ f c = f b ≫ B.unary u)
    (tr : ∀ {b} {x y : DecoratedTangle b} (j : ObjectPath x y),
      (f b).arrowUnit (ArrowUnit.ofIso (A.iso j)) = ArrowUnit.ofIso (B.iso j)) :
    ∃ g : AlgebraMap diskDomain A B, ∀ b : Background h diskCylinder, g.surface (b := b) rfl =
      f b := by
  let w : ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (_ : M = diskCylinder),
      HomologyFunctor (A.homologyCategory b) (B.homologyCategory b) id := by
    intro M b h; cases h
    exact HomologyFunctor.over (f b) id (obj b)
  have k (b : Background h diskCylinder) : (w (b := b) rfl).hom = f b :=
    HomologyFunctor.over_hom (f b) id (obj b)

  refine ⟨⟨fun {_ b} h => (w (b := b) h).hom.map,
    fun {_ b _ _ _} h => (w (b := b) h).hom.map_mul, ?_, ?_⟩, k⟩
  · intro M N b c x y h l u a
    cases h; cases l
    have e : A.unary u ≫ (w (b := c) rfl).hom = (w (b := b) rfl).hom ≫ B.unary u := by
      rw [k, k, nat]
    exact ArrowMonoid.tag_inj (congrArg (fun g => ArrowMonoid.tag (g.map a)) e)
  · intro M b x y h j
    cases h
    have e := tr j
    rw [← k] at e
    exact ArrowMonoid.tag_inj (congrArg Units.val e)

lemma DiskHistory.induces_diskMap (E : DiskHistory o F) (s : IsLocal F) :
    ∃ g : AlgebraMap diskDomain A s.cylinderAlgebra, ∀ b : Background h diskCylinder,
      g.surface (b := b) rfl = E.diskMap b :=
  exists_diskMap (A := A) (B := s.cylinderAlgebra) E.diskMap (fun _ _ => rfl)
    (fun u => E.stroke_push u) (fun j => E.trace_pathTransport s j)

def HasUniqueExtension (A : CylinderAlgebra h) : Prop :=
  ∀ {B : CylinderAlgebra h} (g : AlgebraMap diskDomain A B), ∃! G : AlgebraMap anywhere A B,
    G.on diskDomain = g

namespace HasUniqueExtension

variable (e : HasUniqueExtension A)
include e

lemma local_ext {B : CylinderAlgebra h} {f g : AlgebraMap anywhere A B}
    (on : ∀ b : Background h diskCylinder, f.surface (b := b) trivial = g.surface trivial) :
    f = g := by
  apply (e (f.on diskDomain)).unique rfl
  refine AlgebraMap.ext ?_
  intro M b x y h a
  cases h
  exact ArrowMonoid.tag_inj (congrArg (fun k => ArrowMonoid.tag (k.map a)) (on b).symm)

lemma strike_ext {f g : CalibrationMap A s}
    (on : ∀ b : Background h diskCylinder, f.fiberMap b = g.fiberMap b) :
    f = g := by
  have p := e.local_ext (f := f.cylinderMap) (g := g.cylinderMap) on
  cases f; cases g; cases p; rfl

lemma existsUnique_calibration (E : DiskHistory o F) (s : IsLocal F) :
    ∃! r : CalibrationMap A s, r.RealizesHistory E := by
  obtain ⟨g, j⟩ := E.induces_diskMap s
  obtain ⟨m, h, _⟩ := e g
  have k (b : Background _ diskCylinder) : m.surface trivial = E.diskMap b :=
    Eq.trans (congrArg (fun f => f.surface (b := b) rfl) h) (j b)

  have pr : m.FullyFaithfulOnDisks := fun b => by
    erw [k]
    exact CohomologyCat.qff_of_iso _
  exact ⟨⟨m, pr⟩, (E.receives_iff ⟨m, pr⟩).mpr k, fun n p => e.strike_ext
    (fun b => ((E.receives_iff n).mp p b).trans (k b).symm)⟩

end HasUniqueExtension

variable (f : F ⟶ G)

def actMap (b : Background h M) : (actual F b).toCategory ⟶ (actual G b).toCategory :=
  liftToInduced (A := (fiber G (vertex b)).toCategory) ofObject
    (toVertexFiber F b ≫ fiberMap f (vertex b)) id (fun _ => rfl)

@[reassoc] lemma actMap_enter (b : Background h M) :
    actMap f b ≫ toVertexFiber G b =
      toVertexFiber F b ≫ fiberMap f (vertex b) := rfl

@[reassoc] lemma actMap_sample (a : Color (allSignatures h) P) (p : P) :
    sample F a p ≫ actMap f (a.signature p) = fiberMap f a ≫ sample G a p := by
  erw [← cancel_mono (toVertexFiber G (a.signature p)), assoc, actMap_enter,
    sample_enter_assoc, assoc, sample_enter, fiberMap_pull]

@[reassoc] lemma actMap_diskRestriction (a : Color (diskSignatures h) P) (p : P) :
    diskRestriction F a p ≫ actMap f (a.signature p) =
      fiberMap ((restrictSignatures (diskSignatures h)).map f) a ≫ diskRestriction G a p := by
  erw [diskRestriction, diskRestriction, assoc, actMap_sample, restrictFiber_map_assoc f a]

@[reassoc] lemma actMap_push {b : Background h M} {c : Background h N}
    (u : PhasedTangle.Unary b c) :
    push F u ≫ actMap f c = actMap f b ≫ push G u := by
  rw [← cancel_mono (toVertexFiber G c), assoc, assoc, actMap_enter,
    push_enter_assoc, push_enter, actMap_enter_assoc, fiberMap_unary]

namespace CalibrationMap

variable {r : CalibrationMap A s} {v : CalibrationMap A t}
variable {E : DiskHistory o F} {D : DiskHistory o G}

def Agrees (r : CalibrationMap A s) (v : CalibrationMap A t) (f : F ⟶ G) : Prop :=
  ∀ b : Background h diskCylinder, r.fiberMap b ≫ CohomologyCat.Q.map (actMap f b) = v.fiberMap b

lemma agrees_iff
    (e : r.RealizesHistory E) (d : v.RealizesHistory D) :
    Agrees r v f ↔ E.PreservedBy D ((restrictSignatures (diskSignatures h)).map f) := by
  let g := (restrictSignatures (diskSignatures h)).map f
  have l {P : Topology.Prism} (a : Color (diskSignatures h) P) (p : P) :
      (CohomologyCat.Q.map (SpatialAlgebra.fiberMap g a) ≫ D.evaluateAt a p) ≫ v.fiberMap (a.signature p) =
      E.evaluateAt a p ≫ r.fiberMap (a.signature p) ≫ CohomologyCat.Q.map (actMap f (a.signature p)) := by
    erw [assoc, d a p, ← Functor.map_comp, ← actMap_diskRestriction f a, Functor.map_comp, ← e a p,
        assoc]
  constructor
  · intro eq
    refine ⟨fun {P} a => ?_⟩
    have h := l a P.point
    rw [eq, cancel_mono] at h
    refine (o.eval_fullyFaithful a.out P.point).cancel (fun _ => rfl) ?_
    erw [assoc]
    exact h
  · intro k b
    by_cases p : Possible b
    · let a := diskColor b p
      have h :
          CohomologyCat.Q.map (SpatialAlgebra.fiberMap g a) ≫
            D.evaluateAt a Topology.Prism.unit.point =
          E.evaluateAt a Topology.Prism.unit.point := k.fiber_assoc a _
      exact (cancel_epi _).mp ((l a Topology.Prism.unit.point).symm.trans (congrArg (· ≫ _) h))
    · exact CohomologyCat.ext (fun x => (p ⟨x⟩).elim) (fun x => (p ⟨x⟩).elim)

@[reassoc] lemma signal (r : CalibrationMap A s) {b : Background h M} {c : Background h N}
    (u : PhasedTangle.Unary b c) :
    A.unary u ≫ r.fiberMap c = r.fiberMap b ≫ CohomologyCat.Q.map (push F u) :=
  r.cylinderMap.unary_surface trivial trivial u

lemma iso_shift (r : CalibrationMap A s) {b : Background h M} {c : Background h N}
    (hc : IsIso (r.fiberMap c)) (u : PhasedTangle.Unary c b)
    [IsIso (A.unary u)] [IsIso (push F u)] :
    IsIso (r.fiberMap b) :=
  have : IsIso (A.unary u ≫ r.fiberMap b) := by rw [r.signal]; infer_instance
  IsIso.of_isIso_comp_left (A.unary u) _

end CalibrationMap

end

end OAI.Geometry.Skein.SpatialAlgebra
