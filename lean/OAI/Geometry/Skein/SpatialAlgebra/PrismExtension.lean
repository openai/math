import OAI.Geometry.Skein.SpatialAlgebra.Calibration
import OAI.Geometry.Skein.SpatialAlgebra.StationaryTransport

/-!
Pointwise compatibility determines when a cylinder algebra map extends to piecewise smooth families
over prisms.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie OAI.Topology.AffinePlot
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
open CylinderAlgebraAction

open Transport

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N} {P Q : Topology.Prism}

local notation "I" => Topology.Prism.interval

variable {F : GlobalDiagram h} {A B : CylinderAlgebra h}
variable {a d : Color (allSignatures h) P}

def IsLocal.prismExtension (s : IsLocal F) : PrismExtension s.cylinderAlgebra where
  dg := SpatialAlgebra.fiber F
  evalHomologyFunctor a p := HomologyFunctor.of (CohomologyCat.Q.map (SpatialAlgebra.sample F a p))
  pullHomologyFunctor a r := HomologyFunctor.of (CohomologyCat.Q.map (SpatialAlgebra.fiberPull F a r))
  unaryHomologyFunctor f := HomologyFunctor.of (CohomologyCat.Q.map (fiberUnary F f))
  interval := s.prismTransport
  eval_surjective a p := Transport.onto a p
  eval_fullyFaithful a p := (dk_on_mat (s.sample a p)).qff
  eval_pull a r p := by
    change CohomologyCat.Q.map (SpatialAlgebra.fiberPull F a r) ≫
      CohomologyCat.Q.map (SpatialAlgebra.sample F (a.pull r) p) = CohomologyCat.Q.map (SpatialAlgebra.sample F a (r p))
    rw [← Functor.map_comp, sample_pull]
  eval_unary {P a d} f p := by
    change CohomologyCat.Q.map (fiberUnary F f) ≫ CohomologyCat.Q.map (SpatialAlgebra.sample F d p) =
      CohomologyCat.Q.map (SpatialAlgebra.sample F a p) ≫ CohomologyCat.Q.map (SpatialAlgebra.push F (f.op p))
    rw [← Functor.map_comp, ← Functor.map_comp, sample_push]
  via := s.mat_prismTransport
  transport_constant := s.prismTransport_constantObject

  interval_eq_ofIso j n agree := by
    rw [s.tone_iso]
    exact (s.pathTransport_leg j (𝟙 I) n agree).symm

lemma IsLocal.sample_onto (s : IsLocal F) {x y : ObjectFamily a}
    (u : ∀ p, s.cylinderAlgebra.Hom (x.get p) (y.get p))
    (hu : HorizontalSection s.cylinderAlgebra x y (fun p => tag (u p))) :
    ∃ v : (SpatialAlgebra.fiber F a).cohomHom x y, ∀ p, (CohomologyCat.Q.map (SpatialAlgebra.sample F a p)).map v =
      u p :=
  (s.prismExtension.fiberModel a).exists_arrow u hu

namespace Transport
variable {D : Domain h} (f : AlgebraMap D A B)

lemma surface_γ (hb : D b) (n : ObjectFamily (constantColor b P)) :
    ∀ p q, (f.surface hb).arrowUnit (γ A n p q) = γ B n p q := by
  apply PrismExtension.interval_chain_induction n
  · intro p q r e d
    rw [← γ_comp _ _ p q, map_mul, e, d, γ_comp]
  · intro r _ _ j e
    rw [← γ_pull, ← γ_pull B _ r, γ_eq_ofIso A j (n.pull r) e,
      γ_eq_ofIso B j (n.pull r) e]
    exact f.tone_iso hb j

lemma Horizontal.surface (hb : D b)
    {x y : ObjectFamily (constantColor b P)} {u : P → ArrowMonoid (A.cat b)}
      (hu : Horizontal A x y u) :
    Horizontal B x y (fun p => (f.surface hb).monoidMap (u p)) := by
  intro p q; dsimp only
  rw [← surface_γ f hb, ← surface_γ f hb y,
      CohomologyCat.Hom.val_arrowUnit, CohomologyCat.Hom.val_arrowUnit, ← map_mul, ← map_mul, hu]

lemma HorizontalSection.surface (f : AlgebraMap anywhere A B) {x y : ObjectFamily a}
    {u : ∀ p, ArrowMonoid (A.cat (a.signature p))} (hu : HorizontalSection A x y u) :
    HorizontalSection B x y (fun p => (f.surface trivial).monoidMap (u p)) where
  read p := (f.surface trivial).read (hu.read p)
  test g := ((hu.test g).surface f trivial).congr (fun p => by
    erw [← CohomologyCat.comp_monoidMap, ← CohomologyCat.comp_monoidMap]
    exact congrArg (fun w => w.monoidMap (u p)) (f.unary_surface trivial trivial (g.op p)))

lemma FiberModel.between {a : Color (allSignatures h) P} (o : FiberModel A a) (v : FiberModel B a)
    (f : AlgebraMap anywhere A B) :
    ∃ w : HomologyFunctor o.dg.asBimoduleObject v.dg.asBimoduleObject id, ∀ p,
      w.hom ≫ v.sample p = o.sample p ≫ f.surface trivial := by
  refine v.exists_homologyFunctor _ _ (fun _ _ => rfl) (fun k => ?_)
  exact ((o.horizontalSection k).surface f).congr rfl rfl
    (fun p => (CohomologyCat.comp_monoidMap (o.sample p) (f.surface trivial) _).symm)

end Transport

namespace PrismExtension
variable (o : PrismExtension A) (v : PrismExtension B) (f : AlgebraMap anywhere A B)

private lemma lift_exists (a : Color (allSignatures h) P) :
    ∃ w : HomologyFunctor (o.mat a) (v.mat a) id, ∀ p,
      w.hom ≫ v.eval a p = o.eval a p ≫ f.surface trivial :=
  (o.fiberModel a).between (v.fiberModel a) f

def liftMap (a : Color (allSignatures h) P) : o.mat a ⟶ v.mat a :=
  (o.lift_exists v f a).choose.hom

@[reassoc] lemma liftMap_eval (a : Color (allSignatures h) P) (p : P) :
    o.liftMap v f a ≫ v.eval a p = o.eval a p ≫ f.surface trivial :=
  (o.lift_exists v f a).choose_spec p

@[reassoc] lemma liftMap_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    o.liftMap v f a ≫ v.pull a r = o.pull a r ≫ o.liftMap v f (a.pull r) := by
  refine (v.eval_fullyFaithful _ Q.point).cancel (fun _ => rfl) ?_
  rw [assoc, assoc, v.eval_pull, liftMap_eval, liftMap_eval, o.eval_pull_assoc]

@[reassoc] lemma liftMap_unary (g : SpatialAlgebra.Unary a d) :
    o.liftMap v f a ≫ v.unary g = o.unary g ≫ o.liftMap v f d := by
  refine (v.eval_fullyFaithful _ P.point).cancel (fun _ => rfl) ?_
  rw [assoc, assoc, v.eval_unary, liftMap_eval_assoc, liftMap_eval, o.eval_unary_assoc]
  exact congrArg (o.eval a P.point ≫ ·) (f.unary_surface trivial trivial _).symm

lemma liftMap_ff (a : Color (allSignatures h) P) (p : P)
    (ff : CohomologyCat.QuasiFullyFaithful (f.surface (b := a.signature p) trivial)) :
    CohomologyCat.QuasiFullyFaithful (o.liftMap v f a) := by
  intro i j
  have h := (o.eval_fullyFaithful a p).comp ff
  rw [← o.liftMap_eval v] at h
  exact (Function.Bijective.of_comp_iff' (v.eval_fullyFaithful a p i j) _).mp (h i j)

def extendCalibration (s : IsLocal F) (f : AlgebraMap anywhere A s.cylinderAlgebra)
    (a : Color (allSignatures h) P) : o.mat a ⟶ (SpatialAlgebra.fiber F a).asBimoduleObject :=
  o.liftMap s.prismExtension f a

@[reassoc] lemma extendCalibration_sample (s : IsLocal F) (f : AlgebraMap anywhere A s.cylinderAlgebra)
    (a : Color (allSignatures h) P) (p : P) :
    o.extendCalibration s f a ≫ CohomologyCat.Q.map (sample F a p) =
      o.eval a p ≫ f.surface trivial :=
  o.liftMap_eval s.prismExtension f a p

@[reassoc] lemma extendCalibration_pull (s : IsLocal F) (f : AlgebraMap anywhere A s.cylinderAlgebra)
    (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    o.extendCalibration s f a ≫ CohomologyCat.Q.map (fiberPull F a r) =
      o.pull a r ≫ o.extendCalibration s f (a.pull r) :=
  o.liftMap_pull s.prismExtension f a r

@[reassoc] lemma extendCalibration_unary (s : IsLocal F) (f : AlgebraMap anywhere A s.cylinderAlgebra)
    (g : SpatialAlgebra.Unary a d) :
    o.extendCalibration s f a ≫ CohomologyCat.Q.map (fiberUnary F g) =
      o.unary g ≫ o.extendCalibration s f d :=
  o.liftMap_unary s.prismExtension f g

end PrismExtension

end

end OAI.Geometry.Skein.SpatialAlgebra
