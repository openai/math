import OAI.CategoryTheory.DG.CohomologyCat
import OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
A prism model extends the pointwise cylinder algebra to piecewise smooth families and their
pullbacks.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
universe u v

variable {h : PhaseMode} {M N L R : Manifold.Collars.CollaredPiece 2}
variable {P Q : Topology.Prism}

namespace CylinderAlgebraAction
variable (A : CylinderAlgebra h)

abbrev fiber (b : Background h M) := (A.cat b).asBimoduleObject

def unary {b : Background h M} {c : Background h N} (f : PhasedTangle.Unary b c) :
    fiber A b ⟶ fiber A c where
  obj := applyUnary f
  map := A.send f
  map_one := A.send_one f
  map_mul := A.mul f

lemma unary_self (b : Background h M) :
    unary A (selfOp b) = 𝟙 _ :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (A.self x))

lemma unary_nest {b : Background h M} {c : Background h N} {d : Background h L}
    (f : PhasedTangle.Unary b c) (g : PhasedTangle.Unary c d) :
    unary A (nest g f) = unary A f ≫ unary A g :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (A.nested f g x))

end CylinderAlgebraAction

def ofSignatureFamily (h : PhaseMode) (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2)
    {c : P → Background h M} (ok : BackgroundPlot c) :
    Color (allSignatures h) P :=
  ⟨M, c, fun _ => trivial, ok⟩

def constantColor (b : Background h M) (P : Topology.Prism) : Color (allSignatures h) P :=
  ofSignatureFamily h P M (.const b)

def constantObject {b : Background h M} (x : DecoratedTangle b) (P : Topology.Prism) :
    ObjectFamily (constantColor b P) :=
  ⟨fun _ => x, .const x⟩

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-- Auxiliary data to have `CohomologyCat` arrows with canonical label functions by definition. -/
structure HomologyFunctor (X Y : CohomologyCat) (u : X.Obj → Y.Obj) where
  map : ∀ {i j}, Morita.CohomologyMap (X.dg.homComplex i j) (Y.dg.homComplex (u i) (u j))
  map_one (i : X.Obj) : map (X.dg.one i) = Y.dg.one (u i)
  map_mul {i j k} (y : X.dg.cohomHom j k) (x : X.dg.cohomHom i j) :
    map (y ⋄ x) = map y ⋄ map x

namespace HomologyFunctor
variable {X Y : CohomologyCat} {u : X.Obj → Y.Obj}

def hom (w : HomologyFunctor X Y u) : X ⟶ Y :=
  ⟨u, w.map, w.map_one, w.map_mul⟩

def of (f : X ⟶ Y) : HomologyFunctor X Y f.obj :=
  ⟨f.map, f.map_one, f.map_mul⟩

def «over» (f : X ⟶ Y) (u : X.Obj → Y.Obj) (e : ∀ i, f.obj i = u i) :
    HomologyFunctor X Y u :=
  funext e ▸ of f

lemma over_hom (f : X ⟶ Y) (u : X.Obj → Y.Obj) (e : ∀ i, f.obj i = u i) :
    («over» f u e).hom = f := by
  cases funext e; rfl

lemma ext {w v : HomologyFunctor X Y u} (e : w.hom = v.hom) : w = v := by
  change «over» w.hom u (fun _ => rfl) = _

  simpa using (show ∀ f, f = v.hom → ∀ h, «over» f u h = v from
    by rintro _ rfl h; rfl) w.hom e (fun _ => rfl)

end HomologyFunctor

open CylinderAlgebraAction

structure PrismModel (A : CylinderAlgebra h) where
  dg {P : Topology.Prism} (a : Color (allSignatures h) P) : Morita.IndexedCategory (ObjectFamily a)
  evalHomologyFunctor {P : Topology.Prism} (a : Color (allSignatures h) P) (p : P) :
    HomologyFunctor (dg a).asBimoduleObject (fiber A (a.signature p)) (fun n => n.get p)
  pullHomologyFunctor {P Q : Topology.Prism} (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    HomologyFunctor (dg a).asBimoduleObject (dg (a.pull r)).asBimoduleObject (fun n => n.pull r)
  unaryHomologyFunctor {P : Topology.Prism} {a b : Color (allSignatures h) P} (f : SpatialAlgebra.Unary a b) :
    HomologyFunctor (dg a).asBimoduleObject (dg b).asBimoduleObject f.apply
  interval {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (p q : P) (n : ObjectFamily (constantColor b P)) :
    ArrowUnit (A.cat b)

namespace PrismModel
variable {A : CylinderAlgebra h} (o : PrismModel A)

abbrev mat (a : Color (allSignatures h) P) := (o.dg a).asBimoduleObject

def eval (a : Color (allSignatures h) P) (p : P) :
    o.mat a ⟶ fiber A (a.signature p) :=
  (o.evalHomologyFunctor a p).hom

def pull (a : Color (allSignatures h) P) (r : Q ⟶ P) : o.mat a ⟶ o.mat (a.pull r) :=
  (o.pullHomologyFunctor a r).hom

def unary {a b : Color (allSignatures h) P} (f : SpatialAlgebra.Unary a b) : o.mat a ⟶ o.mat b :=
  (o.unaryHomologyFunctor f).hom

end PrismModel

structure PrismExtension (A : CylinderAlgebra h) extends PrismModel A where
  eval_surjective {P : Topology.Prism} (a : Color (allSignatures h) P) (p : P) : Function.Surjective (toPrismModel.eval a p).obj
  eval_fullyFaithful {P : Topology.Prism} (a : Color (allSignatures h) P) (p : P) : CohomologyCat.QuasiFullyFaithful (toPrismModel.eval a p)
  eval_pull {P Q : Topology.Prism} (a : Color (allSignatures h) P) (r : Q ⟶ P) (p : Q) :
    toPrismModel.pull a r ≫ toPrismModel.eval (a.pull r) p = toPrismModel.eval a (r p)
  eval_unary {P : Topology.Prism} {a b : Color (allSignatures h) P} (f : SpatialAlgebra.Unary a b) (p : P) :
    toPrismModel.unary f ≫ toPrismModel.eval b p = toPrismModel.eval a p ≫ unary A (f.op p)
  via {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) (p q : P) :
    CohomologyCat.Comparison (toPrismModel.eval (constantColor b P) p) (toPrismModel.eval (constantColor b P) q) (interval p q)
  transport_constant {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (p q : P) (x : DecoratedTangle b) :
    interval p q (constantObject x P) = 1
  interval_eq_ofIso {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} (j : ObjectPath x y)
      (n : ObjectFamily (constantColor b Topology.Prism.interval)) (agree : ∀ t, n.get t = j.curve t.val) :
    interval 0 1 n = ArrowUnit.ofIso (A.iso j)

namespace PrismExtension
variable {A : CylinderAlgebra h} (o : PrismExtension A)
attribute [reassoc] eval_pull eval_unary

lemma dk (a : Color (allSignatures h) P) (p : P) : CohomologyCat.DKEquivalence (o.eval a p) where
  qff := o.eval_fullyFaithful a p
  cover y := by obtain ⟨x,rfl⟩ := o.eval_surjective a p y; exact ⟨x,1,ArrowUnit.representsIso_one.mpr rfl⟩

-- Evaluation over unit is an isomorphism.
lemma iso (a : Color (allSignatures h) Topology.Prism.unit) (p : Topology.Prism.unit) :
    IsIso (o.eval a p) :=
  (o.eval_fullyFaithful a p).isIso ⟨fun _ _ e => ObjectFamily.ext fun q => by rw [Topology.Prism.unit_eq q p]; exact e,
    o.eval_surjective a p⟩

lemma dk_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    CohomologyCat.DKEquivalence (o.pull a r) :=
  (o.dk (a.pull r) Q.point).of_comp_left (by rw [o.eval_pull]; exact o.dk ..)

@[reassoc] lemma pull_id (a : Color (allSignatures h) P) : o.pull a (𝟙 P) = 𝟙 _ := by
  refine (o.eval_fullyFaithful a P.point).cancel (fun _ => rfl) ?_
  erw [id_comp, o.eval_pull a (𝟙 P)]; rfl

@[reassoc] lemma pull_comp (a : Color (allSignatures h) P) (r : Q ⟶ P) {J : Topology.Prism}
    (s : J ⟶ Q) :
    o.pull a (s ≫ r) = o.pull a r ≫ o.pull (a.pull r) s := by
  refine (o.eval_fullyFaithful _ J.point).cancel (fun _ => rfl) ?_
  erw [o.eval_pull, assoc, o.eval_pull (a.pull r) s, o.eval_pull]; rfl

variable {a b c : Color (allSignatures h) P}

@[reassoc] lemma unary_id (a : Color (allSignatures h) P) : o.unary (.id a) = 𝟙 _ := by
  refine (o.eval_fullyFaithful _ P.point).cancel (fun _ => rfl) ?_
  rw [id_comp, o.eval_unary]
  erw [unary_self, comp_id]

@[reassoc] lemma unary_seq (f : SpatialAlgebra.Unary a b) (g : SpatialAlgebra.Unary b c) :
    o.unary (f.seq g) = o.unary f ≫ o.unary g := by
  refine (o.eval_fullyFaithful _ P.point).cancel (fun _ => rfl) ?_
  rw [o.eval_unary, assoc, o.eval_unary, o.eval_unary_assoc, ← unary_nest]
  rfl

@[reassoc] lemma unary_pull (f : SpatialAlgebra.Unary a b) (r : Q ⟶ P) :
    o.unary f ≫ o.pull b r = o.pull a r ≫ o.unary (f.pull r) := by
  refine (o.eval_fullyFaithful _ Q.point).cancel (fun _ => rfl) ?_
  rw [assoc, o.eval_pull, o.eval_unary, assoc, o.eval_unary, o.eval_pull_assoc]
  rfl

open OAI.CategoryTheory.DG.ArrowUnit

variable {d : Background h M}

lemma interval_unique {p q : P} {t : ObjectFamily (constantColor d P) → ArrowUnit (A.cat d)}
    (v : CohomologyCat.Comparison (o.eval (constantColor d P) p) (o.eval (constantColor d P) q) t)
    (u : ∀ x : DecoratedTangle d, t (constantObject x P) = 1) (n : ObjectFamily
        (constantColor d P)) :
    t n = o.interval p q n := by
  obtain ⟨e, he, _⟩ := (o.eval_fullyFaithful (constantColor d P) p).arrowUnit_surj
    (i := n) (j := constantObject (n.get p) P) (representsIso_one.mpr rfl)
  exact mul_right_cancel ((v.natural_arrowUnit he).trans
    (by rw [u,← o.transport_constant p q (n.get p),← (o.via d p q).natural_arrowUnit he]))

lemma triangle (p q r : P) (n : ObjectFamily (constantColor d P)) :
    o.interval p q n * o.interval q r n = o.interval p r n :=
  o.interval_unique (p := p) (q := r) ((o.via d p q).trans (o.via d q r))
    (fun _ => by simp [o.transport_constant]) n

lemma interval_pull (r : Q ⟶ P) (p q : Q) (n : ObjectFamily (constantColor d P)) :
    o.interval p q (n.pull r) = o.interval (r p) (r q) n := by
  have v := (o.via d p q).pre (o.pull (constantColor d P) r)
  erw [o.eval_pull (constantColor d P) r p, o.eval_pull (constantColor d P) r q] at v
  exact o.interval_unique v (fun x => o.transport_constant p q x) n

end PrismExtension

variable {U : Signatures h} {T : Decorations U} {a b c : Color T P}

def Color.out (a : Color T P) : Color (allSignatures h) P :=
  ofSignatureFamily h P a.chamber a.pp

def ObjectFamily.out : ObjectFamily a ≃ ObjectFamily a.out where
  toFun n := ⟨n.get, n.pp⟩
  invFun n := ⟨n.get, n.pp⟩
  left_inv _ := rfl
  right_inv _ := rfl

def OperationFamily.out {ι : Type} {u : ι → Color T P} (f : OperationFamily u b) :
    OperationFamily (Color.out ∘ u) b.out :=
  plainOperationFamily f.op f.pp

def Unary.out (f : SpatialAlgebra.Unary a b) : SpatialAlgebra.Unary a.out b.out :=
  OperationFamily.out f

lemma Unary.out_id (a : Color T P) : (id a).out = Unary.id _ :=
  OperationFamily.ext (fun _ => rfl) rfl

lemma Unary.out_seq (f : SpatialAlgebra.Unary a b) (g : SpatialAlgebra.Unary b c) :
    (f.seq g).out = f.out.seq g.out :=
  OperationFamily.ext (fun _ => rfl) rfl

end

end OAI.Geometry.Skein.SpatialAlgebra
