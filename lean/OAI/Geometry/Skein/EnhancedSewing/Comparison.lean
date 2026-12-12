import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation
import OAI.Geometry.Skein.SewingOperations

/-!
A comparison with local tangle categories transports isomorphisms and actions in either slot of a
binary operation.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open TangleCategory _root_.OAI.Geometry.Skein.PhasedTangle CylinderMovie OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode}

structure PhasedComparison (R : PhasedCategories) (A : CylinderAlgebra h) where
  toLocal {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} : Morita.CohomologyMap ((R.C s).homComplex x y)
    ((A.cat (site s)).homComplex (decoratedTangle x) (decoratedTangle y))
  bij {s : PhasedSite h} (x y : EnhancedSewing.PhasedTangle s) : Function.Bijective (toLocal (x := x) (y := y))
  one {s : PhasedSite h} (x : EnhancedSewing.PhasedTangle s) : toLocal ((R.C s).one x) = A.one (decoratedTangle x)
  mul {s : PhasedSite h} {x y z : EnhancedSewing.PhasedTangle s} (a : (R.C s).cohomHom y z) (b : (R.C s).cohomHom x y) :
    toLocal (a ⋄ b) = toLocal a ⋄ toLocal b
  send {s t : PhasedSite h} (p : UnaryOp s t) {x y} (a : (R.C s).cohomHom x y) :
    toLocal ((R.one p).mapCohomology a) = A.send (phasedUnary p) (toLocal a)
  send₂ {s t u : PhasedSite h} (p : BinaryOp s t u) {x y i j}
      (a : (R.C s).cohomHom x y) (b : (R.C t).cohomHom i j) :
    toLocal ((R.binaryOp p).mapCohomology (i := (x, i)) (i' := (y, j)) (Morita.crossProduct a b)) =
      A.send₂ (phasedBinary p) (toLocal a) (toLocal b)

namespace PhasedComparison

def Reflects {R : PhasedCategories} {A : CylinderAlgebra h} (L : PhasedComparison R A)
    (G : Reflection A) :
    Prop :=
  ∀ {s : PhasedSite h} {x y} (a : (R.C s).cohomHom x y),
    L.toLocal (s := s.minus) (x := y.minus) (y := x.minus) ((R.rev s).mapCohomology a) =
      G.map (L.toLocal a)

end PhasedComparison

namespace PhasedComparison
variable {R : PhasedCategories} {A : CylinderAlgebra h} (L : PhasedComparison R A)
variable {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}

def fromLocal :
    Morita.CohomologyMap ((A.cat (site s)).homComplex (decoratedTangle x) (decoratedTangle y))
      ((R.C s).homComplex x y) :=
  L.toLocal.inv (L.bij x y)

lemma toLocal_fromLocal (a : A.Hom (decoratedTangle x) (decoratedTangle y)) :
    L.toLocal (L.fromLocal a) = a :=
  L.toLocal.apply_inv _ a

def fromLocalIso (e : Morita.CohomologyIso (A.cat (site s)) (decoratedTangle x)
      (decoratedTangle y)) :
    Morita.CohomologyIso (R.C s) x y where
  val := L.fromLocal e.val
  degree := L.fromLocal.map_degree e.degree
  inv := L.fromLocal e.inv
  inv_degree := L.fromLocal.map_degree e.inv_degree
  inverse_laws := by
    constructor
    · apply (L.bij y y).injective
      rw [L.mul, L.toLocal_fromLocal, L.toLocal_fromLocal, L.one]
      exact e.inverse_laws.1
    · apply (L.bij x x).injective
      rw [L.mul, L.toLocal_fromLocal, L.toLocal_fromLocal, L.one]
      exact e.inverse_laws.2

def transportIso (j : ObjectPath (decoratedTangle x) (decoratedTangle y)) :
    Morita.CohomologyIso (R.C s) x y :=
  L.fromLocalIso (A.iso j)

lemma toLocal_transportIso (j : ObjectPath (decoratedTangle x) (decoratedTangle y)) :
    L.toLocal (L.transportIso j).val = A.trace j :=
  L.toLocal_fromLocal _

end PhasedComparison

end

end OAI.Geometry.Skein.EnhancedSewing

/-! Freezing either factor. -/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TangleCategory _root_.OAI.Geometry.Skein.PhasedTangle CylinderMovie OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {s t u : PhasedSite h}

def BinaryOp.slotL (d : BinaryOp s t u) (b : EnhancedSewing.PhasedTangle t) : UnaryOp s u :=
  PhasedTangle.asPhasedUnary s u (CylinderMovie.slotL (PhasedTangle.phasedBinary d) (decoratedTangle b)) rfl

def BinaryOp.slotR (d : BinaryOp s t u) (a : EnhancedSewing.PhasedTangle s) : UnaryOp t u :=
  PhasedTangle.asPhasedUnary t u (CylinderMovie.slotR (PhasedTangle.phasedBinary d) (decoratedTangle a)) rfl

namespace PhasedComparison
variable {R : PhasedCategories} {A : CylinderAlgebra h} (L : PhasedComparison R A)
include L

lemma freezeL (d : BinaryOp s t u) {x y} (f : (R.C s).cohomHom x y)
    (b : EnhancedSewing.PhasedTangle t) :
    (R.binaryOp d).mapCohomology₂ f ((R.C t).one b) = (R.one (d.slotL b)).mapCohomology f := by
  apply (L.bij (d.obj x b) (d.obj y b)).injective
  refine (L.send₂ d f ((R.C t).one b)).trans
    (Eq.trans ?_ (L.send (d.slotL b) f).symm)
  refine (congrArg (fun g => A.send₂ (phasedBinary d)
    (p := decoratedTangle x) (q := decoratedTangle y) (u := decoratedTangle b) (v := decoratedTangle b) (L.toLocal f) g) (L.one b)).trans ?_
  exact A.send₂_one (phasedBinary d)
    (p := decoratedTangle x) (q := decoratedTangle y) (L.toLocal f) (decoratedTangle b)

lemma freezeR (d : BinaryOp s t u) (a : EnhancedSewing.PhasedTangle s) {x y}
    (f : (R.C t).cohomHom x y) :
    (R.binaryOp d).mapCohomology₂ ((R.C s).one a) f = (R.one (d.slotR a)).mapCohomology f := by
  apply (L.bij (d.obj a x) (d.obj a y)).injective
  refine (L.send₂ d ((R.C s).one a) f).trans
    (Eq.trans ?_ (L.send (d.slotR a) f).symm)
  refine (congrArg (fun g => A.send₂ (phasedBinary d)
    (p := decoratedTangle a) (q := decoratedTangle a) (u := decoratedTangle x) (v := decoratedTangle y) g (L.toLocal f)) (L.one a)).trans ?_
  exact A.one_send₂ (phasedBinary d)
    (u := decoratedTangle x) (v := decoratedTangle y) (decoratedTangle a) (L.toLocal f)

end PhasedComparison

end

end OAI.Geometry.Skein.EnhancedSewing

/-! Functoriality for unary placements, reflection, motion on H. -/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory OAI.Geometry.Skein.PhasedTangle CylinderMovie OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
variable {h : PhaseMode} {s t u : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}

namespace UnaryOp

def self (s : PhasedSite h) := asPhasedUnary s s (selfOp _) rfl

def comp (p : UnaryOp s t) (q : UnaryOp t u) : UnaryOp s u :=
  asPhasedUnary _ _ (nest (phasedUnary q) (phasedUnary p)) (by
    funext _ _
    change (1 : Circle) * 1 = _
    exact mul_one _)

lemma op_comp (p : UnaryOp s t) (q : UnaryOp t u) :
    phasedUnary (p.comp q) = nest (phasedUnary q) (phasedUnary p) :=
  phasedUnary_asPhasedUnary ..

end UnaryOp

abbrev PhasedSite.orientation (s : PhasedSite h) := Orientation.Field s.piece.body.inner.domain

abbrev OppositeOrientation (s : PhasedSite h) (d : s.orientation) :=
  s.piece.cell.orientation.neg = d

variable {d : s.orientation} {e : t.orientation}

lemma OppositeOrientation.back (h : OppositeOrientation s d) :
    OppositeOrientation (s.orient d) s.piece.cell.orientation := by
  cases h
  exact s.piece.cell.orientation.neg_neg

private def reorientObject {s : PhasedSite h} (d : s.orientation) (a : s.site.obj) :
    (s.orient d).site.obj :=
  ⟨a.w, a.neat, a.collar, a.relCompact⟩

private def restoreOrientation {s : PhasedSite h} (d : s.orientation) (a : (s.orient d).site.obj) :
    s.site.obj :=
  reorientObject (s := s.orient d) _ a

abbrev returnPhasedTangle {s : PhasedSite h} (d : s.orientation)
    (x : EnhancedSewing.PhasedTangle (s.orient d)) :
    EnhancedSewing.PhasedTangle s :=
  PhasedTangle.orient (s := s.orient d) _ x

/-- Both orientations negative. -/
def UnaryOp.reorient (p : UnaryOp s t) (h : OppositeOrientation s d) (k : OppositeOrientation t e) :
    UnaryOp (s.orient d) (t.orient e) where
  underlying :=
    { s := ⟨p.embedding.f, by cases h; cases k; exact p.embedding.preservesOrientation.neg, p.embedding.inj⟩
      obj a := reorientObject e (p.underlying.obj (restoreOrientation d a))
      inner a := p.underlying.inner (restoreOrientation d a)
      outside a b := p.underlying.outside (restoreOrientation d a) (restoreOrientation d b) }
  phaseData a :=
    let b := p.phaseData (returnPhasedTangle d a)
    ⟨b.phase, b.compatiblePhase, b.collar, b.compactSupport⟩
  «over» a := p.over (returnPhasedTangle d a)
  out a b := p.out (returnPhasedTangle d a) (returnPhasedTangle d b)

def PhasedCategories.reorientToOpposite (R : PhasedCategories) (h : OppositeOrientation s d) :
    Morita.QuasiFunctor (R.C s) (R.C (s.orient d)).op (PhasedTangle.orient d) :=
  let F := fun d => Morita.QuasiFunctor (R.C s) (R.C (s.orient d)).op (PhasedTangle.orient d)
  Eq.mp (congrArg F h) (R.rev s)

lemma PhasedCategories.reorientToOpposite_ff (R : PhasedCategories) (h : OppositeOrientation s d) :
    (R.reorientToOpposite h).FullyFaithful := by
  cases h; exact R.revFF s

namespace PhasedComparison
variable {R : PhasedCategories} {A : CylinderAlgebra h} (L : PhasedComparison R A)
include L

lemma self (a : (R.C s).cohomHom x y) :
    (R.one (.self s)).mapCohomology a = a := by
  apply (L.bij x y).injective
  exact (L.send (.self s) a).trans (A.self (L.toLocal a))

private lemma across {F G : Unary (site s) (site t)} (e : F = G) (a : (R.C s).cohomHom x y) :
    A.send F (L.toLocal a) =
      castHom (congrArg (applyUnary · (decoratedTangle x)) e.symm)
        (congrArg (applyUnary · (decoratedTangle y)) e.symm)
        (A.send G (L.toLocal a)) := by
  cases e; rfl

lemma followed (p : UnaryOp s t) (q : UnaryOp t u) (a : (R.C s).cohomHom x y) :
    (R.one (p.comp q)).mapCohomology a = (R.one q).mapCohomology ((R.one p).mapCohomology a) := by
  apply (L.bij ((p.comp q).obj x) ((p.comp q).obj y)).injective
  refine (L.send (p.comp q) a).trans (Eq.trans ?_ (L.send q ((R.one p).mapCohomology a)).symm)
  rw [L.send p]
  exact (L.across (p.op_comp q) a).trans (A.nested (phasedUnary p) (phasedUnary q) (L.toLocal a))

variable {L} {G : Reflection A}

lemma Reflects.reorientToOpposite (r : L.Reflects G) (p : UnaryOp s t) (h : OppositeOrientation s d)
    (k : OppositeOrientation t e)
    (a : (R.C s).cohomHom x y) :
    (R.reorientToOpposite k).mapCohomology ((R.one p).mapCohomology a) =
      (R.one (p.reorient h k)).mapCohomology
        (i := y.orient d) (i' := x.orient d) ((R.reorientToOpposite h).mapCohomology a) := by
  cases h
  cases k
  apply (L.bij (s := t.minus) (p.obj y).minus (p.obj x).minus).injective
  refine (r ((R.one p).mapCohomology a)).trans
    (Eq.trans ?_ (L.send (p.reorient rfl rfl) (x := y.minus) (y := x.minus) ((R.rev s).mapCohomology a)).symm)
  rw [L.send]
  exact (G.send (phasedUnary p) (L.toLocal a)).trans (congrArg
    (A.send (phasedUnary p).opposite (x := (decoratedTangle y).opposite) (y := (decoratedTangle x).opposite)) (r a).symm)

variable (L)

def isotopyIso {p q : UnaryOp s t} (r : OperationPath (phasedUnary p) (phasedUnary q))
    (x : EnhancedSewing.PhasedTangle s) :
    Morita.CohomologyIso (R.C t) (p.obj x) (q.obj x) :=
  L.transportIso (r.onAct (decoratedTangle x))

lemma natural {p q : UnaryOp s t} (r : OperationPath (phasedUnary p) (phasedUnary q))
    (a : (R.C s).cohomHom x y) :
    (L.isotopyIso r y).val ⋄ (R.one p).mapCohomology a = (R.one q).mapCohomology a ⋄
      (L.isotopyIso r x).val := by
  apply (L.bij (p.obj x) (q.obj y)).injective
  rw [L.mul, L.mul, L.send, L.send, isotopyIso, isotopyIso, L.toLocal_transportIso,
      L.toLocal_transportIso]
  exact A.natural r (L.toLocal a)

lemma fixed {j : ObjectPath (decoratedTangle x) (decoratedTangle y)} (e : y = x)
    (h : ∀ t ∈ unitIntervalSet, j.curve t = decoratedTangle x) :
    castHom (D := R.C s) (i := x) rfl e (L.transportIso j).val = (R.C s).one x := by
  cases e
  rw [castHom_rfl]
  apply (L.bij _ _).injective
  rw [L.toLocal_transportIso, L.one, CylinderAlgebra.one, ← A.constant]
  exact A.agrees (fun _ ht => h _ ht)

lemma stationary {p q : UnaryOp s t} (r : OperationPath (phasedUnary p) (phasedUnary q))
    (ex : q.obj x = p.obj x) (ey : q.obj y = p.obj y)
    (hx : ∀ t ∈ unitIntervalSet, applyUnary (r.curve t) (decoratedTangle x) =
        decoratedTangle (p.obj x))
    (hy : ∀ t ∈ unitIntervalSet, applyUnary (r.curve t) (decoratedTangle y) =
        decoratedTangle (p.obj y))
    (a : (R.C s).cohomHom x y) :
    castHom ex ey ((R.one q).mapCohomology a) = (R.one p).mapCohomology a := by
  have e := congrArg (castHom (D := R.C t) (i := p.obj x) rfl ey) (L.natural r a)
  rw [castHom_mul _ rfl, castHom_mul _ ex, isotopyIso, isotopyIso, L.fixed ey hy,
    L.fixed ex hx, castHom_rfl, Morita.id_cohomComp, Morita.cohomComp_id] at e
  exact e.symm

end PhasedComparison

end

end OAI.Geometry.Skein.EnhancedSewing
