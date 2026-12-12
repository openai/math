import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
Lifts of marked terms to an enhanced interpretation carry compatible arrows. Repeated lifting
controls the image of the comparison functor.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace EnhancedComparison

set_option backward.isDefEq.lazyProjDelta false

structure ForgetfulTheory (G : BareTheory) where
  dg {M : Manifold.Collars.CollaredPiece 2} (s : Background .lifted M) : CategoryTheory.BigradedDG.Morita.IndexedCategory (DecoratedTangle s)
  map {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} {a b : DecoratedTangle s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap ((dg s).homComplex a b) ((G.dg s.forget).homComplex a.forget b.forget)

variable {A : OrdinaryTheory} {T : TwistedTheory A} {G : BareTheory} {R : DenseEmbedding G A}
variable {s : Background .lifted M} {t : ∀ i, Background .lifted (L i)}

def ForgetfulTheory.FF (D : ForgetfulTheory G) (s : Background .lifted M) : Prop :=
  ∀ a b : DecoratedTangle s, Bijective (D.map (a := a) (b := b))

abbrev profile (a : DecoratedTangle s) := Site.weightZero s.forget ⟨a.forget⟩

structure Lift (T : TwistedTheory A) (s : Background .lifted M) where
  w : DecoratedTangle s
  x : ClosedTerm T.labels True (profile w)

def Lift.ReducesToTangle (z : Lift T s) : Prop :=
  ∃ d, Nonempty ((A.interpretation.category (profile z.w)).ShiftedIso
    (A.interpretation.eval (T.forgetfulLabels.closedTerm z.x)) (A.interpretation.eval (ClosedTerm.weightZero A.labels z.w.forget)) d)

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

structure PlacedLift (T : TwistedTheory A) (M : Manifold.Collars.CollaredPiece 2) where
  {chamber : Manifold.Collars.CollaredPiece 2}
  {site : Background .lifted chamber}
  item : Lift T site
  leg : Manifold.Collars.OrientedEmbedding chamber.inside M.inside

def PlacedLift.post (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (g : PlacedLift T M) :
    PlacedLift T N :=
  ⟨g.item, Manifold.Collars.OrientedEmbedding.comp g.leg e⟩

structure MarkedLift (T : TwistedTheory A) (s : Background .lifted M) extends Lift T s where
  marks : Set (PlacedLift T M)

def MarkedLift.actual (T : TwistedTheory A) (a : DecoratedTangle s) : MarkedLift T s :=
  ⟨⟨a, ClosedTerm.weightZero T.labels a.forget⟩,∅⟩

def MarkedLift.seed (z : Lift T s) : MarkedLift T s :=
  ⟨z, {⟨z, Manifold.Collars.OrientedEmbedding.refl _⟩}⟩

section
variable [Finite I] (f : Insertion t s) (big : NondegenerateInputs L M)
  (a : ∀ i, MarkedLift T (t i))

def weightZero :=
  Term.weightZero (g := True) T.labels (fun i => ⟨(a i).w.forget⟩)
    ⟨(f.insert (fun i => (a i).w)).forget⟩ f.forget big

def MarkedLift.liftOperation : MarkedLift T s :=
  ⟨⟨f.insert (fun i => (a i).w),
      (weightZero f big a).plug (fun i => (a i).x)⟩,
    ⋃ i, PlacedLift.post (f.placements i) '' (a i).marks⟩

def partialSubstitution (i : I) :=
  (weightZero f big a).partialSubstitution (fun i => (a i).x) i

end

lemma MarkedLift.ext {a b : MarkedLift T s} (w : a.w = b.w) (x : a.x = b.x)
    (marks : a.marks = b.marks) : a = b := by
  rcases a with ⟨⟨_, _⟩, _⟩; rcases b with ⟨⟨_, _⟩, _⟩
  cases w; cases x; cases marks; rfl

structure LiftRelation (D : ForgetfulTheory G) (T : TwistedTheory A) where
  Good {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} : MarkedLift T s → Prop
  carries {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} (a b : MarkedLift T s) : T.laurent.homology a.x b.x → Prop
  actual {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} (w : DecoratedTangle s) : Good (MarkedLift.actual T w)
  seed {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} (z : Lift T s) :
    D.FF s → z.ReducesToTangle → Good (MarkedLift.seed z)
  ff {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} {a b : MarkedLift T s} :
    D.FF s → Good a → Good b → ∀ f, carries a b f
  admissible {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} {a b : MarkedLift T s} {f} :
    carries a b f → Good a ∧ Good b
  comp {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} {a b c : MarkedLift T s} {f g} :
    carries a b f → carries b c g → carries a c (g ⋄ f)

def LiftRelation.routes {D : ForgetfulTheory G} (S : LiftRelation D T) (a b : MarkedLift T s)
    (u : Arrow T.laurent (profile a.w)) : Prop :=
  ∃ f, S.carries a b f ∧ u = T.laurent.arrow _ _ f

structure LiftCompatibility (D : ForgetfulTheory G)
    (H : LaurentExpansion R T) extends LiftRelation D T where
  preservesLift {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {s : Background .lifted M}
    {t : ∀ i, Background .lifted (L i)}
    (f : Insertion t s) (big : NondegenerateInputs L M) (a : ∀ i, MarkedLift T (t i)) :
    (∀ i, Good (a i)) → Good (MarkedLift.liftOperation f big a)
  carry {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {s : Background .lifted M}
    {t : ∀ i, Background .lifted (L i)}
    (f : Insertion t s) (big : NondegenerateInputs L M) (a b : ∀ i, MarkedLift T (t i)) (i : I)
    (rest : ∀ j, j ≠ i → a j = b j) (ok : ∀ j, Good (a j)) {u} :
    toLiftRelation.routes (a i) (b i) u →
      toLiftRelation.routes (MarkedLift.liftOperation f big a) (MarkedLift.liftOperation f big b)
        ((T.action true).applyContext (partialSubstitution f big a i) u)
  reads {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M} {x y : DecoratedTangle s}
    (u : T.laurentHom x.forget y.forget) :
    carries (MarkedLift.actual T x) (MarkedLift.actual T y) u →
      ∀ n : ℤ, H.expand u n ∈ range (D.map (a := x) (b := y))

end EnhancedComparison

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

namespace EnhancedComparison
open Set OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M : Manifold.Collars.CollaredPiece 2} {s : Background .lifted M}
variable {R : DenseEmbedding G A} {T : TwistedTheory A}

theorem Image_of_repeated_lift (D : ForgetfulTheory G) (H : LaurentExpansion R T)
    {x y : DecoratedTangle s}
    (P : T.integralHom x.forget y.forget → Prop)
    (peel : ∀ u, P u → ∃ (v : T.integralHom x.forget y.forget) (z : (D.dg s).cohomHom x y),
      P v ∧ T.localizeHom u = H.const (D.map z) + T.laurentPower _ (-1) ⋄ T.localizeHom v)
    (u : T.integralHom x.forget y.forget) (hu : P u)
    (n : ℤ) : H.expand (T.localizeHom u) n ∈ range (D.map (a := x) (b := y)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, - (k : ℤ) < n := ⟨(-n).toNat + 1, by omega⟩
  induction k generalizing u n with
  | zero =>
    rw [H.bound u (by omega : 0 < n)]
    exact ⟨0, map_zero _⟩
  | succ k ih =>
    obtain ⟨v, z, hv, e⟩ := peel u hu
    obtain ⟨g, hg⟩ := ih v hv (n - (-1)) (by omega)
    rw [e, map_add, H.single, H.expand_mul, H.laurentPower,
        Algebra.LaurentSeriesAtInfinity.add_eq, Algebra.LaurentSeriesAtInfinity.single_eq, Algebra.LaurentSeriesAtInfinity.single_convolution, Morita.id_cohomComp, ← hg]
    split
    · exact ⟨_, map_add ..⟩
    · rw [zero_add]; exact ⟨g, rfl⟩

end EnhancedComparison

end

end OAI.Geometry.Skein.WeightedTangle
