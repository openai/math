import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
Boundary and background labels give the colors of the tangle operad. Forgetting the phase relates
the two kinds of labels.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function TangleCategory EnhancedSewing PhasedTangle
open scoped OAI.CategoryTheory.BigradedDG.Morita

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

/-- Erase phase of `PhasedPoints`. -/
def EnhancedSewing.PhasedPoints.forget {A : OpenManifold 2} (b : PhasedPoints h A) :
    PhasedPoints .bare A where
  points := b.points
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
  compactSupport := by simp
  emptyDecidable :=
    match b.emptyDecidable with
    | .isTrue e => .isTrue ⟨e.1,rfl⟩
    | .isFalse _ => Classical.propDecidable _

abbrev EnhancedSewing.PhasedSite.forget (s : PhasedSite h) : PhasedSite .bare :=
  ⟨s.piece, s.ends.forget⟩

structure TangleOperad.Color (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) where
  background : Background h M
  points : Option (PhasedPoints h M.bd)
  background_eq : ∀ b, points = some b → background = site ⟨M, b⟩

abbrev TangleOperad.Color.ofBackground (s : Background h M) : TangleOperad.Color h M :=
  ⟨s, none, by simp⟩

abbrev TangleOperad.Color.ofBoundary (s : PhasedSite h) : TangleOperad.Color h s.piece :=
  ⟨site s, some s.ends, fun _ e => by cases Option.some.inj e; rfl⟩

abbrev TangleOperad.Color.empty (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :=
  TangleOperad.Color.ofBoundary (nil h M)

abbrev TangleOperad.Color.forgetPhase (i : TangleOperad.Color h M) : TangleOperad.Color .bare M :=
  ⟨i.background.forget, i.points.map PhasedPoints.forget,
    fun _ e =>
    let ⟨_, eq, p⟩ := Option.map_eq_some_iff.mp e
    p ▸ congrArg Background.forget (i.background_eq _ eq)⟩

@[elab_as_elim]
def TangleOperad.Color.cases {P : TangleOperad.Color h M → Sort*}
    (twisted : ∀ s, P (TangleOperad.Color.ofBackground s))
    (legacy : ∀ b, P (TangleOperad.Color.ofBoundary ⟨M, b⟩))
    (i : TangleOperad.Color h M) : P i :=
  match i with
  | ⟨s,none,_⟩ => twisted s
  | ⟨_,some b,ok⟩ => have e := ok b rfl; by subst_vars; exact legacy _

structure TangleOperad where
  category {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : CategoryTheory.BigradedDG.Morita.BundledCategory
  closedUnderConesAndRetracts {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : (category i).IsComplete
  objectOfTangle {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color h M) : DecoratedTangle i.background → category i

  insertion {h : PhaseMode} {J : Type} [Finite J] {M : J → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, TangleOperad.Color h (M j)) (k : TangleOperad.Color h N) :
    Insertion (fun j => (i j).background) k.background → (∀ j, category (i j)) → category k
  forgetPhase {M : Manifold.Collars.CollaredPiece 2} (i : TangleOperad.Color .lifted M) : category i ⥤ₕ category i.forgetPhase

namespace TangleOperad

variable (F : TangleOperad)

abbrev nil (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) : CategoryTheory.BigradedDG.Morita.BundledCategory :=
  F.category (Color.empty h M)

abbrev objectOfBasedTangle {s : PhasedSite h} (a : EnhancedSewing.PhasedTangle s) :
    F.category (Color.ofBoundary s) :=
  F.objectOfTangle _ (decoratedTangle a)

abbrev shift (i : Color h M) : (F.category i).Shift := (F.closedUnderConesAndRetracts i).shift.some

variable {N : Manifold.Collars.CollaredPiece 2}

abbrev one (i : Color h M) (k : Color h N) (p : Unary i.background k.background)
    (x : F.category i) :
    F.category k :=
  F.insertion (fun _ => i) k p (fun _ => x)

end TangleOperad

end

end OAI.Geometry.Skein

/-! A condition on `TangleOperad` erasure in chambers with trivial compact cohomology in degrees
zero and one. -/

namespace OAI.Geometry.Skein.TangleOperad

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open EnhancedSewing

def ForgetFullyFaithful (F : TangleOperad) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (i : Color .lifted M),
    Subsingleton (Topology.HermitianLine.Hc M.inside.X 0) → Subsingleton
      (Topology.HermitianLine.Hc M.inside.X 1) →
    (F.forgetPhase i).underlying.FullyFaithful

end

end OAI.Geometry.Skein.TangleOperad
