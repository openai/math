import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
An adjunction to the opposite category turns a left module into a right module and transports its
distinguished class.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

/-- Read a left B-module reflected as a right A-module. -/
structure CategoryTheory.BigradedDG.Morita.OppositeAdjunction (A : Morita.IndexedCategory I)
    (B : Morita.IndexedCategory J) (f : I → J) where
  functor : Morita.QuasiFunctor A B.op f
  rightAdjoint : Morita.RightAdjoint functor

namespace CategoryTheory.BigradedDG.Morita.OppositeAdjunction
variable {f : I → J} (V : OppositeAdjunction A B f)

abbrev pullRight (H : Morita.LeftModule B) : Morita.RightModule A :=
  oppositeModule H ⊚ V.rightAdjoint.bimodule

abbrev pullPointedRight {i} (H : PointedLeftModule B (f i)) : PointedRightModule A i :=
  H.oppositeModule.comp ⟨_, _, V.rightAdjoint.generator_gr i⟩

variable (H : Morita.LeftModule B) {i i' : I}

def pullClass : CohomologyMap (H.c (f i) ()) ((V.pullRight H).c () i) :=
  (CohomologyMap.atRight (Bimodule.insertPair ..) (V.rightAdjoint.generator_gr i)).comp
    (oppositeClass H)

theorem pullClass_action (a : A.cohomHom i i')
    {b : B.cohomHom (f i') (f i)} {x : H.cohomology (f i') ()} {g h}
    (hb : Homogeneous g b) (hx : Homogeneous h x)
    (e : V.functor.mapCohomology a = opposite B b) :
    V.pullClass H x ◁ a = koszulSign h g • V.pullClass H (b ▷ x) := by
  change (oppositeClass H x ⋈ V.rightAdjoint.generator i') ◁ a =
    _ • (oppositeClass H (b ▷ x) ⋈ V.rightAdjoint.generator i)
  rw [barPairing_rightAction, ← V.rightAdjoint.generator_turn, e, ← barPairing_balance,
    oppositeClass_action hb hx, map_smul, LinearMap.smul_apply, koszulSign_comm]

end CategoryTheory.BigradedDG.Morita.OppositeAdjunction

namespace Geometry.Skein.EnhancedSewing
open TangleCategory Manifold.Cutting

variable {r : PhasedCategories} {h : PhaseMode} (u : Sewing r) (s : PhasedSite h)

def Sewing.orientationReversal (d : Orientation.Field s.piece.body.inner.domain)
    (e : d = s.piece.cell.orientation.neg) :
    Morita.OppositeAdjunction (r.C s) (r.C (s.orient d)) (PhasedTangle.orient d) := by
  subst d
  exact ⟨r.rev s, u.reversalAdjoint s⟩

theorem Sewing.turn_eval {K : BallOperations} (R : FilmEvaluation K r)
    (d : Orientation.Field s.piece.body.inner.domain) (e : d = s.piece.cell.orientation.neg)
    {a b : PhasedTangle s} (p : PhasedFilm K a b)
    (q : PhasedFilm K (b.orient d) (a.orient d))
    (hp : p.MapsTo q (revTime s)) :
    (u.orientationReversal s d e).functor.mapCohomology (R.eval p) =
      Morita.opposite _ (R.eval q) := by
  subst d
  exact (R.turn p q hp).symm

end Geometry.Skein.EnhancedSewing

end

end OAI
