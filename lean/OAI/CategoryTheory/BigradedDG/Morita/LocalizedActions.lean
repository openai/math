import OAI.CategoryTheory.BigradedDG.Morita.FunctorEquivalence
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility

/-!
Unary and binary actions compatible with polynomial localization extend to the perfect hull.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

attribute [local irreducible] Cochain.coh

namespace CategoryTheory.BigradedDG.Morita.PolynomialLocalization

variable {I J L L' : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {D : Set (PolynomialRing L)} {D' : Set (PolynomialRing L')}

/-- Provide a `BinaryLift` by giving its mix and descent path. -/
def liftBinary (H : PerfectHulls) (t : PolynomialLocalization A D) (u : PolynomialLocalization B D')
    {f} (F : Morita.QuasiFunctor (A ⊠ B) A f)
    (m : Morita.QuasiFunctor (t.target ⊠ u.target) t.target f)
    (p : ((t.map.tensor u.map).compose m).MarkedIso (F.compose t.map)) :
    BinaryLift H t u F :=
  let i := t.perfectHull H
  let j := u.perfectHull H
  have k : MoritaEquivalence (i.inclusionFunctor.tensor j.inclusionFunctor) :=
    MoritaEquivalence.tensor ⟨i.fullyFaithful, i.generates⟩ ⟨j.fullyFaithful, j.generates⟩
  let e :=
    H.extend (i.inclusionFunctor.tensor j.inclusionFunctor) ⟨_, m.compose i.inclusion⟩
      k.fullyFaithful k.generates i.perfect
  ⟨m, p, e.lift, ⟨e.comparison.symm⟩⟩

def liftUnary (H : PerfectHulls) (t : PolynomialLocalization A D)
    {f} (F : Morita.QuasiFunctor A A f) (m : Morita.QuasiFunctor t.target t.target f)
    (p : (t.map.compose m).MarkedIso (F.compose t.map)) :
    UnaryLift H t F :=
  let e := H.extendMap m
  ⟨m, p, e.lift, ⟨e.comparison.symm⟩⟩

end CategoryTheory.BigradedDG.Morita.PolynomialLocalization

namespace Geometry.ExoticSphere.SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory SlotActions

attribute [local irreducible] Morita.QuasiFunctor.compose

variable {F G : VertexDiagram} {f : F ⟶ G}

lemma IntertwinesActions.mix (H : Morita.PerfectHulls) {p : SlotSystem}
    {u : GeneratingComparisons F p.toSlotCategories}
    (shine : IntertwinesActions u p.toSlotOperations)
    (t : Localizations p) (m : LiftedComparisons f u t.localize)
    (sg : G.Segal) :
    ∃ a : LocalizedOperations H p, ∃ k : LiftedComparisons f u a.localize,
      IntertwinesActions k.localized a.localizedE := by
  choose turn tp tq using fun x => (shine.turn x).comparison m.S m.S (p.turn x).underlying
  obtain ⟨s, sp, sq⟩ := shine.stack.comparison m.S m.S m.S sg p.tensor.underlying
  choose leg lp lq using fun i d =>
    (shine.placement d).comparison (m.V i) m.S (m.V i) sg (p.leg d).underlying
  let a : LocalizedOperations H p := {
    toLocalizations := t
    turn x := t.slot.liftUnary H _ _ (tp x).some
    stack := t.slot.liftBinary H t.slot _ _ sp.some
    leg d := (t.vertex _).liftBinary H t.slot _ _ (lp _ d).some
  }
  exact ⟨a, m, tq, sq, fun d => lq _ d⟩

end Geometry.ExoticSphere.SlotAction

end

end OAI
