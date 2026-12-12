import OAI.CategoryTheory.DG.StrictMarks

/-!
A reflection carrying the negative cup marks to the positive marks induces a comparison natural
under marked equivalences.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

abbrev spacedReflection (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  (spacedLabelsRS h Y).oppositePull

namespace CupData
variable {S : CupData h Y}

structure ReflectionEquivalence {X : SpacedDiagram h Y} (a : S.SpacedObjects X)
    (f : (spacedReflection h Y).obj X ⟶ X) :
    Prop where
  we : WeakEq f
  hit (m) : (f.app _).obj ((neg a).mark m) = (pos a).mark m

namespace ReflectionEquivalence

variable {X X' : SpacedDiagram h Y} {a : S.SpacedObjects X} {b : S.SpacedObjects X'}
  {f : (spacedReflection h Y).obj X ⟶ X} {g : (spacedReflection h Y).obj X' ⟶ X'}
  (c : ReflectionEquivalence a f)

def bar : neg a ⟶ pos a := DiagramMarks.strict f c.we c.hit

def markedComparison (P : PointedHoms a) : MarkedComparison a :=
  ⟨P, ho c.bar⟩

variable {u : X ⟶ X'} (p : MarkedEquivalence a b u) (sq : f ≫ u = (spacedReflection h Y).map u ≫ g)

include c p sq

theorem next : ReflectionEquivalence b g where
  we := ((spacedLabelsRS h Y).homotopical_oppositePull p.we).right.mp (sq ▸ c.we.comp p.we)
  hit m := by
    rw [← p.hit_neg, ← p.hit_pos, ← c.hit]
    exact DGCat.obj_congr (congrArg (fun v => v.app (S.positiveObj m)) sq.symm) ((neg a).mark m)

theorem sends (d : ReflectionEquivalence b g) {P : PointedHoms a} {Q : PointedHoms b}
    (smoke : ∀ m, ((S.cospan m).map u).send (p.hit m) (P m) = Q m) :
    p.send (c.markedComparison P) = d.markedComparison Q := by
  refine p.sends smoke ?_
  dsimp only [markedComparison]
  rw [← ho_comp, ← ho_comp]
  refine congrArg ho (MarkedFamily.hom_ext sq.symm (fun m => ?_))
  rw [MarkedFamily.StrictMarks.comp_arrowUnit (f := p.negativeMap) (fun _ => rfl),
    MarkedFamily.StrictMarks.comp_arrowUnit (f := c.bar) (fun _ => rfl)]
  rfl

end ReflectionEquivalence

variable {X : UnspacedDiagram h Y} {a : S.UnspacedObjects X}

theorem color_lower (r : RepresentingSpan a) (m) :
    MarkedFamily.roofComponent (pullSpan r) m = MarkedFamily.roofComponent r m :=
  MarkedFamily.roofComponent_pre (f := restrictionIso a) (fun _ => rfl) _ m

end CupData
end Geometry.Skein.CupDescent

end

end OAI
