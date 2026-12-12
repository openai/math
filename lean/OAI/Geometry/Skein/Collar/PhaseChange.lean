import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
Relabeling under phase change agrees with its action on placements with a specified list of inputs.
-/

namespace OAI.Geometry.Skein.Collar.PhaseChange

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG

open EnhancedSewing

variable {h h' : PhaseMode} (s : PhaseChange h h')

lemma map_placement {x : TermContext (BoundaryColor h)} {a : BoundaryColor h}
    (t : Placement x.color a) :
    s.erased.functor.map (termArrow t.erase) = termArrow (s.placement t).format.erase :=
  Eq.symm <| (termArrow_eq ..).mpr <|
    Placement.format_maps s.erased (termArrow t.erase) (s.placement t)
      (s.placementClass_placement t).symm

private lemma heq_of {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (e : F = G)
    {x y} (f : x ⟶ y) : HEq (F.map f) (G.map f) := by cases e; rfl

variable {A : Type*} [SubstitutionSystem A] {p : A → BoundaryColor h} (R : SubstitutionMap p)

lemma nullary {c : A} (f : ctx⟦⟧ ⟶ ctx⟦c⟧)
    (t : Placement ctx⟦⟧.color (p c))
    (e : R.functor.map f = termArrow t.erase) :
    (R.follow s.erased).functor.map f = termArrow (s.placement t).format.erase := by
  trans s.erased.functor.map (R.functor.map f)
  · exact eq_of_heq (heq_of (R.follow_functor s.erased) f)
  · rw [e]
    exact s.map_placement (x := ctx⟦⟧) t

lemma binary {a b c : A} (f : ctx⟦a, b⟧ ⟶ ctx⟦c⟧)
    (t : Placement ctx⟦p a, p b⟧.color (p c))
    (e : R.functor.map f = termArrow t.erase) :
    (R.follow s.erased).functor.map f = termArrow (s.placement t).format.erase := by
  trans s.erased.functor.map (R.functor.map f)
  · exact eq_of_heq (heq_of (R.follow_functor s.erased) f)
  · rw [e]
    exact s.map_placement (x := ctx⟦p a, p b⟧) t

end

end OAI.Geometry.Skein.Collar.PhaseChange
