import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Disjoint placements push forward families of tangles with empty boundary labels and preserve the
vacuum.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.PhasedTangle Skein.EnhancedSewing Skein.FramedFamily Skein Skein.TangleCategory

abbrev closedSite (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) := site (nil h M)

abbrev ClosedLabels (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :=
  EnhancedSewing.PhasedTangle (nil h M)

variable {J : Type}
variable (h : PhaseMode) (M : J → Manifold.Collars.CollaredPiece 2)
  (N : Manifold.Collars.CollaredPiece 2)
variable (e : ∀ j, Manifold.Collars.OrientedEmbedding (M j).inside N.inside)

structure placedFamily (x : ∀ j, ClosedLabels h (M j)) (y : ClosedLabels h N) : Prop where
  frame (j) : pullFrame (Inner (M j)) (e j).f y.tangle.w = (x j).tangle.w
  phase (j) : y.phase ∘ (e j).f = (x j).phase
  off (z) : (∀ j, z ∉ range (e j).f) → y.tangle.w z = 0 ∧ y.phase z = 1

variable {h M N e} in
theorem placedFamily.unique {x y y'}
    (p : placedFamily h M N e x y)
    (q : placedFamily h M N e x y') : y = y' := by
  have h (z) : y.tangle.w z = y'.tangle.w z ∧ y.phase z = y'.phase z := by
    by_cases a : ∀ j, z ∉ range (e j).f
    · exact ⟨(p.off z a).1.trans (q.off z a).1.symm, (p.off z a).2.trans (q.off z a).2.symm⟩
    push Not at a
    obtain ⟨j, t, rfl⟩ := a
    exact ⟨(place_here (e j) t).cancel.mp (congrFun ((p.frame j).trans (q.frame j).symm) t),
      congrFun ((p.phase j).trans (q.phase j).symm) t⟩
  exact PhasedTangle.ext (funext fun z => (h z).1) (funext fun z => (h z).2)

variable (de : Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f)))

def placementSeed :
    InsertionSample (fun j => PhasedTangles.closedSite h (M j)) (PhasedTangles.closedSite h N) where
  placements := e
  disjoint_ranges := de
  inputs _ := decoratedTangle EnhancedSewing.emptyTangle
  output := decoratedTangle EnhancedSewing.emptyTangle
  frame _ := rfl

variable [Finite J]

def placement :
    Insertion (fun j => PhasedTangles.closedSite h (M j)) (PhasedTangles.closedSite h N) :=
  (placementSeed h M N e de).insertion

theorem placement_g : (placement h M N e de).gauges = 1 :=
  funext fun _ => div_eq_one.mpr rfl

theorem placement_vacuum :
    (placement h M N e de).insert (fun _ => decoratedTangle EnhancedSewing.emptyTangle) =
      decoratedTangle emptyTangle :=
  (placementSeed h M N e de).insert_inputs

def pushforward (x : ∀ j, ClosedLabels h (M j)) : ClosedLabels h N :=
  basedTangle _ ((placement h M N e de).insert fun j => decoratedTangle (x j))

theorem pushforward_vacuum :
    pushforward h M N e de (fun _ => EnhancedSewing.emptyTangle) = EnhancedSewing.emptyTangle :=
  congrArg (basedTangle _) (placement_vacuum h M N e de)

theorem pushforward_placedFamily (x) : placedFamily h M N e x (pushforward h M N e de x) where
  frame j := congrArg Field.frame ((placement ..).pull_insert (fun j => decoratedTangle (x j)) j)
  phase j := by
    have h :=
      congrArg Field.phase ((placement h M N e de).pull_insert (fun j => decoratedTangle (x j)) j)
    rw [placement_g] at h
    exact (div_one _).symm.trans h
  off z hz := by
    have p :=
      (placement h M N e de).insert_eq_off (fun j => decoratedTangle (x j))
        (fun _ => decoratedTangle EnhancedSewing.emptyTangle)
    rw [placement_vacuum] at p
    have q := p (show z ∉ _ from fun he =>
      (mem_iUnion.mp he).elim fun j hj => hz j hj)
    exact ⟨congrArg Fiber.frame q, congrArg Fiber.phase q⟩

variable {h M N e} in
theorem placedFamily.eq {x y} (p : placedFamily h M N e x y) : y = pushforward h M N e de x :=
  p.unique (pushforward_placedFamily ..)

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere
