module

public import OAI.DifferentialTopology.Handles.SheetOrientations

namespace OAI

@[expose] public section

/-! Protected transverse square. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}[TopologicalSpace X][SmoothRetract X]
/-- A transverse square with a distinguished meridian loop. -/
structure TransverseMarker (U : Set X) (μ : X → coordinatePlane) (x : X) (S : Set X)
    (p : timeParameter → X) : Prop where

 containsCenter : x ∈ S
 puncturedSubset : S \ {x} ⊆ U
 compact : IsCompact S
 dimensionBound : CountablyParametrized 2 S
 continuousInto : ContinuousInto p (U ∩ S)
 loop : p 1 = p 0
 transportRelation :
   ∀ V, S \ {x} ⊆ V → DefiningSubmersion V μ x →
   ∀ {G : Type}[Group G] {H : (timeParameter → X) → G}, IsPathTransport V H → H p = 1 → LocallyTrivialHolonomy V H x

variable {U : Set X} {x : X} {μ : X → coordinatePlane} {W : Set X}

lemma DefiningSubmersion.exists_transverse_square (a : DefiningSubmersion U μ x)
    (d : localDim x = 4) (i : W ∈ 𝓝 x) :
   ∃ S p, TransverseMarker U μ x S p ∧ S ⊆ W := by
 obtain ⟨f, y, b⟩ := a.exists_local_section
 subst x
 obtain ⟨r, h, t⟩ := nhds_basis_closedBall.mem_iff.mp
   (b.smoothAt.eventually.and ((b.smoothAt.continuousAt.eventually (a.exterior_iff.and i)).and b.leftInverseNear))

 let A := closedBall (0 : coordinatePlane) r
 let S := f '' A
 let L := A \ {0}

 have s z (u : z ∈ A) : f z ∉ U ↔ z = 0 := (t u).2.1.1.trans (iff_of_eq
       (congr_arg (·= 0) (show μ (f z) = z from (t u).2.2)))
 have c : ContinuousOn f A := fun _ n => (t n).1.continuousAt.continuousWithinAt
 have v : MapsTo f L (U ∩ S) := fun z m =>
     ⟨not_not.mp fun u => m.2 ((s z m.1).mp u),
       ⟨_, m.1, rfl⟩⟩

 have j : PuncturedRectangle L {0} (centeredInterval (0 : coordinatePlane).1 r h) (centeredInterval (0 : coordinatePlane).2 r h) := by
    constructor
    · simp[openRectangle, round_interior, h]
    rw[rectangle_round]
    exact fun _ p => ⟨p.1, by simpa using p.2⟩

 have e := rectangleLoop_rescaleSquare 0 h
 have a₁ : ContinuousInto (localSquareLoop 0 r) L := by rw [localSquareLoop, e]; exact j.admissibleBoundary.compactOpenNhds
 refine ⟨S, f ∘ localSquareLoop 0 r,
    ⟨⟨0, mem_closedBall_self h.le, rfl⟩,
      ?_,
      (isCompact_closedBall ..).image_of_continuousOn c,
      countablyParametrized_source _ (fun _ u => (t u).1) (fun z _ => le_of_eq (localDim_coordinatePlane z)),
      a₁.comp (c.mono sdiff_subset) v,
      congr_arg f (localSquareLoop_closed _),?_⟩,
      image_subset_iff.mpr fun _ u => (t u).2.1.2⟩

 · rintro _ ⟨⟨z, m, rfl⟩, u⟩
   exact (v ⟨m, fun w => u (congr_arg f (mem_singleton_iff.mp w))⟩).1
 intro V v₂ w G _ H k l
 have n := k.pullback (c.mono (sdiff_subset (t := {0}))) (show MapsTo f L V from fun z u =>
     v₂ ⟨(v u).2, fun e => a.notMem (e ▸ (v u).1)⟩)
 obtain ⟨_, _, _, _, u, p⟩ := w.exists_patchInverse d
 refine p.locallyTrivialHolonomy k u w.notMem b.smoothAt ((LocalDiffeoAt.id _).congrNear b.leftInverseNear)
    (Eventually.frequently ?_)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds]
    with t (ht : 0<t) v
 obtain ⟨g, _, m⟩ := contour_transportValue n j t ht
    (by rw[rectangle_round]; exact closedBall_subset_closedBall v)
 rw [←rectangleLoop_val n j.admissibleBoundary,←e] at m
 exact (MulAut.conj g).injective (m.symm.trans (l.trans (map_one _).symm))

end DifferentialTopology.Handles

end

end

end OAI
