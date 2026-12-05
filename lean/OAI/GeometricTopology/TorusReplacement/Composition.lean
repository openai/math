module

public import OAI.GeometricTopology.CoreTwist.Tilt

namespace OAI

@[expose] public section

/-! Composition of replacements inside pairwise disjoint solid tori. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
open TorusSubdivision

variable {ι κ : Type} [Finite ι] [Finite κ]

namespace TorusReplacement
variable (L : TorusReplacement ι) (W : ι → TorusReplacement κ)

def compose : TorusReplacement (ι×κ) where
  e i:=L.e i.1 ∘ (W i.1).e i.2
  mapsTo_interior i := (L.mapsTo_interior i.1).comp (((W i.1).mapsTo_interior i.2).mono_right interior_subset)
  inj i := (L.inj i.1).comp ((W i.1).inj i.2)
      (((W i.1).mapsTo_interior i.2).mono_right interior_subset)
  cont i := (L.cont i.1).comp ((W i.1).cont i.2)
      (((W i.1).mapsTo_interior i.2).mono_right interior_subset)
  disjoint_images := by
    rintro ⟨i, u⟩ ⟨j, v⟩ n
    rw [onFun, disjoint_left]
    rintro _ ⟨x, b, rfl⟩ ⟨y, d, e⟩
    obtain ⟨rfl, f⟩ := L.jointly_injective i (interior_subset ((W _).mapsTo_interior u b))
       (interior_subset ((W _).mapsTo_interior v d)) e.symm
    exact n (congrArg _ ((W i).jointly_injective _ b d f).1)

include W in
omit [Finite ι] [Finite κ] in
lemma drilledTorus_compose_in : L.drilledTorus ⊆ (L.compose W).drilledTorus :=
  sdiff_subset_sdiff_right (iUnion_subset fun i => by
    rintro _ ⟨x, d, rfl⟩
    exact mem_iUnion.mpr ⟨i.1, _, (W i.1).mapsTo_interior i.2 (interior_subset d), rfl⟩)

omit [Finite ι] [Finite κ] in
lemma drilledTorus_local (i : ι) {x} (b : x ∈ solid) : L.e i x ∈
    (L.compose W).drilledTorus ↔ x ∈ (W i).drilledTorus := by
 constructor
 · intro h; refine ⟨b, fun u =>?_⟩
   obtain ⟨j, q, r, rfl⟩ := mem_iUnion.mp u
   exact h.2 (mem_iUnion.mpr ⟨(i, j), _, r, rfl⟩)
 intro h
 refine ⟨interior_subset (L.mapsTo_interior _ b), fun u =>?_⟩
 obtain ⟨⟨t, j⟩, q, r, e⟩ := mem_iUnion.mp u
 obtain ⟨rfl,n⟩:=L.jointly_injective _ (interior_subset ((W t).mapsTo_interior j (interior_subset r))) b e
 exact h.2 (mem_iUnion.mpr ⟨_, _, r, n⟩)

omit [Finite ι] [Finite κ] in
lemma drilledTorus_compose :
   (L.compose W).drilledTorus=L.drilledTorus ∪ ⋃i,L.e i '' (W i).drilledTorus:=by
 apply Subset.antisymm
 · intro y a
   by_cases k : y ∈⋃i, interiorImage (L.e i)
   · obtain ⟨i, x, p, rfl⟩ := mem_iUnion.mp k
     exact Or.inr (mem_iUnion.mpr ⟨_, _, (L.drilledTorus_local W i (interior_subset p)).mp a, rfl⟩)
   exact Or.inl ⟨a.1, k⟩
 exact union_subset (L.drilledTorus_compose_in W) (iUnion_subset fun i => by rintro _ ⟨x, u, rfl⟩; exact (L.drilledTorus_local W i u.1).mpr u)

omit [Finite ι] [Finite κ] in
lemma edgeAngles_and_charts_compose (u :∀ i x, (L.e i x).2 = x.2)
    (w :∀ i, (W i).HasEdgeAngles ∧ ∀ r, Nonempty (CoreParametrization ((W i).e r))) :
    (L.compose W).HasEdgeAngles ∧ ∀ j, Nonempty (CoreParametrization ((L.compose W).e j)) := by
 constructor
 · intro j
   change (∀ x ∈ solid, LowerEdgeAngle x.2 (L.e _ _).2) ∨
      (∀ x ∈ solid, UpperEdgeAngle x.2 (L.e _ _).2)
   simp_rw [u]
   exact (w j.1).1 j.2
 intro j
 exact ((w j.1).2 j.2).some.of_postcomposition ((L.cont _).mono interior_subset)
   ((L.mapsTo_interior _).mono_left interior_subset) ((L.inj _).mono interior_subset)
   (fun _ _ => rfl)

end TorusReplacement

end GeometricTopology

end

end

end OAI
