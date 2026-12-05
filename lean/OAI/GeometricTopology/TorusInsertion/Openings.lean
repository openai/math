module

public import OAI.GeometricTopology.TorusReplacement.Composition
public import OAI.GeometricTopology.TorusInsertion.Scales

namespace OAI

@[expose] public section

/-! Charts for the parent torus and the child openings. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision
open TorusEmbedding (circleEquiv squareHomeomorph)
open DifferentialTopology
open DifferentialTopology.Handles (HandleSites ScaledDisk TorusFactor puncturedTorus puncturedTorus_subset_chart diskInTorus)
open scoped CircleHomeomorphism

variable (C : HandleSites)
abbrev boundaryProduct := C.ambientSurface × SquareBoundary
abbrev angleMaps := ↥C.sites → TorusFactor → DifferentialTopology.unitCircle → DifferentialTopology.unitCircle

variable {C} {δ ρ : ℝ}

def baseChart (C : HandleSites) : ℂ × SquareBoundary → boundaryProduct C :=
    Prod.map C.planeInclusion id
def outerBoundary (C : HandleSites) : Set (boundaryProduct C) :=
    (C.planeInclusion '' C.puncturedDisk) ×ˢ univ
def insertionChart (p : C.sites) : modelSpace → boundaryProduct C :=
    Prod.map (C.torusInclusion p.val) id

abbrev commonRegion : Set modelSpace := puncturedTorus ×ˢ univ

lemma hike_thin {p t : C.sites} {x y : modelSpace} (u : x ∈ commonRegion) (v : y ∈ commonRegion)
    (e : insertionChart p x = insertionChart t y) :
   p = t ∧ x = y :=
  have b := C.torusInclusion_eq p.prop t.prop (puncturedTorus_subset_chart u.1) (puncturedTorus_subset_chart v.1) (congr_arg Prod.fst e)
  ⟨Subtype.ext b.1, Prod.ext b.2 (congr_arg (Prod.snd (α := C.ambientSurface)) e)⟩

lemma hike_cont (p : C.sites) : ContinuousOn (insertionChart p) commonRegion :=
 ((C.diffeoOn_torusInclusion p.prop).cont.comp continuous_fst.continuousOn (fun _ i => puncturedTorus_subset_chart i.1)).prodMk
     continuous_snd.continuousOn
lemma city_cont (C : HandleSites) : ContinuousOn (baseChart C) (C.puncturedDisk ×ˢ univ) :=
  (C.diffeoOn_planeInclusion.cont.comp continuous_fst.continuousOn (fun _ i => C.puncturedDisk_subset_chart i.1)).prodMk
     continuous_snd.continuousOn
lemma city_inj (C : HandleSites) : InjOn (baseChart C) (C.puncturedDisk ×ˢ univ) :=
 fun _ a _ b e => Prod.ext (C.diffeoOn_planeInclusion.injOn (C.puncturedDisk_subset_chart a.1) (C.puncturedDisk_subset_chart b.1) (congr_arg Prod.fst e)) (congr_arg (Prod.snd (α := C.ambientSurface)) e)

variable (s : ValidScales δ ρ) (f : angleMaps C)

def childChart (i : C.Outlet) (x : SquareBoundary) (z : ℂ) : boundaryProduct C :=
    insertionChart i.1 (twistedChildChart s (f i.1) i.2 x z)

def childInterior (i : C.Outlet) : Set (boundaryProduct C) :=
    {a|∃ x : SquareBoundary,∃ z, ‖z‖<1 ∧ childChart s f i x z = a}

def attachingMaps (rotation : CircleHomeomorphism) : AttachingMaps C.Outlet (boundaryProduct C) where
   boundarySet := C.surface ×ˢ univ \ ⋃i, childInterior s f i
   outerMap x y := (C.planeInclusion (circleEquiv x).val, rotation y)
   innerMaps i x y := childChart s f i x (circleEquiv y).val

lemma candle_thin {i j : C.Outlet} {x y z w} (u :‖z‖ ≤ 1) (v :‖w‖ ≤ 1)
    (a : childChart s f i x z = childChart s f j y w) :
   i = j ∧ x = y ∧ z = w := by
   obtain ⟨e, q⟩ := hike_thin (x := twistedChildChart s (f i.1) i.2 x z)
      ⟨(twistedChart_est s _ _ _ u).1, trivial⟩ ⟨(twistedChart_est s _ _ _ v).1, trivial⟩ a
   rw[e] at q
   obtain ⟨t, l⟩ := twistedChart_unique s u v q
   exact ⟨Prod.ext e t, l⟩

lemma candle_in {z} (u :‖z‖ ≤ 1) (i : C.Outlet) (x) :
   (childChart s f i x z).1 ∈ C.handles := mem_iUnion₂.mpr
   ⟨_, i.1.prop, _, (twistedChart_est s _ _ _ u).1, rfl⟩

lemma child_notMem_boundary {i x z} (u :‖z‖ ≤ 1) : childChart s f i x z ∉ outerBoundary C := by
 rintro ⟨⟨y, d, t⟩,-⟩
 obtain ⟨v, h, e, k⟩ := C.exists_circle_coordinates i.1.prop d.2 (twistedChart_est s _ _ _ u).1 t
 exact (twistedChart_est s _ _ _ u).2 v (DifferentialTopology.Handles.mem_unitCircleSet.mp h).le k

lemma base_lip (R) : outerBoundary C ⊆ (attachingMaps s f R).boundarySet := by
 intro x d; refine ⟨⟨Or.inl d.1, trivial⟩, fun u =>?_⟩
 obtain ⟨i, g, z, h, rfl⟩ := mem_iUnion.mp u
 exact child_notMem_boundary s f h.le d

def localBoundary (p : C.sites) := (twistedAttachments s (f p)).boundarySet
lemma boundary_subset (p) : localBoundary s f p ⊆ commonRegion := by
 rw[localBoundary, lip_ink]; exact sdiff_subset
lemma knob_lip (R p) : MapsTo (insertionChart p) (localBoundary s f p)
    (attachingMaps s f R).boundarySet := by
 intro g q
 let m := boundary_subset s f p q
 refine ⟨⟨C.torus_mem_surface p.prop _ m.1, trivial⟩, fun u =>?_⟩
 obtain ⟨⟨t, r⟩, a, z, h, e⟩ := mem_iUnion.mp u
 obtain ⟨rfl, k⟩ := hike_thin ⟨(twistedChart_est s _ _ _ h.le).1, trivial⟩ m e
 rw[localBoundary, lip_ink] at q
 exact q.2 (mem_iUnion.mpr ⟨_, a, _, h, k⟩)

lemma boundary_decomposition (R) :
 (attachingMaps s f R).boundarySet = outerBoundary C ∪ ⋃p, insertionChart p '' localBoundary s f p := by
 apply Subset.antisymm
 · intro x e
   rcases C.mem_surface_iff.mp e.1.1 with b| ⟨p, q, t, k, w⟩
   · exact Or.inl ⟨b, trivial⟩

   refine Or.inr (mem_iUnion.mpr ⟨⟨_, q⟩, (t, x.2),?_, Prod.ext w rfl⟩)
   rw[localBoundary, lip_ink]
   refine ⟨⟨k, trivial⟩, fun y =>?_⟩
   obtain ⟨r, a, z, u, b⟩ := mem_iUnion.mp y
   exact e.2 (mem_iUnion.mpr
    ⟨(⟨_, q⟩, r), a, z, u, (congr_arg (insertionChart ⟨_, q⟩) b).trans (Prod.ext w rfl)⟩)
 exact union_subset (base_lip s f R) (iUnion_subset fun p => (knob_lip s f R p).image_subset)

end GeometricTopology.TorusInsertion

end

end

end OAI
