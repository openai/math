module

public import OAI.DifferentialTopology.Handles.CrossSeam

/-! Comparing two surfaces assembled from disks and punctured tori. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

lemma LocalDiffeoAt.of_comp_localDiffeoAt {g : Y → Z} {f : X → Y} {x : X}
    (a : LocalDiffeoAt (g ∘ f) x) (b : LocalDiffeoAt f x) : LocalDiffeoAt g (f x) := by
 obtain ⟨p, j⟩ := b.inverseGerms
 exact (j.flip.localDiffeoAt.join (h := g ∘ f) (j.leftInverse_apply.symm ▸ a)).congrNear
      (j.rightInverseNear.mono fun _ e => congrArg g e.symm)

namespace Handles

namespace HandleSites

/-- Place C into D via z. -/
inductive InclusionRelation (C D : HandleSites) (z : ScaledDisk) : C.ambientSurface → D.ambientSurface → Prop where
  | city {x} (a : x ∈ C.planeChartSource) (b : z.parametrize x ∈ D.planeChartSource) : InclusionRelation C D z (C.planeInclusion x) (D.planeInclusion (z.parametrize x))
  | whisk {p t} (a : p ∈ C.sites) (b : z.compose p ∈ D.sites) (i : t ∈ torusChartSource) :
      InclusionRelation C D z (C.torusInclusion p t) (D.torusInclusion (z.compose p) t)

variable {C D : HandleSites} {z p : ScaledDisk} {x : ℂ} {t : twoTorus}

lemma InclusionRelation.reverse {v : C.ambientSurface} {w : D.ambientSurface}
    (a : InclusionRelation C D z v w) : InclusionRelation D C z.inverse w v := by
 cases a with
 | city i j =>
    simpa using InclusionRelation.city (z := z.inverse) j (by rwa [z.op_parametrize])
 | whisk i j u =>
    simpa using InclusionRelation.whisk (z := z.inverse) j (by rwa [z.op_compose]) u

lemma transverse_eq (a : x ∈ C.planeChartSource) (i : p ∈ C.sites) (j : z.compose p ∈ D.sites)
    (w : t ∈ torusChartSource)
    (e : C.planeInclusion x = C.torusInclusion p t) :
     D.planeInclusion (z.parametrize x) = D.torusInclusion (z.compose p) t := by
 obtain ⟨_, n, rfl, rfl⟩ := C.exists_seam_coordinates i a w e
 simpa using D.seam_identification j n

lemma InclusionRelation.unique_image {v : C.ambientSurface} {w u : D.ambientSurface}
    (a : InclusionRelation C D z v w) (b : InclusionRelation C D z v u) : w = u := by
 suffices ∀ {s}, InclusionRelation C D z s u → v = s → w = u from this b rfl

 clear b; intro s b
 rcases a with ⟨m, n⟩|⟨i, j, h⟩ <;>rcases b with ⟨a, k⟩|⟨c, d, g⟩ <;>intro q
 · cases C.diffeoOn_planeInclusion.injOn m a q; rfl
 · exact transverse_eq m c d g q
 · exact (transverse_eq a i j h q.symm).symm
 obtain ⟨rfl, rfl⟩ := C.torusInclusion_eq i c h g q
 rfl

variable (C D z)
open Classical in
def inclusion (v : C.ambientSurface) : D.ambientSurface :=
    if h :∃ w, InclusionRelation C D z v w then h.choose else D.sphereInclusion splitSphere.pole

def inclusionDomain : Set C.ambientSurface := {v |∃ w, InclusionRelation C D z v w}

variable {C z}

lemma InclusionRelation.embed {D v w} (a : InclusionRelation C D z v w) : C.inclusion D z v = w :=
 have h :∃ w, InclusionRelation C D z v w := ⟨_, a⟩
 (dite_eq_left h).trans (a.unique_image h.choose_spec).symm

lemma inclusion_planeInclusion (a : x ∈ C.planeChartSource)
    (b : z.parametrize x ∈ D.planeChartSource) :
    C.inclusion D z (C.planeInclusion x) = D.planeInclusion (z.parametrize x) :=
   (InclusionRelation.city a b).embed

lemma inclusion_torusInclusion (a : p ∈ C.sites) (b : z.compose p ∈ D.sites)
    (w : t ∈ torusChartSource) :
    C.inclusion D z (C.torusInclusion p t) = D.torusInclusion (z.compose p) t :=
   (InclusionRelation.whisk a b w).embed

lemma diffeoOn_inclusion (C D : HandleSites) (z : ScaledDisk) :
    DiffeoOn (C.inclusion D z) (C.inclusionDomain D z) := by
 constructor
 · rintro v ⟨w, j⟩
   cases j with
   | city a b =>
      apply LocalDiffeoAt.of_comp_localDiffeoAt _ (C.diffeoOn_planeInclusion.localDiffeoAt _ a)
      exact ((z.diffeo.localDiffeoAt _).join (D.diffeoOn_planeInclusion.localDiffeoAt _ b)).congrNear
         (((C.open_planeChartSource.eventually_mem a).and
            (z.continuous_parametrize.continuousAt.eventually (D.open_planeChartSource.eventually_mem b))).mono
            fun _ w => inclusion_planeInclusion D w.1 w.2)
   | whisk a b k =>
      apply LocalDiffeoAt.of_comp_localDiffeoAt _ ((C.diffeoOn_torusInclusion a).localDiffeoAt _ k)
      exact ((D.diffeoOn_torusInclusion b).localDiffeoAt _ k).congrNear ((open_torusChartSource.eventually_mem k).mono
          fun _ w => inclusion_torusInclusion D a b w)
 rintro x ⟨r, j⟩ y ⟨s, k⟩ h
 rw[j.embed, k.embed] at h
 subst s
 exact j.reverse.unique_image k.reverse

/-- A rescaling carrying the handle sites of C into those of D. -/
structure CompatibleSites (C D : HandleSites) (z : ScaledDisk) : Prop where
 sitesMapTo : ∀ p ∈ C.sites, z.compose p ∈ D.sites
 contained : MapsTo z.parametrize C.puncturedDisk D.puncturedPlane

variable {D}
namespace CompatibleSites

variable (a : CompatibleSites C D z)
include a

lemma diffeoOn_surface : DiffeoOn (C.inclusion D z) C.surface :=
 (C.diffeoOn_inclusion D z).mono <| by
   intro v i
   rcases C.mem_surface_iff.mp i with ⟨_, d, rfl⟩|⟨_, u, _, d, rfl⟩
   · exact ⟨_, InclusionRelation.city (C.puncturedDisk_subset_chart d) (D.puncturedPlane_subset_chart (a.contained d))⟩
   exact ⟨_, InclusionRelation.whisk u (a.sitesMapTo _ u) (puncturedTorus_subset_chart d)⟩

lemma inclusion_agrees_near_base (m:x∈C.puncturedDisk):
    C.inclusion D z∘C.planeInclusion=ᶠ[𝓝 x] D.planeInclusion∘z.parametrize :=
   ((C.open_planeChartSource.eventually_mem <| C.puncturedDisk_subset_chart m).and <|
      z.continuous_parametrize.continuousAt.eventually (D.open_planeChartSource.eventually_mem <| D.puncturedPlane_subset_chart <| a.contained m)).mono
      fun _ i => C.inclusion_planeInclusion D i.1 i.2

lemma inclusion_torusInclusion (u : p ∈ C.sites) (w : t ∈ torusChartSource) :
    C.inclusion D z (C.torusInclusion p t) = D.torusInclusion (z.compose p) t := C.inclusion_torusInclusion D u (a.sitesMapTo _ u) w

lemma image_surface_eq :
   C.inclusion D z '' C.surface =
      D.planeInclusion '' (z.parametrize '' C.puncturedDisk) ∪ ⋃p ∈ C.sites, D.torusInclusion (z.compose p) '' puncturedTorus := by
 rw[surface, handles, image_union, image_iUnion₂,←image_comp,←image_comp]

 congr 1
 · exact EqOn.image_eq (fun _ i => (a.inclusion_agrees_near_base i).eq_of_nhds)
 refine iUnion₂_congr fun _ h =>?_
 rw [←image_comp]
 exact EqOn.image_eq fun _ w => a.inclusion_torusInclusion h (puncturedTorus_subset_chart w)

lemma mapsTo_surface (m : MapsTo z.parametrize closedUnitDisk closedUnitDisk) : MapsTo
    (C.inclusion D z) C.surface D.surface := by
  intro v i
  rcases C.mem_surface_iff.mp i with ⟨x, w, rfl⟩|⟨p, u, t, h, rfl⟩
  · rw[C.inclusion_planeInclusion D (C.puncturedDisk_subset_chart w) (D.puncturedPlane_subset_chart (a.contained w))]
    exact D.plane_mem_surface ⟨m w.1, a.contained w⟩
  rw[a.inclusion_torusInclusion u (puncturedTorus_subset_chart h)]
  exact D.torus_mem_surface (a.sitesMapTo _ u) t h

omit a in
lemma compatible_of_image_eq (b : z.compose '' C.sites = D.sites) : CompatibleSites C D z where
 sitesMapTo p i := b ▸ mem_image_of_mem _ i
 contained _ w := by
   rw [puncturedPlane, D.remainingPlane_iff,← b]
   rintro _ ⟨p, i, rfl⟩
   suffices ∀ x, (z.compose p).inverse.parametrize (z.parametrize x) = p.inverse.parametrize x by
     rw [this]
     exact C.remainingPlane_iff.mp w.2 p i
   intro x
   apply (z.compose p).injective_parametrize; rw [ScaledDisk.parametrize_op, ScaledDisk.compose_parametrize, comp_apply, ScaledDisk.parametrize_op]

end CompatibleSites

end HandleSites

end Handles

end DifferentialTopology

end

end

end OAI
