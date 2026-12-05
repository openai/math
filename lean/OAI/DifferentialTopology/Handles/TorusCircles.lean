module

public import OAI.DifferentialTopology.Handles.MoveOutlets

namespace OAI

@[expose] public section

/-! The two circles. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

inductive TorusFactor
| first -- goes in first coordinate
| second
deriving DecidableEq

instance : Fintype TorusFactor := ⟨{.first, .second}, by intro x; cases x <;> simp⟩

namespace TorusFactor
variable {u : twoTorus} {v w : unitCircle}
def permute (r : TorusFactor) : twoTorus → twoTorus := match r with
  | first => id
  | second => Prod.swap

@[simp] lemma permute_a : permute first = id := rfl
@[simp] lemma permute_b : permute second = Prod.swap := rfl

lemma inverseGerms (r : TorusFactor) (u : twoTorus) : InverseGerms r.permute r.permute u := by
 cases r
 · exact InverseGerms.identity _
 exact ⟨⟨(SmoothAt.snd _).mk (.fst _), (SmoothAt.snd _).mk (.fst _), Eventually.of_forall fun _ => rfl⟩,
      Eventually.of_forall fun _ => rfl⟩

@[fun_prop] lemma smoothAt_permute (r : TorusFactor) (u : twoTorus) : SmoothAt r.permute u := (r.inverseGerms u).smoothAt
@[simp] lemma permute_permute (r : TorusFactor) (u : twoTorus) : r.permute (r.permute u) = u := (r.inverseGerms u).leftInverse_apply
lemma injective_permute (r : TorusFactor) : Injective r.permute :=
    (show LeftInverse r.permute r.permute from r.permute_permute).injective

def coordinateCircle (r : TorusFactor) (v : unitCircle) : twoTorus := r.permute (v, 1)
@[simp] lemma coordinateCircle_a (v) : first.coordinateCircle v = (v, 1) := rfl
@[simp] lemma coordinateCircle_b (v) : second.coordinateCircle v = (1, v) := rfl

lemma coordinateCircle_injective (r : TorusFactor) : Injective r.coordinateCircle := fun _ _ e => congrArg Prod.fst (r.injective_permute e)

@[fun_prop] lemma smoothAt_coordinateCircle (r : TorusFactor) (x) : SmoothAt r.coordinateCircle x := by unfold coordinateCircle; fun_prop
lemma embeddingOn_coordinateCircle (r : TorusFactor) : EmbeddingOn r.coordinateCircle univ := by
 refine ⟨fun x _ => ImmersionAt.join (f := fun v : unitCircle => (v, (1 : unitCircle))) ?_ ((r.inverseGerms (x, 1)).immersionAt),
      r.coordinateCircle_injective.injOn⟩
 have h : LeftInverseGerm (fun v : unitCircle => (v, (1 : unitCircle))) Prod.fst x :=
     ⟨(SmoothAt.id _).mk (SmoothAt.const ..), SmoothAt.fst _, Eventually.of_forall fun _ => rfl⟩
 exact h.immersionAt

lemma coordinateCircle_intersection {r s : TorusFactor} {x y} (n : r ≠ s)
    (e : r.coordinateCircle x = s.coordinateCircle y) : x = 1 ∧ y = 1 := by
 cases r <;> cases s <;> simp_all

end TorusFactor

def axes : Set twoTorus := {x|x.1 = 1 ∨ x.2 = 1}
lemma isCompact_axes : IsCompact axes :=
  ((isClosed_eq continuous_fst continuous_const).union
   (isClosed_eq continuous_snd continuous_const)).isCompact

lemma coordinateCircle_axes (r : TorusFactor) (x) :
    r.coordinateCircle x ∈ axes := by cases r<;>simp[axes]
lemma diskInTorus_not_mem_axes {x} (m :‖x‖ ≤ 2) : diskInTorus x ∉ axes :=
  not_or.mpr (diskInTorus_avoids_axes m)

lemma axes_subset_puncturedTorus : axes ⊆ puncturedTorus := by
 rintro _ h ⟨x, p, rfl⟩
 exact diskInTorus_not_mem_axes ((mem_ball_zero_iff.mp p).le.trans one_le_two) h

lemma mem_axes_iff {x : twoTorus} : x ∈ axes ↔ ∃ r : TorusFactor, x ∈ range r.coordinateCircle := by
 constructor
 · rcases x with ⟨_, _⟩
   rintro (h|h) <;>cases h
   · exact ⟨.second, _, rfl⟩
   exact ⟨.first, _, rfl⟩
 rintro ⟨_, _, rfl⟩; exact coordinateCircle_axes ..

namespace HandleSites
variable (C : HandleSites) {x : ambientSurface C} {p : ScaledDisk} {z : ℂ} {t : twoTorus}

def generatingCircle (p : ScaledDisk) (r : TorusFactor) : unitCircle → C.ambientSurface :=
    C.torusInclusion p ∘ r.coordinateCircle
def axisCircles : Set C.ambientSurface := ⋃p ∈ C.sites, C.torusInclusion p '' axes

lemma generatingCircle_embeddingOn {p} (i : p ∈ C.sites) (r) :
   EmbeddingOn (C.generatingCircle p r) univ :=
  (r.embeddingOn_coordinateCircle).join (C.diffeoOn_torusInclusion i |>.embeddingOn)
     (fun _ _ => puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r _)))

lemma generatingCircle_axisCircles {p} (i : p ∈ C.sites) (r) (u) :
    C.generatingCircle p r u ∈ C.axisCircles :=
   mem_iUnion₂.mpr ⟨_, i, _, coordinateCircle_axes _ u, rfl⟩
lemma axisCircles_iff : x ∈ C.axisCircles ↔ ∃ p ∈ C.sites,∃ r, x ∈ range
    (C.generatingCircle p r) := by
 refine ⟨?_, by rintro ⟨p, i, r, u, rfl⟩; exact C.generatingCircle_axisCircles i r u⟩
 intro d
 obtain ⟨p, i, t, k, rfl⟩ := mem_iUnion₂.mp d
 obtain ⟨r, u, rfl⟩ := mem_axes_iff.mp k
 exact ⟨_, i, _, u, rfl⟩

lemma axisCircles_subset_interior : C.axisCircles ⊆ C.interior :=
    iUnion₂_subset fun _ i => image_subset_iff.mpr
   (fun _ j => C.torusInclusion_mem_interior i (puncturedTorus_subset_chart (axes_subset_puncturedTorus j)))

lemma isCompact_axisCircles : IsCompact C.axisCircles := C.finite.isCompact_biUnion (fun _ i =>
 isCompact_axes.image_of_continuousOn ((C.diffeoOn_torusInclusion i).cont.mono (axes_subset_puncturedTorus.trans puncturedTorus_subset_chart)))

lemma torusInclusion_axisCircles (i : p ∈ C.sites) (k : t ∈ torusChartSource) :
    C.torusInclusion p t ∈ C.axisCircles ↔ t ∈ axes := by
 refine ⟨fun a =>?_, fun m => mem_iUnion₂.mpr ⟨_, i, _, m, rfl⟩⟩
 obtain ⟨q, j, u, b, s⟩ := mem_iUnion₂.mp a
 rw [← (C.torusInclusion_eq j i (puncturedTorus_subset_chart (axes_subset_puncturedTorus b)) k s).2]; exact b

lemma planeInclusion_not_mem_axisCircles (m : z ∈ C.planeChartSource) :
    C.planeInclusion z ∉ C.axisCircles := by
 intro h
 obtain ⟨p, i, k, d, e⟩ := mem_iUnion₂.mp h
 obtain ⟨x, w, rfl, rfl⟩ := C.exists_seam_coordinates i m (puncturedTorus_subset_chart (axes_subset_puncturedTorus d)) e.symm
 exact diskInTorus_not_mem_axes (inversion_mem_openSeamAnnulus w).2.le d

def regularInterior := C.interior \ C.axisCircles

lemma planeInclusion_regularInterior (a : z ∈ C.planeChartSource) :
    C.planeInclusion z ∈ C.regularInterior ↔ ‖z‖<1 := by simp [regularInterior, C.planeInclusion_not_mem_axisCircles a, C.planeInclusion_mem_interior_iff a]
lemma torusInclusion_regularInterior (i : p ∈ C.sites) (k : t ∈ torusChartSource) :
    C.torusInclusion p t ∈ C.regularInterior ↔ t ∉ axes := by
 simp[regularInterior, C.torusInclusion_mem_interior i k, C.torusInclusion_axisCircles i k]

lemma regularInterior_open : IsOpen C.regularInterior :=
    C.isOpen_interior.sdiff C.isCompact_axisCircles.isClosed

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
