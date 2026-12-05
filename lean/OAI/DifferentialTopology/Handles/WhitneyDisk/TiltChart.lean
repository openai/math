module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.FramedChart
public import OAI.DifferentialTopology.Handles.WhitneyDisk.Rotations

/-! Changing the normal framing of the Whitney chart. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

/-- A common neighborhood for the family of framings. -/
structure BoundaryCollar (U : Set complexTwoSpace) (δ : ℝ) : Prop where
 radius_pos : 0<δ
 radius_lt : δ<1/2
 openDomain : IsOpen U
 containsBoundary : inFirstPlane bigonBoundary ⊆ U
 avoids_upperSheet :∀ z ∈ closedBall (0 : complexTwoSpace) δ, restoreParabola z ∈ U ∧ ¬OnUpperSheet (restoreParabola z)

def rotationDomain (U : Set complexTwoSpace) (δ : ℝ) :=
    U ∩ straightenParabola ⁻¹' (rotationChartDomain δ)
def changeFraming (δ : ℝ) (f : ℝ → unitCircle) : ambientSelfMap :=
    restoreParabola ∘ localizedRotation δ f ∘ straightenParabola

variable {U : Set complexTwoSpace} {δ : ℝ} {f : ℝ → unitCircle}

namespace BoundaryCollar
variable (a : BoundaryCollar U δ)
include a

lemma isOpen_rotationDomain : IsOpen (rotationDomain U δ) :=
    a.openDomain.inter ((isOpen_rotationChartDomain _).preimage cont_straightenParabola)
lemma subset_rotationDomain : inFirstPlane WhitneyDisk.bigonBoundary ⊆ rotationDomain U δ := by
 refine fun z h => ⟨a.containsBoundary h,?_⟩
 by_cases e : straightenParabola z ∈ closedBall 0 δ
 · have t := (a.avoids_upperSheet _ e).2; rw[restoreParabola_straightenParabola] at t
   exact straightened_lowerArc_mem a.radius_pos h t
 exact .inl (.inr e)

lemma onUpperSheet_in {x} (p : straightenParabola x ∈ closedBall 0 δ) :¬OnUpperSheet x := by
  simpa only [restoreParabola_straightenParabola] using (a.avoids_upperSheet _ p).2

lemma preserves_incidence {x} (h : x ∈ U) :
    changeFraming δ f x ∈ U ∧ (OnUpperSheet (changeFraming δ f x) ↔ OnUpperSheet x) ∧ (OnLowerSheet (changeFraming δ f x) ↔ OnLowerSheet x) := by
  by_cases j : straightenParabola x ∈ ball 0 δ
  · have r := a.avoids_upperSheet (rotateNormal f (straightenParabola x))
      (mem_closedBall_zero_iff.mpr ((rotateNormal_norm ..).trans_le (mem_ball_zero_iff.mp j).le))

    simp only [changeFraming, comp_apply, (localizedRotation_at f j).eq_of_nhds]
    refine ⟨r.1, iff_of_false r.2 (a.onUpperSheet_in <| ball_subset_closedBall j),?_⟩
    rw [onLowerSheet_iff, onLowerSheet_iff, straightenParabola_restoreParabola]
    exact map_eq_zero_iff _ (planeRotation_invertible _).injective
  unfold changeFraming
  simp [localizedRotation, j, h]
lemma fixed_on_upperArc {x} (e : OnUpperSheet x) : changeFraming δ f x = x := by
  unfold changeFraming
  simp[localizedRotation, show straightenParabola x ∉ ball 0 δ from fun j => a.onUpperSheet_in (ball_subset_closedBall j) e]

omit a in lemma diffeoOn (z : SupportedRotation δ f) : DiffeoOn (changeFraming δ f) (rotationDomain U δ) :=
  ((diffeoOn_straightenParabola _).join (diffeoOn_localizedRotation z) (fun _ x => x.2)).join (diffeoOn_restoreParabola univ) (fun _ _ => trivial)
lemma mapsTo_initialDomain : MapsTo (changeFraming δ f) (rotationDomain U δ) U :=
 fun _ x => (a.preserves_incidence x.1).1

def lowerNeighborhood (U : Set complexTwoSpace) := restoreParabola ⁻¹' (U\ {x|OnUpperSheet x})

lemma rotation_homotopic_on_lowerNeighborhood
    (z : SupportedRotation δ f) {c : unitCircle → complexTwoSpace}
    (h : Continuous c)
    (y :∀ x, c x ∈ rotationChartDomain δ)
    (w :∀ x, c x ∈ lowerNeighborhood U) :
    HomotopicOn (localizedRotation δ f ∘ c) c univ (lowerNeighborhood U) := by
  apply HomotopicOn.linspace ((diffeoOn_localizedRotation z).cont.comp h.continuousOn (fun x _ => y x)) h.continuousOn
  intro x _ s k
  by_cases m : c x ∈ ball 0 δ
  · refine a.avoids_upperSheet _ (ball_subset_closedBall <| (convex_ball ..).add_smul_sub_mem ?_ m k)
    simp only [comp_apply, (localizedRotation_at f m).eq_of_nhds, mem_ball_zero_iff, rotateNormal_norm]
    exact mem_ball_zero_iff.mp m
  simpa only [comp_apply, (rotation_eq_id_near_exterior z (y x) m).eq_of_nhds, id_eq, sub_self, smul_zero, add_zero] using w x

variable {N : Type} {J : N → complexTwoSpace → M} {A B D : Set M}

lemma sheetNeighborhood_changeFraming
   (t : SheetNeighborhood A B D J U) (p :∀ i, DiffeoOn (J i) U)
   (F : N → ℝ → unitCircle) (v :∀ i, SupportedRotation δ (F i)) :
   let H := fun i => J i ∘ changeFraming δ (F i)
   SheetNeighborhood A B D H (rotationDomain U δ) ∧∀ i, DiffeoOn (H i) (rotationDomain U δ) := by

 have s (i) : DiffeoOn (J i ∘ changeFraming δ (F i)) (rotationDomain U δ) :=
    (diffeoOn (v i)).join (p i) a.mapsTo_initialDomain

 have b (i) : (J i ∘ changeFraming δ (F i)) '' rotationDomain U δ ⊆ J i '' U := by
    rw [image_comp]; exact image_mono <|image_subset_iff.mpr a.mapsTo_initialDomain
 refine ⟨⟨fun i => (s i).homeoOn, fun i => mem_of_superset (a.isOpen_rotationDomain.mem_nhdsSet.mpr Subset.rfl)
   (fun x u =>?_), fun _ _ n => (t.disjoint n).mono (b _) (b _),
   t.coversIntersections.trans <|union_subset_union_right _ (iUnion_mono fun i =>
       range_subset_iff.mpr fun x =>
         ⟨x, congr_arg _ (a.fixed_on_upperArc (corner_mem_both_sheets x).2.1)⟩)⟩, s⟩
 have j := (t.agreesNear i).self_of_nhdsSet _ (a.mapsTo_initialDomain (f := F i) u)
 have w := a.preserves_incidence (f := F i) u.1
 exact ⟨j.1.trans w.2.1, j.2.1.trans w.2.2, j.2.2⟩

end BoundaryCollar

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
