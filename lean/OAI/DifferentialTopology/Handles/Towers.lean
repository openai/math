module

public import OAI.DifferentialTopology.Handles.TowerStage

/-! Finite rooted trees record successive surface attachments. The terminal indices describe the circles available for further attachments. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

inductive Tower
| terminal (g : FramedCircle)
| attach {m : StageType} (r : TowerStage m) (kid : r.Outlet → Tower)
namespace Tower

def attachingBoundary : Tower → FramedCircle
| .terminal g => g
| .attach r _ => r.surface.attachingBoundary

/-- Indices of the terminal attaching circles. -/
def Terminal : Tower → Type
| .terminal _ => Unit
| .attach r h => Σi : r.Outlet, (h i).Terminal

def terminalBoundary (x : Tower) : x.Terminal → FramedCircle :=
 match x with
 | .terminal g => fun _ => g
 | .attach _ h => fun i => (h i.1).terminalBoundary i.2

instance finite (x : Tower) : Finite x.Terminal := by
 induction x with
 | terminal => exact inferInstanceAs (Finite Unit)
 | attach r h _ => exact inferInstanceAs (Finite (Σi : r.Outlet, (h i).Terminal))

def HasLevels:Tower→List StageType→Prop
| .terminal _ => fun l => l =[]
| @attach m _ h => fun l =>∃ k, l = m::k ∧ ∀ i, HasLevels (h i) k

variable {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower} {x : Tower}
variable {w : List StageType} {l : StageType} {g : FramedCircle} {i : r.Outlet}

@[simp] lemma outlet_attach (j : (attach r h).Terminal) : terminalBoundary _ j = (h j.1).terminalBoundary j.2 := rfl
@[simp] lemma outlet_leaf (j : (terminal g).Terminal) : terminalBoundary _ j = g := rfl
attribute [simp] attachingBoundary

@[simp] lemma depth_leaf_iff : HasLevels (.terminal g) w ↔ w =[] := Iff.rfl
@[simp] lemma depth_attach : HasLevels (.attach r h) (l::w) ↔ m = l ∧ ∀ i, HasLevels (h i) w := by
 rw[HasLevels]; simp [eq_comm]
@[simp] lemma not_depth_nil_attach :¬HasLevels (.attach r h) [] := by simp [HasLevels]

lemma eq_leaf_of_depth_nil (d : x.HasLevels []) :
    x = terminal x.attachingBoundary := by cases x <;>simp_all

lemma exists_attachment_of_depth_cons (d : x.HasLevels (l::w)) :∃ (r : TowerStage l)
    (h : r.Outlet → Tower),
   x = attach r h ∧ ∀ i, (h i).HasLevels w := by
 cases x with
 | terminal => simp at d
 | attach r h =>
   obtain ⟨rfl, k⟩ := depth_attach.mp d; exact ⟨_, _, rfl, k⟩

/-- Support of the entire tower. -/
def support : Tower → Set complexTwoSpace
| terminal g => g.support
| attach r h => r.support ∪⋃i, (h i).support

/-- Support of the tower without its incoming circle. -/
def interiorSupport (x : Tower) := x.support\x.attachingBoundary.support

@[simp] lemma interior_leaf : (terminal g).interiorSupport =∅ := by simp[interiorSupport, support]

lemma stage (h : r.Outlet → Tower) : r.support ⊆ (attach r h).support := subset_union_left
lemma child_subset (h : r.Outlet → Tower) (i) : (h i).support ⊆ (attach r h).support := fun _ s => Or.inr <| mem_iUnion.mpr ⟨_, s⟩
lemma stageInterior_subset (h : r.Outlet → Tower) : r.interiorSupport ⊆
    (attach r h).interiorSupport := by
 rw[r.interiorSupport_eq, interiorSupport, attachingBoundary]; exact sdiff_subset_sdiff_left (stage h)

lemma inlet_subset (x : Tower) : x.attachingBoundary.support ⊆ x.support := by
 cases x with
 | terminal => exact .rfl
 | attach r h => exact r.inlet_subset.trans (stage h)
lemma support_eq_union (x : Tower) :
    x.support = x.interiorSupport ∪ x.attachingBoundary.support :=
    (sdiff_union_of_subset x.inlet_subset).symm
lemma nostrict (x : Tower) : x.interiorSupport ⊆ x.support := sdiff_subset

lemma compact_support (x : Tower) : IsCompact x.support := by
 induction x with
 | terminal => apply FramedCircle.isCompact_image
 | attach r h i => rw [support]; exact r.compact_support.union (isCompact_iUnion i)
lemma outlet_subset (x : Tower) (j : x.Terminal) : (x.terminalBoundary j).support ⊆ x.support := by
 induction x with
 | terminal g => exact .rfl
 | attach r h t => exact (t j.1 j.2).trans (child_subset ..)

/-- Recursive compatibility and disjointness conditions at each stage. -/
def Admissible : Tower → Prop
| terminal _ => True
| attach r h =>
   (∀ i, Admissible (h i)) ∧
   (∀ i, SameBoundaryGerm (h i).attachingBoundary.chart (r.outletCircle i).chart) ∧
   (∀ i, Disjoint (h i).interiorSupport r.support) ∧
   Pairwise (fun i j => Disjoint (h i).interiorSupport (h j).interiorSupport)
@[simp] lemma admissible_leaf : (terminal g).Admissible := trivial

namespace Admissible
variable (t : (attach r h).Admissible)

lemma make
   (b :∀ i, (h i).Admissible)
   (j :∀ i, SameBoundaryGerm (h i).attachingBoundary.chart (r.outletCircle i).chart)
   (a :∀ i, Disjoint (h i).interiorSupport r.support)
   (d : Pairwise (fun i j => Disjoint (h i).interiorSupport (h j).interiorSupport)) :
   (attach r h).Admissible := ⟨b, j, a, d⟩

include t
lemma sub (i : r.Outlet) : (h i).Admissible := t.1 i
lemma entry (i : r.Outlet) : SameBoundaryGerm (h i).attachingBoundary.chart
    (r.outletCircle i).chart := t.2.1 i
lemma interior_disjoint (i : r.Outlet) : Disjoint (h i).interiorSupport r.support := t.2.2.1 i
lemma apart {i j} (n : i ≠ j) : Disjoint (h i).interiorSupport (h j).interiorSupport := t.2.2.2 n

lemma entry_interiorSupport (i : r.Outlet) : (h i).attachingBoundary.support ⊆ r.interiorSupport := by
 rw[(t.entry i).framedCircle_image_eq]; exact r.tips _
lemma contact (i : r.Outlet) : r.support ∩ (h i).support = (h i).attachingBoundary.support := by
 refine Subset.antisymm (fun x m => by_contradiction fun d =>
  disjoint_left.mp (t.interior_disjoint i) ⟨m.2, d⟩ m.1)
  (subset_inter ((t.entry_interiorSupport i).trans r.nostrict) (h i).inlet_subset)

lemma sibling_interior_disjoint {i j} (n : i ≠ j) : Disjoint (h i).interiorSupport (h j).support := by
 rw[(h j).support_eq_union, disjoint_union_right]
 exact ⟨t.apart n, (t.interior_disjoint i).mono_right ((t.entry_interiorSupport j).trans r.nostrict)⟩

lemma sibling_inter_subset {i j} (n : i ≠ j) : (h i).support ∩ (h j).support ⊆ r.support := by
 rintro x ⟨y, z⟩
 rw[(h i).support_eq_union] at y; rcases y with y|y
 · exact (disjoint_left.mp (t.sibling_interior_disjoint n) y z).elim
 exact r.nostrict (t.entry_interiorSupport i y)

lemma internal (i : r.Outlet) : Disjoint (h i).support r.surface.attachingBoundary.support := by
 rw [(h i).support_eq_union, disjoint_union_left]
 exact ⟨(t.interior_disjoint _).mono_right r.inlet_subset, by
   have e := t.entry_interiorSupport i; rw[r.interiorSupport_eq] at e
   exact disjoint_left.mpr fun _ m => (e m).2⟩

lemma inside (i : r.Outlet) : (h i).support ⊆ (attach r h).interiorSupport :=
   subset_sdiff.mpr ⟨child_subset .., t.internal i⟩

lemma interiorSupport_extend :
  (attach r h).interiorSupport = r.interiorSupport ∪⋃i, (h i).interiorSupport := by
 refine Subset.antisymm ?_
    (union_subset (stageInterior_subset h)
        (iUnion_subset fun i => (h i).nostrict.trans (t.inside i)))
 rintro x ⟨y, u⟩
 rw [support] at y; rcases y with y|y
 · left; rw[r.interiorSupport_eq]; exact ⟨y, u⟩
 obtain ⟨i, a⟩ := mem_iUnion.mp y
 rw[(h i).support_eq_union] at a; rcases a with a|a
 · exact Or.inr (mem_iUnion.mpr ⟨_, a⟩)
 exact Or.inl (t.entry_interiorSupport i a)

lemma prior (i : (attach r h).Terminal) : ((attach r h).terminalBoundary i).support ⊆
    (attach r h).interiorSupport :=
   ((h i.1).outlet_subset i.2).trans (t.inside i.1)

end Admissible

def attachingCircles : Tower → Set complexTwoSpace
| terminal g => g.support
| attach r h => r.surface.image ∪⋃i, (h i).attachingCircles

lemma attachingCircles_in (x : Tower) : x.attachingCircles ⊆ x.support := by
 induction x with
 | terminal => exact .rfl
 | attach r _ i => exact union_subset_union r.body (iUnion_mono i)

lemma compact_sheets (x : Tower) : IsCompact x.attachingCircles := by
 induction x with
 | terminal => apply FramedCircle.isCompact_image
 | attach r _ i => exact r.surface.isCompact_image.union (isCompact_iUnion i)

variable {V : Set complexTwoSpace}
lemma Admissible.trivialBoundaryTransport (t : x.Admissible)
   (v : x.attachingCircles ⊆ V) (a :∀ i, TrivialBoundaryTransport V (x.terminalBoundary i).circle) :
   TrivialBoundaryTransport V x.attachingBoundary.circle := by
 induction x with
 | terminal => exact a ()
 | attach r h k =>
   apply r.trivialBoundaryTransport (subset_union_left.trans v)
   intro i
   rw [←(t.entry i).circle_eq]
   exact k i (t.sub i)
     (fun y m => v (Or.inr (mem_iUnion.mpr ⟨_, m⟩)))
     (fun j => a ⟨i, j⟩)

lemma Admissible.inessentialNeighborhood
   (t : x.Admissible) (o : IsOpen V)
   (v : x.support ⊆ V) (a :∀ i, TrivialBoundaryTransport V (x.terminalBoundary i).circle) :
   HasInessentialNeighborhood V x.support := by
 induction x with
 | terminal g =>
   rw [support, g.image_eq_range_circle]
   exact (a ()).inessentialNeighborhood o g.injective_circle
 | attach r h k =>
   rw[support, ←biUnion_univ]
   have b (i : r.Outlet) (j : (h i).Terminal) : TrivialBoundaryTransport V ((h i).terminalBoundary j).circle := a ⟨_, j⟩
   have y (i : r.Outlet) := (child_subset h i).trans v
   exact HasInessentialNeighborhood.iUnion r.compact_support finite_univ (fun i _ => compact_support _)
     (fun i _ => by rw[t.contact i]; exact FramedCircle.isPreconnected_image _)
     (fun _ _ _ _ => t.sibling_inter_subset)
     (r.inessentialNeighborhood o ((stage h).trans v) <| fun i => (t.entry i).circle_eq ▸
        (t.sub i).trivialBoundaryTransport ((h i).attachingCircles_in.trans (y i)) (b i))
     (fun i _ => k i (t.sub i) (y i) (b i))

lemma Admissible.bounded
   (t : x.Admissible)
   {l : List StageType}
   (e :.partiallyCapped ∈ l) (g : x.HasLevels l) (v : x.support ⊆ V) :
   TrivialBoundaryTransport V x.attachingBoundary.circle := by
 induction x generalizing l with
 | terminal g => simp_all
 | @attach m r h a =>
   obtain ⟨k, rfl, j⟩ := g
   rcases List.mem_cons.mp e with e|e
   · exact r.trivialBoundaryTransport_of_closed e.symm ((stage h).trans v)
   exact r.trivialBoundaryTransport (r.body.trans ((stage h).trans v)) fun i =>
     (t.entry i).circle_eq ▸ a i (t.sub i) e (j i) ((child_subset h i).trans v)

end Tower

end DifferentialTopology.Handles

end

end

end OAI
