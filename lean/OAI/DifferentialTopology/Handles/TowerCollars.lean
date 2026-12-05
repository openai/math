module

public import OAI.DifferentialTopology.Handles.BoundaryCollars
public import OAI.DifferentialTopology.Handles.StackTowers

/-! Attaching an exterior collar to the incoming circle of a tower. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- A point where a local smooth chart identifies the sheet with a coordinate plane. -/
def RegularSheetPoint (W : Set complexTwoSpace) (x : complexTwoSpace) : Prop :=∃
    (f : ambientSelfMap) (z : complexTwoSpace), f z = x ∧
    LocalDiffeoAt f z ∧ z.2=0 ∧ (∀ᶠ y in 𝓝 z, (f y∈W ↔ y.2=0))

lemma RegularSheetPoint.mem_support {W : Set complexTwoSpace} {x : complexTwoSpace}
    (a : RegularSheetPoint W x) : x ∈ W := by
 obtain ⟨f, z, rfl,-, m, l⟩ := a; exact l.self_of_nhds.mpr m

/-- Exterior collar; it can be open-ended. -/
structure Collar (V : Set complexTwoSpace) where
  boundary : FramedCircle
  support : Set complexTwoSpace
  containsBoundary : boundary.support ⊆ support
  subset : support ⊆ V
  openComplement : IsOpen (V\support)
  boundaryModel : BoundaryModel boundary support {z|1 ≤‖z‖}
  regularInterior : ∀ x ∈ support\boundary.support, RegularSheetPoint support x
  connected : IsPreconnected (support\boundary.support)

/-- A tower with an exterior collar inside V. -/
structure CollaredTower (V : Set complexTwoSpace) where
  collar : Collar V
  tower : Tower
  admissible : tower.Admissible
  sameBoundary : SameBoundaryGerm tower.attachingBoundary.chart collar.boundary.chart
  occupiesExterior : tower.interiorSupport ⊆ V\collar.support

variable {V U : Set complexTwoSpace}

namespace Collar
def terminalTower (s : Collar V) : CollaredTower V where
 collar := s
 tower :=.terminal s.boundary
 admissible := trivial
 sameBoundary :=.refl
 occupiesExterior := by simp
def interiorSupport (s : Collar V) : Set complexTwoSpace := s.support\s.boundary.support
end Collar

namespace CollaredTower
variable (t : CollaredTower V)

def support : Set complexTwoSpace := t.collar.support ∪ t.tower.support
lemma collarAgreement : t.collar.support ⊆ t.support := subset_union_left
lemma image : t.tower.support ⊆ t.support := subset_union_right
lemma site : t.tower.attachingBoundary.support ⊆ t.collar.support :=
    t.sameBoundary.framedCircle_image_eq.symm ▸ t.collar.containsBoundary
lemma support_eq : t.support = t.collar.support ∪ t.tower.interiorSupport := by rw[support, t.tower.support_eq_union]; grind [site]
lemma clear : Disjoint t.tower.interiorSupport t.collar.support :=
    subset_sdiff.mp t.occupiesExterior |>.2
lemma union_at : t.collar.support ∩ t.tower.support = t.collar.boundary.support := by
 rw[←t.sameBoundary.framedCircle_image_eq, t.tower.support_eq_union, inter_union_distrib_left, t.clear.symm.inter_eq,
     empty_union, inter_eq_self_of_subset_right t.site]
lemma collarEnd_disjoint : Disjoint t.collar.interiorSupport t.tower.support := by
 refine disjoint_left.mpr fun _ m q => m.2 ?_
 rw[←t.union_at]; exact ⟨m.1, q⟩
lemma support_subset_ambient :
    t.support ⊆ V := by rw[t.support_eq]; exact union_subset t.collar.subset (t.occupiesExterior.trans sdiff_subset)
lemma proper : IsOpen (V\t.support) := by
 rw[support,←sdiff_sdiff]
 exact t.collar.openComplement.sdiff t.tower.compact_support.isClosed

lemma outlet_subset (i : t.tower.Terminal) : (t.tower.terminalBoundary i).support ⊆ t.support :=
    (t.tower.outlet_subset i).trans t.image
lemma of_avoiding_neighborhoods (i : t.tower.Terminal) : HasBoundaryModel
    (t.tower.terminalBoundary i) t.collar.support := by
 rcases t.admissible.collapse i with d|d
 · rw[d.2]
   refine t.collar.boundaryModel.hasBoundaryModel ?_ |>.congrNear t.sameBoundary
   exact disjoint_left.mpr fun _ b c => (mem_ball_zero_iff.mp c).not_ge b
 exact HasBoundaryModel.of_avoiding_neighborhoods fun _ m => mem_of_superset (t.collar.openComplement.mem_nhds (t.occupiesExterior (d m)))
    (fun _ j => j.2)

lemma hasBoundaryModel (i : t.tower.Terminal) : HasBoundaryModel
    (t.tower.terminalBoundary i) t.support :=
    HasBoundaryModel.union (t.of_avoiding_neighborhoods i) (t.admissible.hasBoundaryModel i)
end CollaredTower

/-- A family of collared towers. Disjointness is imposed separately. -/
abbrev TowerFamily (I : Type) (V : Set complexTwoSpace) := I → CollaredTower V

namespace TowerFamily
variable {I : Type}[Finite I] (G : TowerFamily I V)

def Terminal := Σi : I, (G i).tower.Terminal
instance : Finite G.Terminal := by unfold Terminal; infer_instance
def terminalBoundary (j : G.Terminal) : FramedCircle := (G j.1).tower.terminalBoundary j.2

def support :=⋃i, (G i).support

omit [Finite I] in lemma wall (i : I) : (G i).support ⊆ G.support := subset_iUnion (fun j => (G j).support) i
omit [Finite I] in lemma support_subset_ambient : G.support ⊆ V := iUnion_subset fun i => (G i).support_subset_ambient
lemma proper (o : IsOpen V) : IsOpen (V\G.support) := by
 rw [show V\G.support = V ∩ (⋂i, V\(G i).support) by ext; simp [TowerFamily.support]; grind]
 exact o.inter (isOpen_iInter_of_finite fun i => (G i).proper)

omit [Finite I] in lemma outlet_subset (j : G.Terminal) : (G.terminalBoundary j).support ⊆ G.support := ((G j.1).outlet_subset j.2).trans (G.wall _)

def PairwiseDisjoint : Prop := Pairwise (fun i j => Disjoint (G i).support (G j).support)
variable {G}

omit [Finite I] in lemma PairwiseDisjoint.face (a : G.PairwiseDisjoint) :
    Pairwise (fun i j => OppositeCollars (G.terminalBoundary i) (G.terminalBoundary j)) := by
 intro ⟨i, j⟩ ⟨k, l⟩ n
 by_cases e : i = k
 · subst k
   exact (G i).admissible.face (mt (congrArg _) n)
 exact .disj ((a e).mono ((G i).outlet_subset _) ((G k).outlet_subset _))

lemma PairwiseDisjoint.hasBoundaryModel (a : G.PairwiseDisjoint) (i : G.Terminal) :
    HasBoundaryModel (G.terminalBoundary i) G.support := by
 obtain ⟨i, j⟩ := i
 apply HasBoundaryModel.iUnion
 intro k
 by_cases e : i = k
 · subst k
   exact (G i).hasBoundaryModel _
 exact HasBoundaryModel.of_avoiding_neighborhoods fun _ m =>
   let h := (G i).outlet_subset j m
   mem_of_superset ((G k).proper.mem_nhds (And.intro ((G i).support_subset_ambient h)
     (disjoint_left.mp (a e) h))) (fun _ i => i.2)

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
