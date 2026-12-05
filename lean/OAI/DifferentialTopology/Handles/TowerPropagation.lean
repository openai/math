module

public import OAI.DifferentialTopology.Handles.PathPropagation

/-! Propagation through a tower built by attaching smaller towers. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {B : Set complexTwoSpace}
namespace TowerStage
variable {m : StageType} {r : TowerStage m}

lemma propagationPiece
    {C : r.Outlet → Set complexTwoSpace}
    (b : Disjoint r.support B)
    (c :∀ i, PropagationPiece (r.outletCircle i) (C i) B)
    (j :∀ i, r.support ∩ C i ⊆ (r.outletCircle i).support)
    (d : Pairwise (fun i k => C i ∩ C k ⊆ r.support ∪ B)) :
   PropagationPiece r.surface.attachingBoundary (r.support ∪ ⋃i, C i) B := by
  classical
  let Y (i : r.surface.Outlet) := if h : IsFreeFactor m i.2 then C ⟨i, h⟩ else (r.cap i.1).image
  have w (i : r.Outlet) : (r.outletCircle i).support ⊆ r.surface.image := (r.surface.outgoingBoundary_subset_interior i.val).trans sdiff_subset
  have l :∀ p : r.surface.sites.sites, m =.partiallyCapped → (r.cap p).image ⊆ r.support := fun p e =>
    (r.caps e p.prop).trans r.nostrict
  have m'(i : r.surface.Outlet) : Y i ⊆ r.support ∪⋃i, C i := by
     unfold Y
     split
     · rename_i h; exact (subset_iUnion C _).trans subset_union_right
     rename_i h; exact (l i.1 (stage_and_factor_of_not_isFreeFactor h).1).trans subset_union_left
  have y0 (i : r.Outlet) : Y i.val = C i := by
     unfold Y; rw[dite_eq_left i.property]
  have yeq : supportWithOutlets r.surface Y = r.support ∪⋃i, C i := by
     refine Subset.antisymm (union_subset (r.body.trans subset_union_left) (iUnion_subset m')) ?_
     rintro x ((j|⟨e, p, u, k⟩)|t)
     · left; exact j

     · refine Or.inr (mem_iUnion.mpr ⟨(⟨p, u⟩, TorusFactor.first),?_⟩)
       have n :¬ IsFreeFactor m TorusFactor.first := by rw[e]; simp[IsFreeFactor]
       unfold Y; rw[dite_eq_right n]; exact k.1
     obtain ⟨i, q⟩ := mem_iUnion.mp t; exact Or.inr (mem_iUnion.mpr ⟨i.val, by rw[y0]; exact q⟩)
  have s0 : ∀ i, PropagationPiece (r.surface.outgoingBoundary i) (Y i) B := by
    rintro ⟨p, s⟩
    unfold Y
    split
    · rename_i h; exact c ⟨(p, s), h⟩
    rename_i h
    obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor h
    exact (FramedSurface.propagationPiece _ (b.mono_left (l p e))).congrNear (r.boundaryMatches e p).symm

  have s1 (i) : r.surface.image ∩ Y i = (r.surface.outgoingBoundary i).support := by
     refine Subset.antisymm ?_ (subset_inter ((r.surface.outgoingBoundary_subset_interior i).trans sdiff_subset) (s0 i).containsBoundary)
     obtain ⟨p, s⟩ := i; unfold Y
     split
     ·rename_i h
      exact (inter_subset_inter_left _ r.body).trans (j ⟨(p, s), h⟩)
     rename_i h
     obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor h
     exact le_of_eq ((r.contact e p.prop).trans (r.boundaryMatches e p).framedCircle_image_eq)
  rw [←yeq]
  apply PropagationStage.propagationPiece
  refine ⟨b.mono_left r.body, s0, s1,?_⟩
  have yC (i : r.Outlet) (k : r.surface.Outlet) (n : i.val ≠ k) : C i ∩ Y k ⊆ r.surface.image ∪ B := by
     intro x q

     suffices v : x ∈ r.support ∪ B from Or.imp (fun t => w _ (j i ⟨t, q.1⟩)) id v
     unfold Y at q
     split at q
     · rename_i h
       exact @d i ⟨k, h⟩ (mt (congr_arg _) n) _ q
     rename_i h; exact Or.inl (l k.1 (stage_and_factor_of_not_isFreeFactor h).1 q.2)
  rintro ⟨p, i⟩ ⟨q, k⟩ n
  by_cases u : IsFreeFactor m i
  · rw[y0 ⟨(p, i), u⟩]; exact yC ⟨_, u⟩ _ n
  by_cases v : IsFreeFactor m k
  · rw[y0 ⟨(q, k), v⟩, inter_comm]; exact yC ⟨_, v⟩ _ n.symm
  obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor u
  obtain ⟨-, rfl⟩ := stage_and_factor_of_not_isFreeFactor v
  unfold Y; rw[dite_eq_right u, dite_eq_right v]
  exact (r.border e p.prop q.prop (fun e => n (Prod.ext (Subtype.ext e) rfl))).trans
     subset_union_left
end TowerStage

namespace Tower

def extendedSupport (x : Tower) (a : x.Terminal → Set complexTwoSpace) : Set complexTwoSpace :=
    x.support ∪ ⋃i, a i

structure CompatibleSubsets (x : Tower) (a : x.Terminal → Set complexTwoSpace)
    (B : Set complexTwoSpace) : Prop where
  pieces :∀ i, PropagationPiece (x.terminalBoundary i) (a i) B
  overlap :∀ i, x.support ∩ a i ⊆ (x.terminalBoundary i).support
  pairwiseOverlap : Pairwise (fun i j => a i ∩ a j ⊆ x.support ∪ B)

variable {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower} {x : Tower}
   {a : (attach r h).Terminal → Set complexTwoSpace}

def terminalPieces (a : (attach r h).Terminal → Set complexTwoSpace) (i : r.Outlet)
    (j : (h i).Terminal) := a ⟨i, j⟩
def childSupport (a : (attach r h).Terminal → Set complexTwoSpace) (i : r.Outlet) :=
    extendedSupport (h i) (terminalPieces a i)

lemma extendedSupport_extend : extendedSupport (attach r h) a = r.support ∪ ⋃i, childSupport a i := by
  have e : (⋃j, a j) = ⋃i,⋃j, terminalPieces a i j := iUnion_sigma _
  rw[extendedSupport, support, e]
  simp_rw[childSupport, extendedSupport, iUnion_union_distrib]
  exact union_assoc ..

variable (g : (attach r h).Admissible) (l : CompatibleSubsets (attach r h) a B) (i : r.Outlet)
include g l

omit g in lemma CompatibleSubsets.child_compatible : CompatibleSubsets (h i) (terminalPieces a i) B := by
  refine ⟨fun j => l.pieces ⟨i, j⟩, fun j => (inter_subset_inter_left _ (child_subset h i)).trans
     (l.overlap ⟨i, j⟩),?_⟩
  intro j k n p w
  rcases l.pairwiseOverlap (fun e => n (by cases e; rfl)) w with v|b

  · exact Or.inl <| (h i).outlet_subset _ <| l.overlap ⟨i, j⟩ ⟨v, w.1⟩
  exact Or.inr b

omit g in lemma CompatibleSubsets.extension_inter_subset_child : (attach r h).support ∩ childSupport a i ⊆ (h i).support := by
 rintro x ⟨v, (m|u)⟩
 · exact m
 obtain ⟨j, w⟩ := mem_iUnion.mp u
 exact (h i).outlet_subset j <| l.overlap ⟨i, j⟩ ⟨v, w⟩
lemma CompatibleSubsets.extension_inter_subset_outlet : r.support ∩ childSupport a i ⊆
    (r.outletCircle i).support := by
 rw[←(g.entry i).framedCircle_image_eq,←g.contact]
 exact subset_inter inter_subset_left
    ((inter_subset_inter_left _ (stage _)).trans (l.extension_inter_subset_child i))

lemma CompatibleSubsets.apart :
    Pairwise (fun i j => childSupport a i ∩ childSupport a j ⊆ r.support ∪ B) := by
  intro i j n x w
  by_cases t : x ∈ (attach r h).support
  · exact Or.inl (g.sibling_inter_subset n ⟨l.extension_inter_subset_child _ ⟨t, w.1⟩, l.extension_inter_subset_child _ ⟨t, w.2⟩⟩)
  obtain ⟨q, c⟩ := mem_iUnion.mp <| Or.resolve_left w.1 (fun y => t (child_subset h i y))
  obtain ⟨p, d⟩ := mem_iUnion.mp <| Or.resolve_left w.2 (fun y => t (child_subset h j y))
  right
  exact (l.pairwiseOverlap (mt (congr_arg Sigma.fst) n) ⟨c, d⟩).resolve_left t
omit g l

lemma CompatibleSubsets.propagationPiece {y : x.Terminal → Set complexTwoSpace}
   (a : x.CompatibleSubsets y B) (v : x.Admissible)
   (d : Disjoint x.support B) :
    PropagationPiece x.attachingBoundary (x.extendedSupport y) B := by
 induction x with
 | terminal f =>
    have : (⋃i, y i) = y () := by
       refine Subset.antisymm (iUnion_subset ?_) (subset_iUnion y _)
       rintro ⟨⟩; exact .rfl
    rw[extendedSupport, this, union_eq_self_of_subset_left (show (terminal f).support ⊆ y () from (a.pieces ()).containsBoundary)]
    exact a.pieces ()
 | attach r h c =>
    rw[extendedSupport_extend]
    exact r.propagationPiece (d.mono_left (stage _))
       (fun i => (c i (a.child_compatible i) (v.sub i) (d.mono_left <| child_subset h i)).congrNear
         ((v.entry i).symm)) (a.extension_inter_subset_outlet v) (a.apart v)

lemma Admissible.propagationPiece (v : x.Admissible) {D : Set complexTwoSpace}
    (s : Disjoint x.support D) :
    PropagationPiece x.attachingBoundary x.support D := by
  let y (i : x.Terminal) := (x.terminalBoundary i).support
  have e : x.CompatibleSubsets y D :=
     ⟨fun _ => FramedCircle.propagationPiece _, fun _ => inter_subset_right,
       fun i _ _ => (inter_subset_left.trans (x.outlet_subset i)).trans subset_union_left⟩
  have w := e.propagationPiece v s
  rwa [extendedSupport, union_eq_self_of_subset_right (iUnion_subset x.outlet_subset)] at w

end Tower

end DifferentialTopology.Handles

end

end

end OAI
