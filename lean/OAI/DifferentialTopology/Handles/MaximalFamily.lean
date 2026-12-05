module

public import OAI.DifferentialTopology.Handles.MultipleDisks

/-! Maximal sets of regular points admitting finite disjoint families of meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V W P D : Set complexTwoSpace} {S : Set (Set complexTwoSpace)}

lemma RegularSheetGerm.union (a : RegularSheetGerm W P) (b : RegularSheetGerm W D) :
    RegularSheetGerm W (P ∪ D) :=
  ⟨union_subset a.1 b.1, fun _ m =>
   let e := ((union_subset a.1 b.1).trans regularLocus_sub)
   m.elim (fun t => (a.2 _ t).mono fun _ h => ⟨fun w => Or.inl (h.mp w), fun w => e w⟩)
      (fun t => (b.2 _ t).mono fun _ h => ⟨fun w => Or.inr (h.mp w), fun w => e w⟩)⟩

lemma RegularSheetGerm.sUnion {J : Set (Set complexTwoSpace)}
    (s :∀ i ∈ J, RegularSheetGerm W i) : RegularSheetGerm W (⋃₀J) := by
 let t := sUnion_subset fun i m => (s i m).1
 refine ⟨t,?_⟩
 rintro x ⟨j, m, n⟩
 exact ((s _ m).2 _ n).mono fun _ e => ⟨fun w => ⟨_, m, e.mp w⟩, fun w => regularLocus_sub (t w)⟩

def SupportsFiniteMeridians (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (P : Set complexTwoSpace) : Prop := RegularSheetGerm W P ∧ HasFiniteDisjointSupports V W S P

lemma exists_maximal_meridian_support (a : RegularSheetGerm W P)
    (b : HasFiniteDisjointSupports V W S P) :
   ∃ Q, P ⊆ Q ∧ Maximal (SupportsFiniteMeridians V W S) Q := by
 apply zorn_subset_nonempty _ _ _ (show SupportsFiniteMeridians _ _ _ P from ⟨a, b⟩)
 intro c n d h
 refine ⟨_, ⟨RegularSheetGerm.sUnion (fun _ m => (n m).1),?_⟩, fun _ => subset_sUnion_of_mem⟩
 intro F k p
 have r :∃ u ∈ c, F ⊆ u := by
   induction F, k using Finite.induction_on with
   | empty => obtain ⟨_, m⟩ := h; exact ⟨_, m, empty_subset _⟩
   | @insert i F _ _ ih =>
     obtain ⟨u, m, w⟩ := ih ((subset_insert _ _).trans p)
     obtain ⟨v, l, y⟩ := p (mem_insert ..)
     obtain ⟨q, t, z, b⟩ := d.directedOn _ m _ l
     exact ⟨_, t, insert_subset (b y) (w.trans z)⟩
 obtain ⟨u, m, w⟩ := r
 exact (n m).2 _ k w

def MaximalMeridianSupport (V W : Set complexTwoSpace) (S : Set (Set complexTwoSpace))
    (P : Set complexTwoSpace) : Prop :=
     Maximal (SupportsFiniteMeridians V W S) P
lemma MaximalMeridianSupport.regularSheetGerm (a : MaximalMeridianSupport V W S P) :
    RegularSheetGerm W P := a.1.1
lemma MaximalMeridianSupport.hasFiniteDisjointSupports (a : MaximalMeridianSupport V W S P) :
    HasFiniteDisjointSupports V W S P := a.1.2
lemma MaximalMeridianSupport.subset_of_enlargeable
    (a : MaximalMeridianSupport V W S P)
    (d : RegularSheetGerm W D)
    (e : HasFiniteDisjointSupports V W S (P ∪ D)) : D ⊆ P :=
   subset_union_right.trans (a.2 (show SupportsFiniteMeridians V W S (P ∪ D) from ⟨a.regularSheetGerm.union d, e⟩)
     subset_union_left)

lemma MaximalMeridianSupport.locally_constant_on_regularLocus
   (a : MaximalMeridianSupport V W S P) (h : SupportConditions V W S) :
   ∀x∈regularLocus W,∀ᶠy in 𝓝 x, y∈regularLocus W→(x∈P ↔ y∈P):=by
  intro x i
  obtain ⟨D, q, t,-,-, u⟩ :=
    RegularSheetPoint.pathConnected_diff_finite i (h.ambientOpen.mem_nhds (h.contained (regularLocus_sub i))) univ_mem
  have e : IsPreconnected D := by simpa using (u ∅ finite_empty).isConnected.isPreconnected
  have k (r : (P ∩ D).Nonempty) : D ⊆ P := a.subset_of_enlargeable q (a.hasFiniteDisjointSupports.propagate_connected h a.regularSheetGerm q r e)
  filter_upwards[q.2 _ t] with y z r
  let n := z.mp (regularLocus_sub r)
  exact ⟨fun j => k ⟨_, j, t⟩ n, fun j => k ⟨_, j, n⟩ t⟩

end DifferentialTopology.Handles

end

end

end OAI
