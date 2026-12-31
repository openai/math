module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Seeing

/-!
# Pin projection for a disjoint net of cuts at zero
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Horizontal

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D)

variable {ι : Type} [Fintype ι]

/-- Disjoint cuts summing to `a`; each output may be raised to observation perch `b i`. -/
structure Netpins (a : D) (m b : ι → D) : Prop where
  eq : a = ∑ i, m i
  nonneg (i : ι) : 0 ≤ m i
  waive (i j) : i ≠ j → F.Waive {m i} (m j)
  raise (i) : F.Waive {m i} (b i)

namespace Netpins

variable {F} {a : D} {m b : ι → D}
variable (n : F.Netpins a m b)

include n

lemma part_le (i) : m i ≤ a := n.eq ▸ Finset.single_le_sum
  (fun j _ => n.nonneg j) (Finset.mem_univ i)

lemma test (i) : F.To {a} 0 {m i} (b i) :=
  (pin_descent F (n.nonneg i) (n.part_le i)).trans
    (F.to_up _ (n.raise i).nonneg)

omit n [IsOrderedAddMonoid D] in
private lemma zero_iff {a : D} {x} :
    (F.cut ∅ a 0).f x = 0 ↔ (F.res (Set.empty_subset {a}) 0).f x = 0 := by
  unfold cut
  change (F.res (Set.empty_subset (insert a ∅)) 0).f x = 0 ↔ _
  rw [show (insert a ∅ : Set D) = {a} by simp]

private lemma pre (i) (x) :
    (n.test i).map.f ((F.res (Set.empty_subset {a}) 0).f x) =
      (F.up _ (n.raise i).nonneg).f ((F.res (Set.empty_subset {m i}) 0).f x) :=
  (To.map_trans ..).trans (To.map_trans ..).symm

lemma zero {x} (h : ∀ i, (n.test i).map.f x = 0) : x = 0 := by
  obtain ⟨x,rfl⟩ := F.res_surj (Set.empty_subset _) _ x
  rw [← zero_iff,n.eq]
  refine cut_sum_zero (fun i _ => n.nonneg i)
    (fun i _ j _ hij => by simpa using n.waive i j hij) fun i _ => ?_
  apply zero_iff.mpr
  apply (n.raise i).monic.inj_of (n.raise i).nonneg (by simp)
  rw [map_zero, ← n.pre, h]

lemma sep {x y} (h : ∀ i, (n.test i).map.f x = (n.test i).map.f y) : x = y :=
  sub_eq_zero.mp (n.zero fun i => by rw [map_sub,h,sub_self])

private lemma toll_waive (i : ι) (s : Finset ι) (hi : i ∉ s) :
    F.Waive {m i} (∑ j ∈ s, m j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | @insert j s hj ih =>
    obtain ⟨ne,hi⟩ : i ≠ j ∧ i ∉ s := by simpa using hi
    rw [Finset.sum_insert hj]
    exact (n.waive i j ne).add (ih hi)

lemma single (i : ι) (x : F.slot {m i} (b i)) :
    ∃ y, (n.test i).map.f y = x ∧ ∀ j ≠ i, (n.test j).map.f y = 0 := by
  classical
  let t := ∑ j ∈ Finset.univ.erase i, m j
  have h := n.toll_waive i (Finset.univ.erase i) (by simp)
  have ht : -t ≤ 0 := neg_nonpos.mpr h.nonneg
  let u := F.to_of (Set.empty_subset {a}) ht
  have ok (j) : -t ≤ b j := ht.trans (n.raise j).nonneg
  obtain ⟨z,hz⟩ := ((h.add (n.raise i)).bij_of (ok i) (by rw [← add_assoc, neg_add_cancel,zero_add])).2 x
  obtain ⟨w,rfl⟩ := F.res_surj (Set.empty_subset _) _ z
  have e (j) : (n.test j).map.f (u.map.f w) =
      (F.up _ (ok j)).f ((F.res (Set.empty_subset _) _).f w) :=
    (To.map_trans ..).trans (To.map_trans ..).symm
  refine ⟨_,(e i).trans hz,fun j ne => ?_⟩
  rw [e]
  have le : m j ≤ t := Finset.single_le_sum (fun k _ => n.nonneg k)
    (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩)
  exact (F.guard_mem (Set.mem_singleton _) (n.nonneg j)).zero _
    (((add_le_add le_rfl le).trans (neg_add_cancel t).le).trans (n.raise j).nonneg) _

def cycles :
    (F.slot {a} 0).cycles 0 ≃ₗ[R] (∀ i, (F.slot {m i} (b i)).cycles 0) := by
  refine LinearEquiv.ofBijective (LinearMap.pi fun i => (n.test i).map.cycles 0)
    ⟨fun _ _ h => Subtype.ext (n.sep fun i => congrArg Subtype.val (congrFun h i)), ?_⟩
  intro x
  choose y hy hh using fun i => n.single i (x i).val
  have ge (i) : (n.test i).map.f (∑ j, y j) = (x i).val := by
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ ne => hh j i ne.symm),hy]
  exact ⟨⟨∑ j, y j, n.sep (fun i => by rw [← Hom.p_f,ge]; exact (x i).2.1),
    n.zero (fun i => by rw [← Hom.d_f,ge]; exact (x i).2.2)⟩,
    funext fun i => Subtype.ext (ge i)⟩

lemma test_collect (x : ∀ i, (F.slot {m i} (b i)).cycles 0) (i) :
    (n.test i).map.cycles 0 (n.cycles.symm x) = x i :=
  congrFun (n.cycles.apply_symm_apply x) i

end Netpins
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
