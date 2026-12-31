module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Rectangles on repeated predicates
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut

variable {S : PP Mat} (K : Finset Key) (p q : S.pred Mat.one)

private theorem copies_coord {x : Pt S} (h : x ∈ copies K p) (j : Key) :
    S.model.mem p (x j) := by
  classical
  induction K using Finset.induction_on generalizing x with
  | empty =>
    rw [copies, Finset.sup_empty, mem_bot] at h
    rw [h]
    exact S.model.zero_mem _
  | insert k K _ ih =>
    rw [copies, Finset.sup_insert,mem_sup] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    refine S.model.add_mem ?_ (ih hz)
    rcases eq_or_ne j k with rfl|hn
    · exact (mem_place_single.mp hy).2
    rw [(mem_place_single.mp hy).1 j hn]
    exact S.model.zero_mem _

set_option backward.isDefEq.respectTransparency.types false in
theorem mem_copies_iff_coord {x : Pt S} :
    x ∈ copies K p ↔ x.In K ∧ ∀ j, S.model.mem p (x j) := by
  refine ⟨fun h => ⟨le_axis.mp (copies_le ..) h,copies_coord _ _ h⟩, ?_⟩
  classical
  induction K using Finset.induction_on generalizing x with
  | empty =>
    rintro ⟨hx,-⟩
    rw [copies, Finset.sup_empty, mem_bot]
    exact Pt.ext fun j => hx j (by simp)
  | insert k K _ ih =>
    rintro ⟨hx,hm⟩
    rw [copies, Finset.sup_insert,mem_sup]
    let y : Pt S := fun j => if j = k then x j else 0
    let z : Pt S := fun j => if j = k then 0 else x j
    refine ⟨y,mem_place_single.mpr ⟨fun j hj => ite_eq_right hj,by simpa [y] using hm k⟩,
      z,ih ⟨?_,?_⟩,?_⟩
    · intro j hj
      unfold z
      split
      · rfl
      next h => exact hx j (by simp [h,show j ∉ K from hj])
    · intro j
      unfold z
      split
      · exact S.model.zero_mem _
      · exact hm j
    · apply Pt.ext; intro j; by_cases h : j = k <;> simp [y,z,h]

theorem mem_tensor_place_zero {X : Cut S} {x : Pt S} :
    x ∈ X ⊗ᵤ place (.single 0) q ↔ x ∈ X ∧ ∀ j, S.model.mem q (x j) := by
  have i : X.In Set.univ := fun _ _ j hj => False.elim (hj trivial)
  have e : x.slice Set.univ 0 = x := Pt.ext fun _ => by simp [Pt.slice_apply]
  rw [mem_tensor_iff i (in_place_single 0 q) (.singleton_right ..)]
  have ix : x.In Set.univ := fun _ h => (h trivial).elim
  simp [ix, e, mem_place_single, Pt.slice_in,Pt.slice_apply]

theorem copies_tensor_place_zero :
    copies K p ⊗ᵤ place (.single 0) q = copies K (p ⊓ q) := by
  ext
  simp [mem_tensor_place_zero,mem_copies_iff_coord,S.model.mem_inf,forall_and,and_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
