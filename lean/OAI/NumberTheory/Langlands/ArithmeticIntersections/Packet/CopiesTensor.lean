module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Tensor of coordinate copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat}

theorem axis_copies (K : Finset Key) : (axis K : Cut S) = copies K ⊤ := by
  simpa only [axis_singleton, copies] using (sup_axis_singleton (S := S) K).symm

theorem mem_copies {K : Finset Key} {p : S.pred Mat.one} {x : Pt S} :
    x ∈ copies K p ↔ x.In K ∧ ∀ k, S.model.mem p (x k) := by
  classical
  induction K using Finset.induction_on generalizing x with
  | empty =>
    rw [copies, Finset.sup_empty, mem_bot]
    constructor
    · rintro rfl
      exact ⟨Pt.zero_in _, fun _ => S.model.zero_mem _⟩
    · exact fun h => Pt.ext fun k => h.1 k (by simp)
  | @insert k K hk ih =>
    constructor
    · intro h
      refine ⟨mem_axis.mp (copies_le _ _ h), ?_⟩
      rw [copies, Finset.sup_insert] at h
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp h
      obtain ⟨ys, ym⟩ := mem_place_single.mp hy
      intro l
      refine S.model.add_mem ?_ ((ih.mp hz).2 l)
      by_cases hl : l = k
      · exact hl ▸ ym
      rw [ys l hl]; exact S.model.zero_mem _
    · rintro ⟨xs, xm⟩
      rw [copies, Finset.sup_insert]
      let y := (Frame.single k).pack (x k)
      have ys : y.In {k} := Frame.in_single _ _
      have ym l : S.model.mem p (y l) := by
        by_cases hl : l = k
        · simpa [hl, y] using xm k
        rw [ys l hl]; exact S.model.zero_mem _
      refine mem_sup.mpr ⟨y, mem_place_single.mpr ⟨ys, ym _⟩, x-y, ih.mpr ?_, by abel⟩
      refine ⟨?_, fun l => S.model.sub_mem (xm l) (ym l)⟩
      intro l hl
      rw [Pt.sub_apply]; apply sub_eq_zero.mpr
      by_cases he : l = k
      · simp [he, y]
      rw [xs l (by simpa [he] using hl), ys l he]

open scoped Pointwise
theorem tensor_copies [DecidableEq Key] (K L : Finset Key) (p q : S.pred Mat.one) :
    (copies K p).tensor (copies L q) = copies (K + L) (p ⊓ q) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨D, hd, rfl⟩ := mem_tensor.mp hx
    have nn (k l) (h : D (k, l) ≠ 0) : k ∈ K ∧ l ∈ L :=
      ⟨of_not_not (fun e => h ((mem_copies.mp (hd.1 l)).1 k e)),
       of_not_not (fun e => h ((mem_copies.mp (hd.2 k)).1 l e))⟩
    refine mem_copies.mpr ⟨?_, ?_⟩
    · intro r hr
      rw [Table.contract_apply]
      suffices hh : ∀ k l : Key, k + l = r → D (k, l) = 0 by
        exact (finsum_congr (g := fun _ => 0) (by
          rintro ⟨k, l⟩; split; exact hh k l ‹_›; rfl)).trans finsum_zero
      intro k l he
      by_contra h
      exact hr (Finset.mem_add.mpr ⟨_, (nn k l h).1, _, (nn k l h).2, he⟩)
    · intro r
      rw [Table.contract_apply, finsum_eq_sum_of_support_subset _ (s := K ×ˢ L)]
      · refine (S.model.subgroup (p ⊓ q)).sum_mem ?_
        rintro ⟨k, l⟩ _
        split
        · change S.model.mem _ _
          rw [S.model.mem_inf]
          exact ⟨(mem_copies.mp (hd.1 l)).2 k, (mem_copies.mp (hd.2 k)).2 l⟩
        · exact S.model.zero_mem _
      · rintro ⟨k, l⟩ h
        exact Finset.mem_product.mpr (nn k l (fun e => h (by simp [e])))
  · apply Finset.sup_le
    intro r hr x hx
    obtain ⟨k, hk, l, hl, e⟩ := Finset.mem_add.mp hr
    obtain ⟨xs, xm⟩ := mem_place_single.mp hx
    let D : Table S := fun a => if a = (k, l) then x r else 0
    have dne (a) (h : a ≠ (k, l)) : D a = 0 := ite_eq_right h
    have dm (a) : S.model.mem p (D a) ∧ S.model.mem q (D a) := by
      rw [← S.model.mem_inf]
      simp only [D]
      split
      · exact xm
      · exact S.model.zero_mem _
    refine mem_tensor.mpr ⟨D, ⟨?_, ?_⟩, ?_⟩
    · intro j
      exact mem_copies.mpr
        ⟨fun i hi => dne _ (by rintro he; exact hi ((Prod.mk.inj he).1.symm ▸ hk)),
         fun i => (dm _).1⟩
    · intro i
      exact mem_copies.mpr
        ⟨fun j hj => dne _ (by rintro he; exact hj ((Prod.mk.inj he).2.symm ▸ hl)),
         fun j => (dm _).2⟩
    · apply Pt.ext
      intro a
      rw [Table.contract_apply, finsum_eq_single _ (k, l)]
      · simp only [e]
        split_ifs with h
        · subst a
          exact ite_eq_left rfl
        · exact (xs _ (Ne.symm h)).symm
      exact fun b hb => by simp [dne b hb]

end Cut

open scoped Pointwise

theorem Pack.card_add_keys [DecidableEq Key] {p q : Pack} (h : p.wire ≠ q.wire) :
    (p.keys + q.keys).card = p.width * q.width := by
  classical
  rw [← p.card_keys, ← q.card_keys, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun x _ => x.1 + x.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    exact Finset.mem_add.mpr ⟨_, (Finset.mem_product.mp h).1, _, (Finset.mem_product.mp h).2, rfl⟩
  · rintro ⟨x, y⟩ h₁ ⟨x', y'⟩ h₂ e
    simp only [Finset.mem_product, Pack.mem_keys] at h₁ h₂
    obtain ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩⟩ := h₁
    obtain ⟨⟨i', _, rfl⟩, ⟨j', _, rfl⟩⟩ := h₂
    have : i = i' := by simpa [h, h.symm] using congrArg (fun k : Key => k.1 p.wire) e
    subst i'
    exact Prod.ext rfl (add_left_cancel e)
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
