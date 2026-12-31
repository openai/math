module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SoftShift

/-!
# Copying packet predicates along an axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut

open Finset
variable {S : PP Mat}

open Classical
private theorem split (X : Cut S) (K : Finset Key) (k : Key) :
    X ⊗ᵤ axis (insert k K) ≤ X ⊗ᵤ axis {k} ⊔ X ⊗ᵤ axis K := by
  intro x h
  obtain ⟨D,hd,rfl⟩ := mem_tensor.mp h
  let A : Table S := fun p => if p.2 = k then D p else 0
  let B : Table S := fun p => if p.2 = k then 0 else D p
  have cons : ∀ p : Key × Key, p ∉ (X.keys ×ˢ insert k K) → D p = 0 := by
    rintro ⟨n,l⟩ h
    by_cases e : l ∈ insert k K
    · exact X.in_keys (hd.1 l) _ (fun h' => h (mem_product.mpr ⟨h',e⟩))
    · exact mem_axis.mp (hd.2 n) _ e
  apply mem_sup.mpr
  refine ⟨A.contract, mem_tensor.mpr ⟨A,⟨?_,?_⟩,rfl⟩,
    B.contract, mem_tensor.mpr ⟨B,⟨?_,?_⟩,rfl⟩, ?_⟩
  · intro l
    have : A.col l = if l=k then D.col l else 0 := by split <;> ext <;> simp_all [Table.col,A]
    rw [this]
    split
    · exact hd.1 _
    · exact zero_mem _
  · intro n
    apply mem_axis.mpr
    intro l hl
    simp [Table.row, A, show l ≠ k by simpa using hl]
  · intro l
    have : B.col l = if l=k then 0 else D.col l := by split <;> ext <;> simp_all [Table.col,B]
    rw [this]
    split
    · exact zero_mem _
    · exact hd.1 _
  · intro n
    apply mem_axis.mpr
    intro l hl
    have hl : l ∉ K := hl
    simp [Table.row, B]
    intro e
    exact cons _ (by simp [hl,e])
  · funext r
    change A.contract r + B.contract r = D.contract r
    simp only [Table.contract_apply]
    rw [← finsum_add_distrib]
    · apply finsum_congr
      intro p
      by_cases e : p.2 = k <;> simp [A,B,e]
    all_goals
      refine (X.keys ×ˢ insert k K).finite_toSet.subset ?_
      intro p hp
      simp only [Function.mem_support] at hp
      by_contra ne
      simp [A,B,cons p ne] at hp

theorem tensor_axis_insert (X : Cut S) (K : Finset Key) (k : Key) :
    X ⊗ᵤ axis (insert k K) = X ⊗ᵤ axis {k} ⊔ X ⊗ᵤ axis K :=
  le_antisymm (split X K k)
    (sup_le (tensor_mono le_rfl (axis_mono (singleton_subset_iff.mpr (mem_insert_self ..))))
      (tensor_mono le_rfl (axis_mono (subset_insert ..))))

theorem sup_tensor_axis (X Y : Cut S) (K : Finset Key) :
    (X ⊔ Y) ⊗ᵤ axis K = X ⊗ᵤ axis K ⊔ Y ⊗ᵤ axis K := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K _ ih =>
    simp only [tensor_axis_insert, tensor_axis_singleton, rekey_sup, ih]
    ac_rfl

theorem tensor_axis_place (p : S.pred Mat.one) (K : Finset Key) :
    place (.single 0) p ⊗ᵤ axis K = copies K p := by
  induction K using Finset.induction_on with
  | empty => simp [copies]
  | @insert k K _ ih =>
    rw [tensor_axis_insert, tensor_axis_singleton, ih, rekey_place]
    unfold copies
    rw [Finset.sup_insert]
    congr 2
    exact Frame.ext fun _ => zero_add k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
