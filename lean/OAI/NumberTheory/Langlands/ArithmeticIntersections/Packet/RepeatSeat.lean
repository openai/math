module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot

/-!
# Saturating a tensor axis by repetition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

omit [LinearOrder ι] in
theorem MP.mass_repeat (f : Profile G) (u : Finset ι) :
    (show MP G ι from u.sup (fun i => Finsupp.single i f)).mass = u.card * f.mass := by
  classical
  have k : Pairwise fun i j : ι => Disjoint (Finsupp.single i f).support (Finsupp.single j f).support := by
    intro i j ne
    exact Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset (by simp [ne])
  rw [← MP.sum_eq_sup_epochs k, MP.mass_sum]
  simp only [MP.mass_single, Finset.sum_const, nsmul_eq_mul]

namespace Forum

variable (T : Forum G ι S) {p : Pack} {B : Cut S}

theorem repeat_seat (a : Apart p.wire B) (f : Profile G) (u : Finset ι) :
    T.slots.atPack p (u.sup (fun i => .single i f)) ⊗ᵤ B =
      u.sup (fun i => T.slots.atPack p (.single i f) ⊗ᵤ B) := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty]
    change T.slots.atPack p 0 ⊗ᵤ B = ⊥
    rw [T.slotMDS.atPack_zero, Cut.bot_tensor]
  | insert _ _ hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, T.slotMDS.atPack_sup, ← ih]
    exact (T.mobile.upright ..).sup_tensor (T.mobile.upright ..) a

theorem saturate [NoMinOrder ι] (a : Apart p.wire B) (j : ι)
    {f : Profile G} (m : 0 < f.mass) :
    ∃ u : Finset ι, (∀ i ∈ u, i < j) ∧ (↑u.card : ℝ) ≤ p.size / f.mass + 1 ∧
      Cut.axis p.keys ⊗ᵤ B = u.sup (fun i => T.slots.atPack p (.single i f) ⊗ᵤ B) := by
  obtain ⟨u, h, k⟩ := (Iio_infinite j).exists_subset_card_eq ⌈p.size / f.mass⌉₊
  refine ⟨u, fun _ hi => h hi, ?_, ?_⟩
  · rw [k]; exact (Nat.ceil_lt_add_one (div_nonneg p.size_pos.le m.le)).le
  · rw [← T.repeat_seat a, (T.slotMDS.atPack_full p).mpr]
    rw [MP.mass_repeat, k]
    exact (div_le_iff₀ m).mp (Nat.le_ceil _)

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
