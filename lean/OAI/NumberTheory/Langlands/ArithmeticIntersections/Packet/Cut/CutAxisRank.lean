module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import OAI.NumberTheory.Langlands.PacketArray

/-!
# Ranks of coordinate axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

section
variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}

theorem rk_sup_of_disjoint {X Y : Cut S} (h : Disjoint X Y) :
    (X ⊔ Y).rk = X.rk + Y.rk := by
  rw [rk_sup, disjoint_iff.mp h, Cut.rk_bot, sub_zero]

/-- Block rank as multiple of one-coordinate rank. -/
theorem rk_axis_eq (K : Finset Key) :
    (axis K : Cut S).rk = K.card • (unit : Cut S).rk := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K h ih =>
    have hd : Disjoint (axis {k} : Cut S) (axis K) :=
      (in_axis _).disjoint (in_axis _) (by simpa)
    rw [axis_insert, rk_sup_of_disjoint hd, ih, Finset.card_insert_of_notMem h,
      add_smul, one_smul, add_comm, axis_singleton, unit, rk_place, rk_place]

end

variable {R : Type} [CommRing R] [LinearOrder R] {S : UnitPP R}

@[simp] theorem rk_unit : (unit : Cut S).rk = 1 := by
  rw [unit, rk_place]
  exact S.len_one

@[simp] theorem rk_axis (K : Finset Key) : (axis K : Cut S).rk = K.card := by
  rw [rk_axis_eq, rk_unit, nsmul_one]

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
