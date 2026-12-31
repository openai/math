module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Frame rank calculations for row packing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

namespace Panel

variable (P : Panel T)

abbrev row (X : MP G ℝ) := P.den X 0
abbrev col (Y : MP G ℝ) := P.den 0 Y

def swap : Panel T := ⟨P.q, P.p, P.ne.symm⟩

lemma swap_box : P.swap.box = P.box := Ivl.tensor_comm ..

lemma swap_den (X Y) : P.swap.den X Y = P.den Y X :=
  congrArg Ivl.lo (P.cut Y X).swap_box

lemma At.swap {P : Panel T} {i d e} (hp : P.At i d e) :
    P.swap.At i e d :=
  ⟨⟨hp.fresh.2,hp.fresh.1⟩,hp.right,hp.left⟩


end Panel

namespace Geometry

open Langlands

variable (w : Geometry T) (P : Panel T)
include w

lemma row_sup (X X' : MP G ℝ) : P.row (X ⊔ X') = P.row X ⊔ P.row X' := by
  simpa using w.den_sup P X 0 X' 0

lemma den_split (X Y : MP G ℝ) : P.den X Y = P.row X ⊔ P.col Y := by
  simpa only [sup_of_le_left (show (0 : MP G ℝ) ≤ X from zero_le),
    sup_of_le_right (show (0 : MP G ℝ) ≤ Y from zero_le)] using w.den_sup P X 0 0 Y

lemma rk_den (X Y : MP G ℝ) : (P.den X Y).rk =
    P.box.hi.rk - max (P.d - X.mass) 0 * max (P.e - Y.mass) 0 := by
  rw [← w.gap_den, Cut.gap_of_ge (w.has_den P X Y).2]
  ring

lemma separate {X A : MP G ℝ} (h : X + A = X ⊔ A) (hle : X.mass + A.mass ≤ P.d)
    (Y : MP G ℝ) : P.den X Y ⊓ P.den A Y ≤ P.col Y := by
  rw [← Cut.gap_nonpos, Cut.gap_of_ge (le_inf (w.den_mono P zero_le le_rfl)
    (w.den_mono P zero_le le_rfl)), Cut.rk_inf, ← w.den_sup, sup_idem, ← h]
  simp only [w.rk_den, MP.mass_add, MP.mass_zero]
  have hx := X.mass_nonneg
  have ha := A.mass_nonneg
  generalize max (P.e - Y.mass) 0 = r
  repeat' rw [max_eq_left (by linarith)]
  ring_nf
  exact le_rfl

lemma corner_sup {X A : MP G ℝ} (h : X + A = X ⊔ A) (hle : X.mass + A.mass ≤ P.d)
    (Y : MP G ℝ) :
    P.row (X + A) ⊓ P.col Y ≤ P.row X ⊓ P.col Y ⊔ P.row A ⊓ P.col Y := by
  have sep := w.separate P h hle Y
  rw [w.den_split, w.den_split] at sep
  have aux : P.row A ⊓ (P.row X ⊔ P.col Y) ≤ P.row A ⊓ P.col Y :=
    le_inf inf_le_left (le_trans (le_inf inf_le_right (inf_le_left.trans le_sup_left)) sep)
  rw [h, w.row_sup, sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ inf_le_right]
  refine le_inf ?_ inf_le_right
  refine le_trans (inf_le_inf_left _ (show P.col Y ≤ P.row X ⊔ P.col Y from le_sup_right)) ?_
  rw [sup_inf_assoc_of_le _ le_sup_left]
  exact sup_le le_sup_right (aux.trans le_sup_left)

lemma row_size {X : MP G ℝ} (h : X.mass ≤ P.d) (he : 0 ≤ P.e) :
    P.box.size (P.row X) = X.mass * P.e := by
  have hd := X.mass_nonneg.trans h
  unfold Panel.row
  rw [Ivl.size_def]
  rw [← P.den_zero, w.rk_den, w.rk_den, MP.mass_zero, sub_zero, sub_zero,
    max_eq_left hd, max_eq_left he, max_eq_left (sub_nonneg.mpr h)]
  ring

lemma row_full {X : MP G ℝ} (h : X.mass = P.d) : P.row X = P.box.hi := by
  refine le_antisymm (w.has_den ..).2 (Cut.gap_eq_zero.mp ?_)
  simp [Panel.row, w.gap_den, h]

lemma flat_row {i} (hp : P.Fresh i) {X : MP G ℝ} (hx : X.Fresh i) :
    (T.gauge i).Flat (P.row X) :=
  w.flat (hp.cut hx (MP.fresh_zero i))

lemma flat_col {i} (hp : P.Fresh i) {Y : MP G ℝ} (hy : Y.Fresh i) :
    (T.gauge i).Flat (P.col Y) :=
  w.flat (hp.cut (MP.fresh_zero i) hy)

end Geometry

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
