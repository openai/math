module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elbows.TaxElbow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Two-way peel lower bound with taxed access
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

/-- The residual after projecting away the cut kernels. -/
def remSize (A : Slots G ι S) (P Q : Chart G ι) (D : Cut S) (X Y) :=
  D.gap (A.box (P.cut X) (Q.cut Y)).lo

namespace Pair

open Langlands

private theorem drop (D R B : Cut S) {N} (le : R ⊔ B ≤ N) :
    D.gap N + R.gap B ≤ D.gap B + R.gap D := by
  refine (add_le_add (Cut.gap_anti_right le D) le_rfl).trans ?_
  nth_rw 1 [Cut.gap_eq]
  rw [Cut.rk_sup_eq R B, sup_left_comm, Cut.rk_sup_eq R, Cut.rk_sup_eq D]
  linarith only [Cut.gap_anti_right (show D ≤ D ⊔ B from le_sup_left) R]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem seek_epoch {E : Set ι} (e : E.Infinite) (X Y : MP G ι) :
    ∃ i ∈ E, X i = 0 ∧ Y i = 0 := by
  classical
  obtain ⟨i, hi, k⟩ := e.exists_notMem_finset (X.support ∪ Y.support)
  simpa [hi] using (show ∃ i ∈ E, i ∉ X.support ∪ Y.support from ⟨i, hi, k⟩)

variable {A : Slots G ι S} {P Q : Chart G ι}
variable {D : Cut S} {X Y : MP G ι}

private theorem step (h : A.Pair P Q) {s t : Strip G} {i}
    (x : X i = 0) (y : Y i = 0)
    (u : s.mass ≤ P.width - X.mass) (v : t.mass ≤ Q.width - Y.mass) :
    let n := A.remSize P Q D
    let g := (A.tile P Q i s t).gap D
    n (X + .single i s.profile) Y + s.mass * t.mass ≤ n X Y + g ∧
    n X (Y + .single i t.profile) + s.mass * t.mass ≤ n X Y + g := by
  dsimp only [remSize]
  let U : MP G ι := Finsupp.single i s.profile
  let V : MP G ι := Finsupp.single i t.profile
  have eq : A.rect (P.cut X) (Q.cut Y) U V =
      A.tile P Q i s t ⊔ (A.box (P.cut X) (Q.cut Y)).lo :=
    h.mds.rect_cut h.mobile h.sep (MP.add_single_sup x) (MP.add_single_sup y)
  have fee := (h.cut X Y).size_rect U V
  rw [eq, Chart.width_cut, Chart.width_cut, MP.mass_single, MP.mass_single, Strip.mass_profile,
    Strip.mass_profile, min_eq_right (u.trans (le_max_left ..)), min_eq_right (v.trans (le_max_left ..)),
    Ivl.size_def, ← Cut.gap_eq] at fee
  rw [← fee]
  constructor
  · apply drop
    rw [← eq, ← Chart.cut_cut]
    have k : A.rect (P.cut X) (Q.cut Y) U V ≤
        (A.box ((P.cut X).cut U) ((Q.cut Y).cut 0)).lo :=
      sup_le ((Cut.tensor_mono le_rfl (A.slot_le ..)).trans le_sup_left)
        (h.mds.box_cut ..).lo_le
    rwa [Chart.cut_zero] at k
  · apply drop
    rw [← eq, ← Chart.cut_cut]
    have k : A.rect (P.cut X) (Q.cut Y) U V ≤
        (A.box ((P.cut X).cut 0) ((Q.cut Y).cut V)).lo :=
      sup_le ((Cut.tensor_mono (A.slot_le ..) le_rfl).trans le_sup_right)
        (h.mds.box_cut ..).lo_le
    rwa [Chart.cut_zero] at k

private theorem recurrence {α : Type} (F : α → α → ℝ) (x y : α → ℝ) (pos : ∀ X Y, 0 ≤ F X Y)
    {n a b} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sx : ∀ X Y, n ≤ x X → 0 ≤ y Y → ∃ X', x X' = x X - n ∧ F X' Y + a * n ≤ F X Y)
    (sy : ∀ X Y, 0 ≤ x X → n ≤ y Y → ∃ Y', y Y' = y Y - n ∧ F X Y' + b * n ≤ F X Y)
    {X Y} (hx : 0 ≤ x X) (hy : 0 ≤ y Y) :
    a * (x X - n) + b * (y Y - n) ≤ F X Y := by
  obtain ⟨N, h⟩ := exists_nat_gt ((x X + y Y) / n)
  rw [div_lt_iff₀ hn] at h
  induction N generalizing X Y with
  | zero => rw [Nat.cast_zero, zero_mul] at h; exact (h.not_ge (add_nonneg hx hy)).elim
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    rcases le_total n (x X) with e | e
    · obtain ⟨X', z, k⟩ := sx X Y e hy
      have r := ih (X := X') (by rw [z]; exact sub_nonneg.mpr e) hy
        (by rw [z]; linarith only [h])
      rw [z] at r
      linear_combination k + r
    rcases le_total n (y Y) with d | d
    · obtain ⟨Y', z, k⟩ := sy X Y hx d
      have r := ih hx (Y := Y') (by rw [z]; exact sub_nonneg.mpr d)
        (by rw [z]; linarith only [h])
      rw [z] at r
      linear_combination k + r
    · linear_combination pos X Y + a * e + b * d

theorem tax_lower (h : A.Pair P Q) {t : Strip G} {q tax k}
    (hq : 0 < q) (hk : 0 ≤ k) (b : Elbows t q tax k) {E : Set ι} (e : E.Infinite)
    (reach : ∀ i ∈ E, ∀ s u : Strip G, Test t.profile s u →
      (A.tile P Q i s u).gap D ≤ s.mass * tax)
    (hx : q * t.mass ≤ P.width - X.mass) (hy : t.mass ≤ Q.width - Y.mass) :
    k * ((P.width - X.mass - q * t.mass - t.mass) +
      q * (Q.width - Y.mass - t.mass - t.mass)) * t.mass ≤ A.remSize P Q D X Y := by
  have mp := t.mass_pos
  have mq := mul_pos hq mp
  refine le_trans ?_ (recurrence (A.remSize P Q D)
    (fun X => P.width - X.mass - q * t.mass)
    (fun Y => Q.width - Y.mass - t.mass)
    (fun _ _ => Cut.gap_nonneg ..)
    b.needle.mass_pos (mul_nonneg hk mp.le) (mul_nonneg hk mq.le)
    ?_ ?_ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  · linear_combination k * t.mass * b.needle_le + (k * (q * t.mass)) * b.needle_le
  · intro X Y left right
    obtain ⟨i, mem, x, y⟩ := seek_epoch e X Y
    have z := (h.step (D := D) x y (left.trans (sub_le_self _ mq.le))
      (b.front_le.trans (sub_nonneg.mp right))).1
    refine ⟨X + .single i b.needle.profile,
      by rw [MP.mass_add, MP.mass_single, Strip.mass_profile]; ring, ?_⟩
    linear_combination z + b.front_earns + reach i mem _ _ b.first
  · intro X Y left right
    obtain ⟨i, mem, x, y⟩ := seek_epoch e X Y
    have z := (h.step (D := D) x y (b.back_le.trans (sub_nonneg.mp left))
      (right.trans (sub_le_self _ mp.le))).2
    refine ⟨Y + .single i b.needle.profile,
      by rw [MP.mass_add, MP.mass_single, Strip.mass_profile]; ring, ?_⟩
    linear_combination z + b.back_earns + reach i mem _ _ b.second

end Pair
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
