module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Compare.CompareMenu
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# From aligned seams to menu covariance

Having even one family of aligned estimates per pair of packet parents
and zoom suffices. First compare Jordan menus on chart pairs sharing an
external wire; extend by continuity. Then change both sides using fresh wires.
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

/-- Comparison hypothesis: there are sufficient aligned seams. -/
structure Comparable (A : Slots G ι S) : Prop where
  mds : A.MDS
  mobile : A.Mobile
  families {p q : Pack} (sep : p.wire ≠ q.wire) (z : TimeGroup G) :
    ∃ (α : Type) (l : Filter α) (f : α → Profile G) (m : α → ℝ) (b : Band l z f m)
      (D : α → Cut S), l.NeBot ∧ (∀ a, Supports {p.wire, q.wire} (D a)) ∧
        A.Lace p.chart q.chart b D True

namespace Comparable

open Langlands

variable {κ : Type} [Fintype κ] {P Q R : Chart G ι} {z : TimeGroup G}
  {A : Slots G ι S} (h : A.Comparable)

include h

theorem serving_nil (sep : P.wire ≠ Q.wire) (w : P.width ≤ 0) (X Y : κ → MP G ι) :
    A.serving P Q X Y = 0 := by
  have a := h.mobile.apart_items sep X Y
  have b := Ivl.has_stencil (h.mds.has_items P X) (h.mds.has_items Q Y)
  have s := b.size_le
  rw [Ivl.rk_tensor (A.bare_obj Q) a.fst.symm.fst, h.mds.rk_obj, max_eq_right w, zero_mul] at s
  exact le_antisymm s b.size_nonneg

theorem serving_limit {p : Pack} (d : p.wire ≠ Q.wire) {u : ℕ → MP G ι}
    {X : ℕ → κ → MP G ι} {v : MP G ι} {V : κ → MP G ι}
    (hu : Tendsto u atTop (𝓝 v)) (hx : ∀ i, Tendsto (X · i) atTop (𝓝 (V i)))
    (Y : κ → MP G ι) :
    Tendsto (fun n => A.serving ⟨p, u n⟩ Q (X n) Y) atTop
      (𝓝 (A.serving ⟨p, v⟩ Q V Y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg)
    (fun n => serving_change h.mds h.mobile d (u n) v (X n) V Y)
  simpa using ((hu.dist (tendsto_const_nhds (x := v))).add
    (tendsto_finsetSum Finset.univ (fun i _ => (hu.add (hx i)).dist
      (tendsto_const_nhds (x := v + V i))))).mul_const (A.obj Q).hi.rk

variable [Nonempty ι] [SecondCountableTopology G]

theorem serving_jordan (d : P.wire ≠ Q.wire) (dp : P.wire ≠ R.wire) (dq : Q.wire ≠ R.wire)
    (w : P.width = scale z * Q.width) (jp : P.base.Jordan) (jq : Q.base.Jordan)
    (X Y : κ → MP G ι) (j : ∀ i, (X i).Jordan) :
    A.serving P R X Y = A.serving Q R (fun i => (X i).zoom z) Y * scale z := by
  rcases le_or_gt P.width 0 with hp|hp
  · have hq : Q.width ≤ 0 := le_of_not_gt fun q => not_lt.mpr hp
      (w.symm ▸ mul_pos (scale_pos z) q)
    rw [h.serving_nil dp hp, h.serving_nil dq hq, zero_mul]
  obtain ⟨α, l, f, m, b, D, ne, supports, lace⟩ := h.families d z
  obtain ⟨u, hu⟩ := MP.exists_mass G ι hp.le
  obtain ⟨U, ju, -, eu, -⟩ := MP.exists_jordan_approx u zero_lt_one
  let c : A.Compare P Q b True :=
    ⟨⟨h.mds, h.mobile, d⟩, w, hp, fun _ => jp, fun _ => jq, D, supports, lace, U, ju,
      eu.trans hu⟩
  exact c.serving_eq dp dq X Y (fun i _ => j i)

theorem serving_distinct (d : P.wire ≠ Q.wire)
    (dp : P.wire ≠ R.wire) (dq : Q.wire ≠ R.wire)
    (w : P.width = scale z * Q.width) (X Y : κ → MP G ι) :
    A.serving P R X Y = A.serving Q R (fun i => (X i).zoom z) Y * scale z := by
  obtain ⟨s, j, -, e, -, hs⟩ := MP.exists_smoothing G ι
  have tx i : Tendsto (fun n => (s n (X i)).zoom z) atTop (𝓝 ((X i).zoom z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [MP.dist_zoom, zero_div] using
      (tendsto_iff_dist_tendsto_zero.mp (hs (X i))).div_const (scale z)
  have t := h.serving_limit (p := P.pack) dp (hs P.base) (X := fun n i => s n (X i))
    (V := X) (fun i => hs _) Y
  have t' := h.serving_limit (p := Q.pack) dq (hs Q.base) (X := fun n i => (s n (X i)).zoom z)
    (V := fun i => (X i).zoom z) tx Y
  refine tendsto_nhds_unique_of_eventuallyEq t (t'.mul_const (scale z)) (.of_forall fun n => ?_)
  refine h.serving_jordan (P := ⟨P.pack, s n P.base⟩) (Q := ⟨Q.pack, s n Q.base⟩)
    (z := z) d dp dq ?_ (j _ _) (j _ _) (fun i => s n (X i)) Y (fun i => j _ _)
  simpa only [Chart.width, e] using w

omit h [SecondCountableTopology G] in
private theorem fresh (P Q R : Chart G ι) (r : ℝ) :
    ∃ S : Chart G ι, S.width = r ∧ S.wire ≠ P.wire ∧ S.wire ≠ Q.wire ∧ S.wire ≠ R.wire := by
  have u : Local {P.wire, Q.wire, R.wire} := ((Local.singleton _).insert _).insert _
  simpa using u.exists_width G ι r

theorem serving_left (dp : P.wire ≠ R.wire) (dq : Q.wire ≠ R.wire)
    (w : P.width = scale z * Q.width) (X Y : κ → MP G ι) :
    A.serving P R X Y = A.serving Q R (fun i => (X i).zoom z) Y * scale z := by
  obtain ⟨T, e, tp, tq, tr⟩ := fresh P Q R P.width
  rw [← h.serving_distinct tq tr dq (e.trans w)]
  simpa using h.serving_distinct (z := 1) tp.symm dp tr (by simp [e]) X Y

omit h [SecondCountableTopology G] [Nonempty ι] [Group G] [IsTopologicalGroup G]
  [BorelSpace G] [CompactSpace G] in
private theorem flip (P Q : Chart G ι) (X Y : κ → MP G ι) :
    A.serving P Q X Y = A.serving Q P Y X := by
  rw [serving, serving, box_comm, menu_comm]

theorem covariant : A.Covariant := by
  intro P Q P' Q' d d' z w pw qw κ _ X Y
  obtain ⟨T, e, tq, tq', -⟩ := fresh Q Q' P P.width
  have a : A.serving P Q X Y = A.serving T Q X Y := by
    simpa using h.serving_left (z := 1) d tq (by simp [e]) X Y
  change A.serving P Q X Y = _ * A.serving P' Q' _ _
  rw [a, flip, h.serving_left tq.symm tq'.symm qw Y X, flip Q' T,
    h.serving_left tq' d' (e.trans pw)]
  rw [mul_assoc, mul_comm]

end Comparable
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
