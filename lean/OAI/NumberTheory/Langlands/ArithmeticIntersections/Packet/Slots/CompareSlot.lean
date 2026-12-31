module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Compare
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Slot comparison on a seam

Borrowing the passive on each side, we have the following:
* after meeting D, slot cylinders (including the bare denominators)
  differ by o(m) in distance,
* D almost fills each box modulo its denominator; deficiency o(m).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}

namespace Slots

variable {A : Slots G ι S}

theorem MDS.cyl_slot (h : A.MDS) (P Q : Chart G ι) (X) :
    (A.obj P).cyl (A.obj Q) (A.slot P X) = (A.box (P.cut X) Q).lo :=
  Ivl.cyl_eq (h.has_slot P X) _

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem cyl_slot_zero (P Q : Chart G ι) :
    (A.obj P).cyl (A.obj Q) (A.slot P 0) = (A.box P Q).lo := by
  rw [slot_zero, Ivl.cyl_lo]; rfl

namespace Compare

open Langlands

variable {P Q : Chart G ι}
    {p : Prop} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
    {b : Band l z f m} (c : Compare A P Q b p)

theorem pairL (a) : A.Pair P (c.L a) := ⟨c.mds, c.mobile, c.sep⟩
theorem pairR (a) : A.Pair Q (c.R a) := ⟨c.mds, c.mobile, c.sep.symm⟩

theorem hiL (a) : c.D a ≤ (A.box P (c.L a)).hi :=
  (c.lace.has _).2

theorem hiR (a) : c.D a ≤ (A.box Q (c.R a)).hi := by
  rw [box_comm]
  exact (c.lace.has _).2

theorem kernelL (a X) :
    c.D a ⊓ (A.obj P).cyl (A.obj (c.L a)) (A.slot P X) =
      A.lost P.pack.chart Q.pack.chart (c.D a) (P.base + X) (Q.base + c.v a) := by
  rw [c.mds.cyl_slot, lost, ← Chart.cut_cut, ← Q.pack.chart.cut_cut, P.chart_cut, Q.chart_cut]
  rfl

theorem kernelR (a Y) :
    c.D a ⊓ (A.obj Q).cyl (A.obj (c.R a)) (A.slot Q Y) =
      A.lost P.pack.chart Q.pack.chart (c.D a) (P.base + c.u a) (Q.base + Y) := by
  rw [c.mds.cyl_slot, lost, ← Chart.cut_cut, ← Q.pack.chart.cut_cut, P.chart_cut, Q.chart_cut,
    A.box_comm (Q.cut Y)]
  rfl

theorem dist_slot {X : MP G ι} (j : p → X.Jordan) :
    b.isScale.Le
      (fun a => dist
        (c.D a ⊓ (A.obj P).cyl (A.obj (c.L a)) (A.slot P X))
        (c.D a ⊓ (A.obj Q).cyl (A.obj (c.R a)) (A.slot Q (X.zoom z))))
      (fun _ => 0) := by
  rcases lt_or_ge X.mass P.width with h | h
  · have l := c.bendL j h
    have r := c.bendR (fun hg => (j hg).zoom _) (c.mass_lt_iff.mpr h)
    refine ((c.lace.gap l r).add (c.lace.gap r l)).transfer (.of_forall fun a => ?_)
    simp [c.kernelL, c.kernelR, Cut.dist_eq_gap, c.together]
  · have k : Q.width ≤ (X.zoom z).mass := not_lt.mp (c.mass_lt_iff.not.mpr h.not_gt)
    refine b.isScale.of_eventually (.of_forall fun a => ?_)
    rw [(c.mds.slot_full _).mpr h, (c.mds.slot_full _).mpr k, Ivl.cyl_hi, Ivl.cyl_hi,
      ← box_def, ← box_def, inf_eq_left.mpr (c.hiL a), inf_eq_left.mpr (c.hiR a),
      dist_self]

theorem dist_lo :
    b.isScale.Le
      (fun a => dist (c.D a ⊓ (A.box P (c.L a)).lo) (c.D a ⊓ (A.box Q (c.R a)).lo))
      (fun _ => 0) := by
  simpa only [MP.zoom_zero, cyl_slot_zero] using c.dist_slot (X := 0) (fun _ => .zero)

private theorem deficiency {I : Ivl S} {D : Cut S} (h : D ≤ I.hi) :
    I.hi.gap (D ⊔ I.lo) = I.rk - D.gap (D ⊓ I.lo) := by
  rw [Cut.gap_of_ge (sup_le h I.le), I.rk_def, Cut.rk_sup, Cut.gap_of_ge inf_le_left]
  ring

theorem deficiencyL :
    b.isScale.Le (fun a => (A.box P (c.L a)).hi.gap (c.D a ⊔ (A.box P (c.L a)).lo))
      (fun _ => 0) := by
  have k := c.bendL (X := 0) (fun _ => .zero) (by simpa using c.posP)
  refine (c.lace.loss k).2.transfer ?_
  filter_upwards [b.pos, c.widthL] with a h e
  rw [sub_zero, deficiency (c.hiL a), (c.pairL a).rk_box, e, max_eq_left h.le,
    max_eq_left c.posP.le, ← cyl_slot_zero P (c.L a), c.kernelL]
  rw [Seam.target, add_zero, MP.mass_add, c.mass_V, Chart.width_chart, Chart.width_chart]
  simp only [Chart.width]
  apply le_of_eq
  ring

theorem deficiencyR :
    b.isScale.Le (fun a => (A.box Q (c.R a)).hi.gap (c.D a ⊔ (A.box Q (c.R a)).lo))
      (fun _ => 0) := by
  have k := c.bendR (Y := 0) (fun _ => .zero) (by simpa using c.posQ)
  refine (c.lace.loss k).2.transfer ?_
  filter_upwards [b.pos, c.widthR] with a h e
  rw [sub_zero, deficiency (c.hiR a), (c.pairR a).rk_box, e,
    max_eq_left (mul_pos (scale_pos z) h).le, max_eq_left c.posQ.le,
    ← cyl_slot_zero Q (c.R a), c.kernelR]
  rw [Seam.target, add_zero, MP.mass_add, c.mass, Chart.width_chart, Chart.width_chart]
  simp only [Chart.width]
  apply le_of_eq
  ring

end Compare
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
