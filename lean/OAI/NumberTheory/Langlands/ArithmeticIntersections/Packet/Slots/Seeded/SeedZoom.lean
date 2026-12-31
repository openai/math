module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded
public import OAI.NumberTheory.Langlands.SlotPeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CompareSoft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeedCov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit

/-!
# Seed estimates and generation imply zoom price transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable [SecondCountableTopology G] [T2Space G]
  {ι : Type} [LinearOrder ι] [NoMinOrder ι]
  {S : Space} {h : S.Gauge} {A : Slots G ι S} {j : ι}

namespace Slots.Seeded

open Langlands

variable (s : A.Seeded) (g : A.Generated) (u : A.Period h j)
  {r : ℝ} {P Q : Chart G ι} {z : TimeGroup G}

include s g u

private theorem distinct (hr : 0 ≤ r) (d : P.wire ≠ Q.wire)
    (fp : P.Fresh j) (fq : Q.Fresh j) (w : P.width = scale z * Q.width)
    (X : MP G ι) :
    h.soft r r (A.slot P X) = h.soft r r (A.slot Q (X.zoom z)) * scale z := by
  have : Nonempty ι := ⟨j⟩
  rcases le_or_gt P.width 0 with hp|hp
  · have hq : Q.width ≤ 0 := le_of_not_gt fun q => not_lt.mpr hp
      (w.symm ▸ mul_pos (scale_pos z) q)
    rw [(s.mds.slot_full P).mpr (hp.trans (MP.mass_nonneg _)),
      (s.mds.slot_full Q).mpr (hq.trans (MP.mass_nonneg _)),
      h.soft_flat (u.flat_obj fp).2, h.soft_flat (u.flat_obj fq).2, zero_mul]
  obtain ⟨Y, hy, fy, -⟩ := MP.exists_fresh_mass_sup j X hp.le
  obtain ⟨U, ju, su, eu, -⟩ := MP.exists_jordan_approx Y zero_lt_one
  have l := (s.law g s.covariant (P := P.pack.chart) (Q := Q.pack.chart)
    d (Band.thin z)).lace
  let c : A.Compare P Q (Band.thin z) False :=
    ⟨⟨s.mds, s.mobile, d⟩, w, hp, False.elim, False.elim,
      fun a => A.tri P.pack.chart Q.pack.chart a.profile,
      fun a => s.mobile.tri_support P.pack.chart Q.pack.chart a.profile,
      l, U, ju, eu.trans hy⟩
  refine c.soft_eq hr u ?_ fp fq ?_ ?_ X
  · exact fun a => u.flat_tri g (P := P.pack.chart) (Q := Q.pack.chart)
      d (P.pack.fresh_chart _) (Q.pack.fresh_chart _) a.profile
  · intro a
    refine fq.cut (f := c.v a) fun i hi => fy i (su ?_)
    have t : i ∈ (U.zoom z).support := Finsupp.support_smul hi
    rwa [MP.support_zoom] at t
  · intro a
    exact fp.cut (f := c.u a) (fun i hi => fy i (su (Finsupp.support_smul hi)))

theorem soft_zoom (hr : 0 ≤ r) (fp : P.Fresh j) (fq : Q.Fresh j)
    (w : P.width = scale z * Q.width) (X : MP G ι) :
    h.soft r r (A.slot P X) = h.soft r r (A.slot Q (X.zoom z)) * scale z := by
  have b : Local {P.wire, Q.wire} := (Local.singleton _).insert _
  obtain ⟨T, e, ft, sep⟩ := b.exists_width_fresh G j P.width
  simp at sep
  have a : h.soft r r (A.slot T X) = h.soft r r (A.slot P X) := by
    simpa using distinct (z := 1) s g u hr sep.1 ft fp (by simp [e]) X
  rw [← a]
  exact distinct s g u hr sep.2 ft fq (e.trans w) X

theorem cut_zoom (fp : P.Fresh j) (fq : Q.Fresh j)
    (w : P.width = scale z * Q.width) (X : MP G ι) :
    h.cut (A.slot P X) = ENNReal.ofReal (scale z) * h.cut (A.slot Q (X.zoom z)) := by
  have t := h.tendsto_soft (A.slot P X)
  have k := h.tendsto_soft (A.slot Q (X.zoom z))
  refine tendsto_nhds_unique_of_eventuallyEq t
    (ENNReal.Tendsto.const_mul k (Or.inr ?_)) ?_
  · simp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    rw [soft_zoom s g u ha fp fq w, mul_comm, ENNReal.ofReal_mul (scale_pos z).le]

end Slots.Seeded
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
