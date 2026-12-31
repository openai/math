module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.ColumnCoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinSaving

/-!
# Probe charge criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum.Probe

open Langlands

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)
variable {A H Y R : Cut S}

private theorem small_meet (d : ∀ᶠ s in thin z, Disjoint A (P.X s)) :
    (massScale z).Le (fun s => (A ⊓ P.U s).rk) (fun _ => 0) := by
  refine ((massScale z).of_eventually ?_).trans P.miss_r
  filter_upwards [d] with s dis
  simpa [dis.eq_bot] using Cut.gap_inf A A (P.U s) (P.X s)

private theorem small_meet_tensor (u : Upright p A) (a : Apart p.wire H)
    (d : ∀ᶠ s in thin z, Disjoint A (P.X s)) :
    (massScale z).Le (fun s => (A ⊗ᵤ H ⊓ P.U s ⊗ᵤ H).rk) (fun _ => 0) := by
  simp only [← u.inf_tensor (P.u _) a, (u.inf (P.u _)).rk a]
  exact (P.small_meet d).mul_right0 H.rk_nonneg

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

/-- Joining a fixed tile can be paid for whenever H specializes into Y and X into
A on enough windows. Any deficiency in R covering Y costs vertical length times
the deficiency. Thus in the weak case we will need a total length bound; in the
strong case with R=Y we can join arbitrarily many tiles. -/
theorem charge_tile (u : Upright p A) (fa : (T.gauge j).Flat A)
    (pos : 0 < A.rk) (d : ∀ᶠ s in thin z, Disjoint A (P.X s))
    (h : (T.gauge j).Flat H) (a : Apart p.wire H) (b : Apart p.wire Y) (c : Apart p.wire R)
    (bud : ∀ r < scale z * A.rk, ∀ᶠ s in thin z,
      (T.gauge j).Budget r (fun W => W.Rect ∧ W.cut (P.X s) ≤ W.cut A ∧ W.cut H ≤ W.cut Y)) :
    P.Charge R (A ⊗ᵤ H) (A.rk * Y.gap R) := by
  have q := scale_pos z
  refine (P.catalyst h a).charge (fa.tensor h)
    (V := fun s => P.V s ⊗ᵤ H) (M := fun s => P.V s ⊗ᵤ Y)
    (v := (H.rk - Y.gap R) / scale z) (mul_pos q pos) ?_ ?_ ?_
  · rw [u.rk a, mul_comm (scale z), mul_assoc, mul_div_cancel₀ _ q.ne', mul_sub]
  · apply IsScale.Le.to_coin
    refine (((P.seed_mass a).ge.sub (P.v_mass.mul_const (Y.gap R)).le).sub
      (P.small_meet_tensor u a d)).transfer (.of_forall fun s => ?_)
    rw [(P.v s).tensor_gap b c, coin, ← mul_assoc, div_mul_cancel₀ _ q.ne']
    exact le_of_eq (by ring)
  · intro r hr
    filter_upwards [bud r hr] with s bs
    refine bs.mono fun W w => ⟨?_, ?_, W.cut_mono (Cut.tensor_mono (P.v_sub s) le_rfl)⟩
    · rw [(P.v s).spec a w.1, (P.v s).spec b w.1]
      exact Cut.tensor_mono le_rfl w.2.2
    · rw [(P.v s).spec a w.1, u.spec a w.1]
      exact Cut.tensor_mono ((W.cut_mono (P.v_le s)).trans w.2.1) le_rfl

variable {i : ι} {f : Profile G}

omit [NoMinOrder ι] [SecondCountableTopology G] [T2Space G] in
theorem disjoint (g : MP G ι) (e : j ∉ g.support) (m : g.mass < p.size) :
    ∀ᶠ s in thin z, Disjoint (T.slots.atPack p g) (P.X s) := by
  filter_upwards [Strip.tendsto_mass_thin z (ge_mem_nhds (sub_pos.mpr m))] with s hs
  apply (T.slotMDS.atPack_interp p).disjoint (T.slotMDS.atPack_zero p)
  · rw [MP.mass_single]
    exact add_le_of_le_sub_left hs
  exact MP.mass_sup_epochs
    ((Finset.disjoint_singleton_right.mpr e).mono_right Finsupp.support_single_subset)

omit [NoMinOrder ι] in
theorem late_budget (e : i < j) {Q : Strip G → S.Window → Prop}
    (bins : Bins (f.zoom z⁻¹) (fun c d => ∀ᶠ s in thin z,
      T.SeatLate p s f c d ∧ Q s (T.horizon j i c d))) {r} (hr : r < scale z * f.mass) :
    ∀ᶠ s in thin z, (T.gauge j).Budget r (fun W => W.Rect ∧
      W.cut (P.X s) ≤ W.cut (T.slots.atPack p (.single i f)) ∧ Q s W) := by
  have m : r < (f.zoom z⁻¹).mass := by
    rwa [Profile.mass_zoom, scale_inv, div_inv_eq_mul, mul_comm]
  exact T.eventually_budget m (.of_forall fun _ => e) (bins.mono fun _ _ hd k => k.mono
    fun _ hs => ⟨T.rect e _ hd.le, hs.1.spec e hd, hs.2⟩)

theorem charge_single (e : i < j) (pos : 0 < f.mass) (m : f.mass < p.size)
    (h : (T.gauge j).Flat H) (a : Apart p.wire H) (b : Apart p.wire Y) (c : Apart p.wire R)
    (bins : Bins (f.zoom z⁻¹) (fun c d => ∀ᶠ s in thin z,
      T.SeatLate p s f c d ∧ (T.horizon j i c d).cut H ≤ (T.horizon j i c d).cut Y)) :
    P.Charge R (T.slots.atPack p (.single i f) ⊗ᵤ H) (f.mass * Y.gap R) := by
  have rk : (T.slots.atPack p (.single i f)).rk = f.mass := by
    rw [T.slotMDS.rk_atPack, MP.mass_single, min_eq_right m.le]
  rw [← rk]
  refine P.charge_tile (T.mobile.upright ..) (T.flat_atPack_single _ e _)
    (rk.trans_gt pos) (P.disjoint _ ?_ (by rwa [MP.mass_single])) h a b c ?_
  · exact fun mem => e.ne' (Finset.mem_singleton.mp (Finsupp.support_single_subset mem))
  · intro r hr
    exact P.late_budget e (Q := fun _ W => W.cut H ≤ W.cut Y) bins (by rwa [← rk])

theorem charge_flat (h : (T.gauge j).Flat H) (a : Apart p.wire H) :
    P.Charge H (Cut.axis p.keys ⊗ᵤ H) 0 := by
  obtain ⟨x, xp, xe⟩ := exists_between p.size_pos
  obtain ⟨f, hf, rfl⟩ := exists_jordan_mass (G := G) xp.le
  obtain ⟨u, e, _, sat⟩ := T.saturate a j xp
  rw [sat, ← Finset.sum_const_zero (s := u)]
  refine Space.Gauge.Charge.finite fun i hi => ?_
  simpa using P.charge_single (e i hi) xp xe h a a a
    ((T.bins_late p hf z).mono fun _ _ _ k => k.mono fun _ seat => ⟨seat, le_rfl⟩)

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
