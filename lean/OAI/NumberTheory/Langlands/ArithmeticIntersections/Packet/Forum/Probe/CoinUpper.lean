module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinTilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.PaidProjection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SplitApart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Upper price from coverage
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

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)
variable {Y D B : Cut S} {a b r : ℝ}

/-- D admits vertical X times Y with small miss. -/
def Covers (Y D : Cut S) : Prop :=
  (massScale z).Le (fun s => (P.X s ⊗ᵤ Y).gap D) (fun _ => 0)

variable {P}

theorem covers_of_le (h : ∀ᶠ s in thin z, P.X s ⊗ᵤ Y ≤ D) : P.Covers Y D :=
  (massScale z).of_eventually (h.mono fun _ k => (Cut.gap_eq_zero.mpr k).le)

theorem Covers.mono {Y' D'} (c : P.Covers Y D) (yy : Y' ≤ Y) (dd : D ≤ D') : P.Covers Y' D' :=
  ((massScale z).of_eventually (.of_forall fun _ =>
    Cut.gap_mono (Cut.tensor_mono le_rfl yy) dd)).trans c

theorem Covers.sup {Y' D'} (c : P.Covers Y D) (c' : P.Covers Y' D')
    (y : Apart p.wire Y) (y' : Apart p.wire Y') : P.Covers (Y ⊔ Y') (D ⊔ D') := by
  refine ((massScale z).of_eventually ?_).trans (IsScale.Le.add0 c c')
  exact .of_forall fun s => by rw [(P.x s).tensor_sup y y']; exact Cut.gap_sup ..

theorem Tilt.soft {s A J} (t : P.Tilt r s A J) (hr : 0 ≤ r) (ha : r ≤ a) (hb : 0 ≤ b)
    (f : (T.gauge j).Flat B) (d : Apart p.wire B) (y : Apart p.wire Y) (le : Y ≤ B)
    {Z} (h : (T.gauge j).Paid Z) :
    ((T.gauge j).soft a b Y + a * Y.rk) * s.mass ≤
      (T.gauge j).cash Z + r * Z.gap (P.X s ⊗ᵤ B) +
      (a + b) * (P.X s ⊗ᵤ Y).gap Z + (a - r) * Z.rk := by
  have k : (T.gauge j).Budget r (fun W => W.cut (P.X s ⊗ᵤ B) ≤ W.cut (A ⊗ᵤ B)) := by
    refine t.absorb.mono fun W w => ?_
    rw [(P.x s).spec d w.1, t.a.spec d w.1]
    exact Cut.tensor_mono w.2 le_rfl
  refine le_trans ?_ (k.project hr ha hb h (t.flat.tensor f) (Cut.tensor_mono le_rfl le)
    (t.passive.flat.tensor f) ?_ ?_)
  · rw [t.j'.rk y, Cut.tensor_comm,
      (T.gauge j).soft_tensor (hr.trans ha) hb t.passive t.j'.bare (t.j'.apart y), t.rk]
    exact le_of_eq (by ring)
  · rw [disjoint_iff, ← t.j'.inf_tensor t.a d, t.d.eq_bot, Cut.bot_tensor]
  · refine (Cut.tensor_mono t.le le_rfl).trans ?_
    rw [(P.x s).sup_tensor t.a y]
    exact sup_le_sup le_rfl (Cut.tensor_mono le_rfl le)

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

theorem Covers.soft (c : P.Covers Y D) (f : (T.gauge j).Flat B) (d : Apart p.wire B)
    (y : Apart p.wire Y) (le : Y ≤ B) (flat : (T.gauge j).Flat D) (hb : 0 ≤ b) :
    (T.gauge j).soft (p.size * scale z) b Y + p.size * scale z * Y.rk ≤ scale z * D.rk := by
  let a := p.size * scale z
  have apos : 0 < a := mul_pos p.size_pos (scale_pos z)
  let Z := fun s => P.U s ⊗ᵤ B ⊓ D
  have u := ((P.catalyst f d).upper flat).of_coin
  have e₁ : (massScale z).Le (fun s => (Z s).gap (P.X s ⊗ᵤ B)) (fun _ => 0) := by
    refine ((massScale z).of_eventually ?_).trans (P.miss_r.mul_right0 B.rk_nonneg)
    exact .of_forall fun s => (Cut.gap_mono inf_le_left le_rfl).trans_eq
      ((P.u s).gap_tensor (P.x s) d)
  have e₂ : (massScale z).Le (fun s => (P.X s ⊗ᵤ Y).gap (Z s)) (fun _ => 0) := by
    refine ((massScale z).of_eventually ?_).trans ((P.miss.mul_right0 B.rk_nonneg).add0 c)
    refine .of_forall fun s => ?_
    nth_rw 1 [← inf_eq_right.mpr (Cut.tensor_mono (le_refl (P.X s)) le)]
    refine (Cut.gap_inf ..).trans (add_le_add ?_ le_rfl)
    rw [(P.x s).gap_tensor (P.u s) d]
    exact mul_le_mul_of_nonneg_right (Cut.gap_le_dist ..) B.rk_nonneg
  have e₃ : (massScale z).Le (fun s => (Z s).rk) (fun s => B.rk * s.mass) :=
    ((massScale z).of_eventually (.of_forall fun _ => Cut.rk_mono inf_le_left)).trans
      (P.packet_mass d).le
  have id : Tendsto (fun r => r) (𝓝[<] a) (𝓝 a) := tendsto_id.mono_right nhdsWithin_le_nhds
  have k := ((id.const_sub a).mul_const B.rk).const_add (scale z * D.rk)
  rw [sub_self, zero_mul, add_zero] at k
  apply ge_of_tendsto k
  filter_upwards [self_mem_nhdsWithin, id (le_mem_nhds apos)] with r hr hr₀
  change r < a at hr
  apply (massScale z).le_const_iff.mp
  refine (((massScale z).of_eventually ?_).trans (((u.add (e₁.const_mul hr₀)).add
    (e₂.const_mul (add_nonneg apos.le hb))).add (e₃.const_mul (sub_nonneg.mpr hr.le)))).trans
    ((massScale z).of_eventually (.of_forall fun _ => le_of_eq (by unfold coin; ring)))
  filter_upwards [P.tilt hr₀ hr] with s t
  obtain ⟨_, _, t⟩ := t
  exact t.soft hr₀ hr.le hb f d y le ((P.packet_paid s ((T.gauge j).paid_flat f) d).inf
    ((T.gauge j).paid_flat flat))

theorem Covers.bid_upper (c : P.Covers Y D) (y : Apart p.wire Y) (flat : (T.gauge j).Flat D) :
    (T.gauge j).bid (p.size * scale z) Y ≤ scale z * D.rk := by
  have k := (T.gauge j).tendsto_soft_bid (mul_nonneg p.size_pos.le (scale_pos z).le) Y
  rw [← sub_le_sub_iff_right (p.size * scale z * Y.rk)]
  apply le_of_tendsto k
  filter_upwards [eventually_ge_atTop 0] with b hb
  exact le_sub_iff_add_le.mpr (c.soft ((T.gauge j).flat_axis _) y.axis_keys y
    (Cut.le_axis.mpr Y.in_keys) flat hb)

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
