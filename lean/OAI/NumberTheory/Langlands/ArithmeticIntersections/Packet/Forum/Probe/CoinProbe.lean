module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Coin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RentLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Vertical rent probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

/-- Probe data at one epoch, pack and center. We only need weak proxy here. -/
structure Probe (T : Forum G ι S) (j : ι) (p : Pack) (z : TimeGroup G) where
  book : T.Book False p

namespace Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)

theorem nonempty [SecondCountableTopology G] [T2Space G] (h : T.Weak) (j : ι) (p : Pack) (z) :
    Nonempty (Probe T j p z) := by
  obtain ⟨b⟩ := h.rent.book p
  exact ⟨⟨b⟩⟩

abbrev X (_ : Probe T j p z) (s : Strip G) := T.seat p j s

def U (s : Strip G) := P.book.item j s

def V (s : Strip G) := P.U s ⊓ P.X s

variable (s : Strip G)

theorem v_le : P.V s ≤ P.X s := inf_le_right

theorem v_sub : P.V s ≤ P.U s := inf_le_left

theorem quote : T.Quote False p j s (P.book.err s) (P.U s) := P.book.quote j s

theorem x : Upright p (P.X s) := T.mobile.upright ..

theorem u : Upright p (P.U s) := ⟨(P.quote s).le, (P.quote s).supports⟩

theorem v : Upright p (P.V s) := (P.u s).inf (P.x s)

theorem paid : (T.gauge j).Paid (P.U s) := (P.quote s).paid

theorem x_rk : (P.X s).rk = min p.size s.mass := by
  rw [X, PreForum.seat, T.slotMDS.rk_atPack, MP.mass_single]; rfl

theorem x_mass : ∀ᶠ s in thin z, (P.X s).rk = s.mass := by
  filter_upwards [Strip.tendsto_mass_thin z (ge_mem_nhds p.size_pos)] with s h
  rw [P.x_rk, min_eq_right h]

theorem miss : (massScale z).Le (fun s => dist (P.X s) (P.U s)) (fun _ => 0) :=
  ((massScale z).of_eventually (.of_forall fun s => (P.quote s).dist_le)).trans
    ((massScale z).tendsto_zero (P.book.tendsto_err z)).le

theorem miss_r : (massScale z).Le (fun s => (P.U s).gap (P.X s)) (fun _ => 0) :=
  ((massScale z).of_eventually (.of_forall fun _ =>
    (Cut.gap_le_dist ..).trans_eq (dist_comm ..))).trans P.miss

theorem v_mass : (massScale z).Match (fun s => (P.V s).rk) Strip.mass := by
  refine ⟨(massScale z).of_eventually ?_, P.miss.transfer ?_⟩
  · filter_upwards [P.x_mass] with s hs
    exact (Cut.rk_mono (P.v_le s)).trans_eq hs
  · filter_upwards [P.x_mass] with s hs
    rw [← hs, V, inf_comm, sub_zero]
    exact Cut.gap_le_dist ..

theorem u_mass : (massScale z).Match (fun s => (P.U s).rk) Strip.mass := by
  refine ⟨P.miss.transfer ?_,
    P.v_mass.ge.trans ((massScale z).of_eventually (.of_forall fun s => Cut.rk_mono (P.v_sub s)))⟩
  filter_upwards [P.x_mass] with s hs
  rw [← hs, sub_zero, dist_comm]
  exact (le_abs_self _).trans (Cut.abs_rk_sub_le_dist ..)

variable {B R : Cut S}

theorem packet_mass (a : Apart p.wire B) :
    (massScale z).Match (fun s => (P.U s ⊗ᵤ B).rk) (fun s => B.rk * s.mass) := by
  simp only [(P.u _).rk a, mul_comm B.rk]
  exact P.u_mass.mul_const _

theorem seed_mass (a : Apart p.wire R) :
    (massScale z).Match (fun s => (P.V s ⊗ᵤ R).rk) (fun s => R.rk * s.mass) := by
  simp only [(P.v _).rk a, mul_comm R.rk]
  exact P.v_mass.mul_const _

theorem packet_coin (a : Apart p.wire B) :
    (massScale z).Match (fun s => coin z s * (P.U s ⊗ᵤ B).rk) (fun _ => 0) := by
  apply massScale_times_coin
  refine (P.packet_mass a).tendsto (Strip.tendsto_mass_thin z) ?_
  simpa only [mul_zero] using (Strip.tendsto_mass_thin z).const_mul B.rk

theorem packet_paid (b : (T.gauge j).Paid B) (a : Apart p.wire B) :
    (T.gauge j).Paid (P.U s ⊗ᵤ B) := (P.paid s).tensor b ((P.u s).apart a)

theorem u_cash : (massScale z).Le (fun s => (T.gauge j).cash (P.U s)) (fun s => p.size * coin z s) := by
  have k := ((massScale z).match_const_iff.mpr (Strip.tendsto_moment_div_mass z)).const_mul p.size
  have e := (massScale z).tendsto_zero (P.book.tendsto_err z)
  refine (k.le.add e.le).transfer (.of_forall fun s => ?_)
  rw [add_zero]; exact sub_le_sub (P.quote s).cash_le le_rfl

theorem packet_upper (b : (T.gauge j).Paid B) (a : Apart p.wire B) :
    (massScale z).Le
      (fun s => (T.gauge j).cash (P.U s ⊗ᵤ B) + coin z s * (P.U s ⊗ᵤ B).rk)
      (fun s => ((T.gauge j).cash B + p.size * scale z * B.rk) * s.mass) := by
  refine (((P.u_mass.mul_const ((T.gauge j).cash B)).le.add
    (P.u_cash.const_mul B.rk_nonneg)).add (P.packet_coin a).le).transfer (.of_forall fun s => ?_)
  exact sub_le_sub
    (add_le_add ((P.paid s).tensor_le b ((P.u s).apart a)) le_rfl)
    (le_of_eq (by unfold coin; ring))

end Probe
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
