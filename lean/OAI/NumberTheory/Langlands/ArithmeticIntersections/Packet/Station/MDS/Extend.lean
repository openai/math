module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Plus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.MDS.CornerMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Cap.Combine

/-!
# Extension of recovery outside the Jordan class
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}
namespace Station
open Duet

namespace MDS

open Langlands

variable {A : Station G ι K} (m : A.MDS)
include m

theorem unit_cap [NoMinOrder ι] [T2Space G] (n : ℕ) (j : ι) :
    ∃ C : Cap (A.gauge j) (stationWord n), stationSize n * C.scale = 1 := by
  obtain ⟨x, fr, mx, _⟩ := reserve j (0 : MP G ι) 0 zero_le_one
  have le : x.mass ≤ stationSize n :=
    mx.le.trans (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans (le_max_left ..)))
  obtain ⟨y, fy, c, _⟩ := m.complement n j x x rfl le
  have e : stationSize n * size (A.slot n x) = 1 :=
    (m.len n x).trans ((min_eq_right le).trans mx)
  have pos : 0 < size (A.slot n x) :=
    pos_of_mul_pos_right (e.symm ▸ zero_lt_one) (stationSize_pos n).le
  exact ⟨⟨_, pos, m.flat _ _ _ fr, _, fy, c.disjoint, c.sup_eq_top⟩, e⟩

variable (q : Slice G ι) (j : ι)

private theorem ask_top (f : Profile G) (hf : q.width ≤ f.mass) : A.ask q j f = ⊤ := by
  unfold Slice.width at hf
  unfold ask
  by_contra ne
  have k := mul_lt_mul_of_pos_left ((K.sys _).strict (lt_top_iff_ne_top.mpr ne))
    (stationSize_pos q.level)
  rw [m.len, (K.sys _).len_one, mul_one, MP.mass_add, MP.mass_single,
    min_eq_left (by linarith only [hf])] at k
  exact k.false

private theorem ask_continuous : Continuous (A.ask q j) := by
  have it : Interpolates (A.slot q.level) (stationSize q.level) (stationSize q.level) :=
    ⟨stationSize_pos _, m.sup _, fun f g => by
      change _ * ((K.sys _).len _ - (K.sys _).len _) = _
      rw [mul_sub, m.len, m.len]⟩
  have c : Continuous (fun f : Profile G => (Finsupp.single j f : MP G ι)) :=
    (isometry_iff_dist_eq.mpr (fun _ _ => MP.dist_single ..)).continuous
  have cp : Continuous (fun f => q.base + Finsupp.single j f) := continuous_const.add c
  have k := it.continuous.comp cp
  exact k

theorem extend_recovery {w : Word} (C : Cap (A.gauge j) w)
    (h : Profile G → ℝ≥0∞) (law : JordanRecoverable q.width h)
    (p : ∀ f : Profile G, f.Jordan →
      C.Recovery (stationSize q.level) (A.rootSlot q) (A.ask q j f) (h f))
    (f : Profile G) :
    C.Recovery (stationSize q.level) (A.rootSlot q) (A.ask q j f) (h f) := by
  intro finite ε he
  rcases lt_or_ge f.mass q.width with lt | ge
  · obtain ⟨_, g, _, _, ok, fg, cost, _⟩ := law f lt finite
    have x := ((m.ask_continuous q j).tendsto f).comp fg
    have k := ((ENNReal.tendsto_toReal finite).comp cost).const_mul C.scale
    have d : Tendsto (fun n => dist (A.ask q j f) (A.ask q j (g n)) * C.scale) atTop (𝓝 0) := by
      simpa only [dist_self, zero_mul, Function.comp_apply] using
        ((tendsto_const_nhds (x := A.ask q j f)).dist x).mul_const C.scale
    obtain ⟨n, near, cheap, fin⟩ :=
      ((d.eventually_le_const (half_pos he)).and
        ((k.eventually_le_const (lt_add_of_pos_right _ (half_pos he))).and
          (cost.eventually (eventually_ne_nhds finite)))).exists
    obtain ⟨y, c, valid, pay, bill, dist⟩ := p (g n) (ok n) fin _ (half_pos he)
    rw [← C.pad_distance] at near
    change C.scale * (h (g n)).toReal ≤ _ at cheap
    refine ⟨_, _, valid, pay, ?_, (dist_triangle ..).trans
      ((add_le_add near dist).trans_eq (add_halves ε))⟩
    linear_combination bill + cheap
  · rw [m.ask_top q j f ge]
    refine ⟨C.pad ⊤, 0, ⟨?_, le_rfl⟩,
      Pays.zero (C.pad_flat (RawPP.Height.top _)), ?_, by simpa using he.le⟩
    · rw [← sup_eq_right, ← C.pad_join, sup_top_eq]
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg C.pos.le ENNReal.toReal_nonneg) he.le

end MDS
end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
