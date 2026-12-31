module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.Profile.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-! # Reparametrizing epoch wires -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire

open Packet Filter TimeGroup
open scoped Topology

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

variable (Q : EpochWire R G)

/-- Precompose a slot system with zoom by z (thus multiplying the width by scale z). -/
@[instance_reducible]
def zoom (z : TimeGroup G) : EpochWire R G :=
  ⟨Q.bundle, fun f => Q.slot (f.zoom z)⟩

theorem slot_zoom (z : TimeGroup G) (f) :
    (Q.zoom z).slot f = Q.slot (f.zoom z) := rfl

theorem shift_zoom (z : TimeGroup G) (f) (t) :
    (Q.zoom z).shift t f = Q.shift t (f.zoom z) := by
  rw [shift, shift, slot_zoom, Profile.zoom_right]

/-- Precompose with label-free zoom multiplying width by `c` (assumed positive). -/
@[instance_reducible]
def resize (c : ℝ) : EpochWire R G :=
  Q.zoom (Multiplicative.ofAdd (Real.log c), 1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire
end
end

/-!
## The epoch criteria are zoom invariant

Zooming the inputs changes width; no change to the motion.
Crucially the scaling of strip ages compensates the shift in slope,
so both the moment (in Tiny) and the depth threshold (in Close)
remain unchanged.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire

open Packet Filter TimeGroup
open scoped Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {m : PrimeMotion P G}

variable {Q : EpochWire R G} {w : ℝ}

theorem Cheap.zoom (h : Q.Cheap) (z : TimeGroup G) :
    (Q.zoom z).Cheap := by
  unfold Cheap
  simp only [shift_zoom]
  exact fun f => h (f.zoom z)

variable [CompactSpace G]

theorem Tiny.zoom (h : Q.Tiny w) (hr : 0 ≤ Q.bundle.rank) (z : TimeGroup G) :
    (Q.zoom z).Tiny (w * scale z) := by
  have hz := scale_pos z
  rw [Tiny, Cell.fine_iff] at *
  intro x
  filter_upwards [(Cell.tendsto_left z x).eventually (h _)] with c hc ε hε
  let δ := min ε (ε * scale z)
  have hδ : 0 < δ := lt_min hε (mul_pos hε hz)
  have ht : Tendsto (fun a => a / scale z) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const (scale z)
    · filter_upwards [self_mem_nhdsWithin] with a ha using div_pos ha hz
  filter_upwards [self_mem_nhdsWithin, ht.eventually (hc δ hδ)] with a ha hY t
  change 0 < a at ha
  obtain ⟨Y, hle, hrk, hfee⟩ := hY t
  have strip : (c.left z).strip (a / scale z) = (c.strip a).zoom z :=
    Strip.profile_zoom ⟨c, a, ha⟩ z
  rw [strip] at hle hrk hfee
  rw [Profile.mass_zoom] at hrk
  rw [Profile.moment_zoom] at hfee
  refine ⟨Y, by rwa [shift_zoom], ?_, hfee.trans ?_⟩
  · rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hrk hz.le).trans ?_
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hz.ne',
        mul_right_comm _ δ, div_mul_cancel₀ _ hz.ne']
    change _ ≤ Q.bundle.rank * _
    gcongr
    exact min_le_left ..
  · rw [EReal.coe_le_coe_iff, div_mul_eq_mul_div, mul_div_assoc]
    change _ ≤ Q.bundle.rank * _ * _
    gcongr
    exact (div_le_iff₀ hz).mpr (min_le_right ..)

theorem Ready.zoom (h : Q.Ready w) (z : TimeGroup G) :
    (Q.zoom z).Ready (w * scale z) where
  neutral := h.neutral
  rank_pos := h.rank_pos
  width_pos := mul_pos h.width_pos (scale_pos z)
  slot_rank f := by
    rw [slot_zoom, h.slot_rank, Profile.mass_zoom, div_div, mul_comm (scale z)]
    rfl
  slot_sup f g := by rw [slot_zoom, slot_zoom, slot_zoom, Profile.zoom_sup, h.slot_sup]
  cheap := h.cheap.zoom z
  tiny := h.tiny.zoom h.rank_pos.le z

theorem Close.zoom (h : Q.Close m) (z : TimeGroup G) : (Q.zoom z).Close m := by
  intro M
  obtain ⟨adm, hf, h⟩ := h (M / scale z)
  refine ⟨fun c => adm (c.left z), ?_, ?_⟩
  · rw [Cell.fine_iff] at *
    exact fun x => (Cell.tendsto_left z x).eventually (hf _)
  intro x y hx hy gx gy b d hd
  have age (s : Strip G) (hs : s.age ≤ M) : (s.zoom z).age ≤ M / scale z :=
    div_le_div_of_nonneg_right hs (scale_pos z).le
  obtain ⟨h1,h2⟩ := h (x.zoom z) (y.zoom z) (age _ hx) (age _ hy) gx gy b d hd
  simp only [shift_zoom, ← Strip.profile_zoom]
  exact ⟨fun hm => h1 (hm.zoom z), fun hm => h2 (hm.zoom z)⟩

theorem Good.zoom (h : Q.Good m w) (z : TimeGroup G) :
    (Q.zoom z).Good m (w * scale z) :=
  ⟨h.toReady.zoom z, h.close.zoom z⟩

theorem Good.resize (h : Q.Good m w) {c : ℝ} (hc : 0 < c) :
    (Q.resize c).Good m (w * c) := by
  simpa [EpochWire.resize, scale, Real.exp_log hc] using h.zoom (Multiplicative.ofAdd (Real.log c),1)

theorem Good.resize_div (h : Q.Good m w) {b : ℝ} (hb : 0 < b) :
    (Q.resize (b / w)).Good m b := by
  simpa [mul_div_cancel₀ _ h.width_pos.ne'] using h.resize (div_pos hb h.width_pos)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire
end
end
