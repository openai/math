module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Penalty
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Localizing proxies and uniform relative error
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
section
variable (c : Cell G)

/-- Cell-average scale. -/
def Cell.tv : ℝ := (c.strip 1).moment / c.area

theorem Cell.tv_nonneg : 0 ≤ c.tv :=
  div_nonneg (c.strip 1).moment_nonneg c.area_pos.le

theorem Cell.strip_smul (a : ℝ≥0) : a • c.strip 1 = c.strip a := by
  ext x
  rw [Profile.smul_apply, Cell.strip_apply, Cell.strip_apply]
  by_cases h : x ∈ c.set <;> simp [h]

theorem Strip.profile_moment (s : Strip G) : s.profile.moment = s.cell.tv * s.mass := by
  let a : ℝ≥0 := ⟨s.age, s.pos.le⟩
  have e : s.profile = a • s.cell.strip 1 := (s.cell.strip_smul a).symm
  rw [e, Profile.moment_smul, Cell.tv, Strip.mass_eq, ← mul_assoc, div_mul_cancel₀ _ s.cell.area_pos.ne',
    mul_comm]
  rfl

end

private theorem localize (h : S.Gauge) {X U B : Cut S} {r : Set Wire} {a : ℝ}
    {cover : Prop}
    (ha : 0 ≤ a) (xb : X ≤ B) (xs : Supports r X) (flat : h.Flat B)
    (cu : cover → X ≤ U) (pu : h.Paid U) :
    ∃ Y, (cover → X ≤ Y) ∧ Y ≤ B ∧ Supports r Y ∧ h.Paid Y ∧
      h.cash Y + a * dist X Y ≤ h.cash U + a * dist X U := by
  by_cases cov : cover
  · obtain ⟨Y, b⟩ := h.best_exists ha X
    refine ⟨Y, fun _ => b.le, b.bound flat xb, b.supports xs, b.paid, ?_⟩
    rw [Cut.dist_of_le b.le, Cut.dist_of_le (cu cov)]
    linarith only [b.cash_eq ha, pu.bid_le ha (cu cov)]
  obtain ⟨Y, e, s, b⟩ := h.soft_exists ha ha X
  have paid := h.paid_of_le (h.cut_le_penalty.trans e.le)
  refine ⟨Y, fun c => (cov c).elim, b _ flat xb, s _ xs, paid, ?_⟩
  have eq (W) : a * dist X W = Space.Gauge.drift a a X W := by
    rw [Cut.dist_eq_gap, Space.Gauge.drift]
    ring
  rw [eq Y, eq U]
  refine le_trans ?_ (pu.soft_le_add ha ha X)
  rw [h.penalty_def, ← paid.ofReal,
    ← ENNReal.ofReal_add (h.cash_nonneg _) (Space.Gauge.drift_nonneg ha ha X Y)] at e
  exact (ENNReal.ofReal_le_ofReal_iff (h.soft_nonneg ..)).mp e.le

namespace PreForum
variable {T : PreForum G ι S} {cover : Prop}

/-- Quote for a proxy on s with relative error ε. -/
structure Quote (T : PreForum G ι S) (cover : Prop) (p : Pack) (i) (s : Strip G)
    (ε : ℝ) (U : Cut S) : Prop where
  inclusion : cover → T.seat p i s ≤ U
  le : U ≤ Cut.axis p.keys
  supports : Supports {p.wire} U
  paid : (T.gauge i).Paid U
  dist_le : dist (T.seat p i s) U ≤ ε * s.mass
  cash_le : (T.gauge i).cash U ≤ p.size * s.profile.moment + ε * s.mass

theorem Rent.quote (h : T.Rent cover) (p : Pack) (c : Cell G) (g : T.good p 1 c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in c.tiny, ∀ i, ∃ U, T.Quote cover p i s ε U := by
  let a := (p.size * c.tv + ε) / ε
  have apos : 0 < a :=
    div_pos (add_pos_of_nonneg_of_pos (mul_nonneg p.size_pos.le c.tv_nonneg) he) he
  let δ := ε / (a+1)
  have dpos : 0 < δ := by unfold δ; positivity
  have deq : δ + a*δ = ε := by
    rw [add_comm, ← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [h p c g δ dpos, c.eventually_tiny_cell] with s hs sc i
  subst c
  obtain ⟨U, cov, d, k⟩ := hs i
  have mpos := s.mass_pos
  have pu := (T.gauge i).paid_of_le k
  have cheap := (T.gauge i).cash_le (add_nonneg
    (mul_nonneg p.size_pos.le s.profile.moment_nonneg) (mul_pos dpos mpos).le) k
  obtain ⟨Y, cov', y, ys, py, e⟩ :=
    localize (T.gauge i) apos.le (T.slots.atPack_le p _)
      (T.mobile.supports_atPack p _) ((T.gauge i).flat_axis _) cov pu
  have e' : (T.gauge i).cash Y + a * dist (T.seat p i s) Y ≤
      p.size * s.profile.moment + ε * s.mass := by
    apply e.trans
    apply (add_le_add cheap (mul_le_mul_of_nonneg_left d apos.le)).trans
    linarith only [congrArg (· * s.mass) deq]
  refine ⟨Y, cov', y, ys, py, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ apos
    refine (le_add_of_nonneg_left ((T.gauge i).cash_nonneg Y)).trans (e'.trans ?_)
    rw [← mul_assoc a, show a * ε = _ from div_mul_cancel₀ _ he.ne', s.profile_moment]
    exact le_of_eq (by ring)
  · exact (le_add_of_nonneg_right (mul_nonneg apos.le dist_nonneg)).trans e'

/-- State quotes uniformly over all strips (including big error away
from the tiny limit). -/
structure Book (T : PreForum G ι S) (cover : Prop) (p : Pack) where
  err : Strip G → ℝ
  item : ι → Strip G → Cut S
  nonneg (s) : 0 ≤ err s
  quote (i s) : T.Quote cover p i s (err s) (item i s)
  tiny {c} : T.good p 1 c → Tendsto err c.tiny (𝓝 0)

theorem Rent.book (h : T.Rent cover) (p : Pack) : Nonempty (T.Book cover p) := by
  let R (s) := {ε : ℝ | 0 ≤ ε ∧ ∀ i, ∃ U, T.Quote cover p i s ε U}
  have ne (s : Strip G) : (R s).Nonempty := by
    let B : Cut S := Cut.axis p.keys
    refine ⟨B.rk / s.mass, div_nonneg B.rk_nonneg s.mass_pos.le, fun i => ?_⟩
    have flat : (T.gauge i).Flat B := (T.gauge i).flat_axis _
    have le : T.seat p i s ≤ B := T.slots.atPack_le ..
    refine ⟨B, fun _ => le, le_rfl, p.supports_axis, (T.gauge i).paid_flat flat, ?_, ?_⟩
    · rw [Cut.dist_of_le le, div_mul_cancel₀ _ s.mass_pos.ne']
      exact sub_le_self _ (Cut.rk_nonneg _)
    · rw [(T.gauge i).cash_flat flat, div_mul_cancel₀ _ s.mass_pos.ne']
      exact add_nonneg (mul_nonneg p.size_pos.le s.profile.moment_nonneg) B.rk_nonneg
  choose err he e using fun s =>
    exists_lt_of_csInf_lt (ne s) (lt_add_of_pos_right (sInf (R s)) s.pos)
  choose U hu using fun s => (he s).2
  refine ⟨err, fun i s => U s i, fun s => (he s).1, fun i s => hu s i, ?_⟩
  intro c g
  rw [tendsto_order]
  refine ⟨fun _ hn => .of_forall fun s => hn.trans_le (he s).1, ?_⟩
  intro ε he'
  filter_upwards [h.quote p c g (half_pos he'),
    (c.tendsto_age_tiny.mono_right nhdsWithin_le_nhds).eventually_le_const (half_pos he')]
    with s q a
  refine (e s).trans_le ?_
  have k : sInf (R s) ≤ ε/2 :=
    csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨(half_pos he').le, q⟩
  linarith

theorem Book.tendsto_err {p} (b : T.Book cover p) (z : TimeGroup G) :
    Tendsto b.err (thin z) (𝓝 0) := by
  intro s hs
  change ∀ᶠ t in thin z, b.err t ∈ s
  rw [eventually_thin]
  exact ((T.fine p 1).eventually z).mono fun _ g => b.tiny g hs

end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
