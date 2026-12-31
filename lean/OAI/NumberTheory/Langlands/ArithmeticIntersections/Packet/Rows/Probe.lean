module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Desk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SoftExchange

/-!
# Probe the cleared column by exchanging a whole pack through the arrow

Aggregate lower bound: if packed rows cover the marked column
`P.col (.single i g)`, and map to a somewhat enlarged column,
the packing cost already captures nearly the energy per unit width
(`Desk.probe`). The arrow's graph lets us exchange up to the
non-enlarged column, so that a genuine small-size strategy in the
panel is now available against a unary probe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Langlands

open Set _root_.Filter Function Langlands.TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

variable {P P' : Panel T} {a : Cut S} {i : ℝ}

lemma Arrow.exchange (ha : Arrow P P' a) (fl : (T.gauge i).Flat a)
    {Z R} (hz : P.box.Has Z) (hr : P'.box.Has R)
    (pz : (T.gauge i).Paid Z) (pr : (T.gauge i).Paid R)
    {r : ℝ} (h : 0 ≤ r) :
    let W := Z ⊓ a.rev.image R
    let B := a.image Z ⊔ R
    (T.gauge i).Paid W ∧ (T.gauge i).Paid B ∧
      P.gross i r W + P'.gross i r B ≤ P.gross i r Z + P'.gross i r R := by
  intro W B
  have ex := (T.gauge i).cut_exchange_image a Z R
  rw [fl.eq, zero_add] at ex
  have pbw := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨pz.ne,pr.ne⟩) ex
  obtain ⟨pb,pw⟩ := ENNReal.add_ne_top.mp pbw
  refine ⟨pw,pb,?_⟩
  have price : (T.gauge i).cash B + (T.gauge i).cash W ≤
      (T.gauge i).cash Z + (T.gauge i).cash R := by
    unfold Space.Gauge.cash
    rw [← ENNReal.toReal_add pb pw, ← ENNReal.toReal_add pz.ne pr.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨pz.ne,pr.ne⟩) ex
  have hw : P.box.Has W := hz.inf (ha.hom.rel.rev.has_image _)
  have hb : P'.box.Has B := (ha.hom.rel.has_image _).sup hr
  have dim : P.box.size W + P'.box.size B ≤ P.box.size Z + P'.box.size R := by
    have step := a.gap_exchange P.box.lo P'.box.lo Z R
    rw [inf_eq_left.mpr (ha.hom.rel.rev.has_image _).1,
      ha.hom.image_lo, sup_idem] at step
    rw [hw.size_eq_gap, hb.size_eq_gap, hz.size_eq_gap, hr.size_eq_gap]
    exact step
  unfold Panel.gross
  linear_combination price + r*dim

/-- Codimensions preserved by preimage under an epi. -/
lemma Arrow.pre_size (ha : Arrow P P' a) {R} (hr : P'.box.Has R) :
    P.box.size (a.rev.image R) = P.box.rk - P'.box.hi.gap R := by
  have n := ha.hom.rank_nullity
  rw [ha.epic, Ivl.size_hi] at n
  rw [ha.hom.size_rev_image hr, ha.epic, inf_eq_left.mpr hr.2, Ivl.gap_hi_eq hr, ← n]
  ring

/-- Probe return, above the value of unfilled space,
allowing an error proportional to the section parameters. -/
def rate (T : Stage G ℝ S) (g : Profile G) (x y α L : ℝ) : ℝ :=
  excess T.slots.number g (g.moment + α) L - α * (x + y)

lemma Desk.probe (b : Desk T)
    (ha : Arrow P P' a) (fl : (T.gauge i).Flat a)
    {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : P.At i L L) (hp' : P'.At i (L-x) (L-y))
    {g : Profile G} (hg : Fuel T g) {q} (hq : q < g.moment)
    {Y : MP G ℝ} (fy : Y.Fresh i) (clear : Clearing P' i g q Y)
    (hd : 0 ≤ L - x) (he : g.mass < L-y - Y.mass)
    {Z} (hz : P.box.Has Z) (pz : (T.gauge i).Paid Z)
    (lower : P.col (.single i g) ≤ Z)
    (higher : a.image Z ≤ P'.col (Y + .single i g))
    {α : ℝ} (hα : 0 ≤ α) :
    L * (g.moment*L + rate T g x y α L) ≤
      P.gross i g.moment Z + (g.moment - q)*P'.box.rk := by
  have hl : 0 ≤ L := hd.trans (sub_le_self _ hx)
  have he' := he.trans_le (sub_le_self _ Y.mass_nonneg)
  have he'' := he'.trans_le (sub_le_self _ hy)
  let R := P'.col (.single i g)
  have hr : P'.box.Has R := b.has_den ..
  have pre := (ha.hom.image_le_iff (b.has_den ..) hr).mp (ha.image _ _)
  let W := Z ⊓ a.rev.image R
  obtain ⟨pw, pb, exchange⟩ :=
    ha.exchange fl hz hr pz (b.column hp' hg hd he').1 g.moment_nonneg
  have mono : R ≤ P'.col (Y + .single i g) :=
    b.den_mono _ le_rfl le_add_self
  have res := b.reserve hp' hg hq fy clear hd he pb le_sup_right (sup_le higher mono)
  suffices L * (g.moment*L + rate T g x y α L) ≤ P.gross i g.moment W by
    linear_combination this + res + exchange
  have dim : P.box.size W ≤ L * (x + y + g.mass) := by
    refine (P.box.size_mono inf_le_right).trans ?_
    have gap := b.gap_den P' 0 (.single i g)
    rw [hp'.left,hp'.right, MP.mass_zero, MP.mass_single, sub_zero, max_eq_left hd,
      max_eq_left (sub_nonneg.mpr he'.le)] at gap
    rw [ha.pre_size hr, b.dim, hp.left,hp.right,max_eq_left hl,gap]
    linear_combination mul_nonneg hx (add_nonneg hy g.mass_nonneg)
  have offer := (b.column hp hg hl he'').2.2 (add_nonneg g.moment_nonneg hα)
    (show P.col (.single i g) ≤ W from le_inf lower pre) pw
  unfold Panel.gross at offer ⊢
  unfold rate excess
  linear_combination offer + α*dim

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
