module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Desk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Quote of the span and the cap constraint
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

namespace Geometry

lemma span_cut (w : Geometry T) (P : Panel T) (i X Y f g k) :
    (P.cut X Y).span i f g k =
      P.band k ⊔ P.den (X + .single i f) (Y + .single i g) := by
  rw [Panel.span,w.band_cut,Panel.sum,P.den_cut,sup_assoc]
  rw [sup_eq_right.mpr (w.den_mono P le_self_add le_self_add)]

end Geometry

namespace Desk
variable (b : Desk T) {P : Panel T} {i d e : ℝ}
include b

lemma gap_span (hp : P.At i d e) (f g k : Profile G) :
    P.box.hi.gap (P.span i f g k) =
      max (d-f.mass) 0 * max (e-g.mass) 0 -
        T.slots.number k (d-f.mass) (e-g.mass) := by
  let Q := P.cut (.single i f) (.single i g)
  have span : Q.band k = P.span i f g k := b.band_cut ..
  have high : Q.box.hi = P.box.hi := P.hi_cut ..
  have left : Q.d = d-f.mass := by rw [Panel.d_cut,MP.mass_single,hp.left]
  have right : Q.e = e-g.mass := by rw [Panel.e_cut,MP.mass_single,hp.right]
  rw [← left, ← right, ← high, ← span, Ivl.gap_hi_eq (b.has_band Q k), b.dim]
  exact congrArg (_ - ·) (b.pr.seams.size Q.ne k)

/-- Quote of the span in a panel at the two widths. -/
def ask (i : ℝ) (f g k : Profile G) (r d e : ℝ) : ℝ :=
  let P := b.choose i d e
  P.net i r (P.span i f g k)

lemma ask_eq (hp : P.At i d e) (f g k r) :
    b.ask i f g k r d e = P.net i r (P.span i f g k) := by
  have h := b.choose_at i d e
  simp only [ask, Panel.net, Space.Gauge.cash]
  rw [b.gap_span hp,b.gap_span h,b.span h hp]

lemma ask_cont (i : ℝ) (f g k : Profile G) (d e : ℝ) :
    Continuous (fun r ↦ b.ask i f g k r d e) :=
  continuous_const.sub (continuous_id.mul continuous_const)

lemma ask_swap (i : ℝ) (f g k : Profile G) (r d e : ℝ) :
    b.ask i g f k.dual r e d = b.ask i f g k r d e := by
  obtain ⟨P,hp⟩ := b.panel i d e
  have span : P.swap.span i g f k.dual = P.span i f g k :=
    congrArg₂ (· ⊔ ·) (T.slots.tri_dual ..) (P.swap_den ..)
  rw [b.ask_eq hp.swap, b.ask_eq hp, span, Panel.net, Panel.net, P.swap_box]

variable {f g : Profile G}

lemma ask_floor (hd : f.mass ≤ d) (he : g.mass ≤ e) (i : ℝ) (k : Profile G) (r : ℝ) :
    -(r * ((d-f.mass)*(e-g.mass) - T.slots.number k (d-f.mass) (e-g.mass))) ≤
      b.ask i f g k r d e := by
  obtain ⟨P,hp⟩ := b.panel i d e
  rw [b.ask_eq hp,Panel.net,b.gap_span hp,
    max_eq_left (sub_nonneg.mpr hd),max_eq_left (sub_nonneg.mpr he)]
  rw [neg_eq_zero_sub]
  exact sub_le_sub ((T.gauge i).cash_nonneg _) le_rfl

/-- The cap yields a bound on the cost of the intersection
in terms of the quote. -/
lemma cap (hp : P.At i d e) (hf : Fuel T f) (hg : Fuel T g)
    (hd : f.mass < d) (he : g.mass < e) (k : Profile G) :
    (T.gauge i).Paid (P.span i f g k) ∧
    b.table f g i d e k ≤ ENNReal.ofReal
      ((f.moment + g.moment) * T.slots.number k (d-f.mass) (e-g.mass) +
        (e-g.mass)*energy T f + (d-f.mass)*energy T g -
        b.ask i f g k (f.moment + g.moment) d e) := by
  have d0 := sub_nonneg.mpr hd.le
  have e0 := sub_nonneg.mpr he.le
  have dz := mul_nonneg d0 f.moment_nonneg
  have ez := mul_nonneg e0 g.moment_nonneg
  have fp := energy_nonneg T f
  have gp := energy_nonneg T g
  have left := mul_nonneg d0 (add_nonneg ez gp)
  have right := mul_nonneg e0 (add_nonneg dz fp)
  have bound := sum_bound b.pr b.tail hf.jordan hg.jordan hp hd he
  rw [← hf.ofReal, ← hg.ofReal, ← ENNReal.ofReal_add dz fp,
    ← ENNReal.ofReal_add ez gp, ← ENNReal.ofReal_mul d0, ← ENNReal.ofReal_mul e0,
    ← ENNReal.ofReal_add left right] at bound
  have paid := Space.Gauge.paid_of_le bound
  have fl := b.flat_band hp.fresh k
  have ph := (T.gauge i).paid_flat fl
  refine ⟨ph.sup paid, ?_⟩
  rw [b.meet_eq b.toGeometry hp, Panel.hit, ← (ph.inf paid).ofReal]
  apply ENNReal.ofReal_le_ofReal
  rw [b.ask_eq hp, Panel.net, b.gap_span hp, max_eq_left d0, max_eq_left e0]
  have sm := ph.submod paid
  rw [(T.gauge i).cash_flat fl] at sm
  linear_combination sm + Space.Gauge.cash_le (add_nonneg left right) bound

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
