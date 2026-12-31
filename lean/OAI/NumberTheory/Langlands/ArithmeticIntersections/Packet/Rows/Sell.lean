module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.PanelMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.ColumnSeats
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Selling fresh strips, window bonus

Turning a window budget (column seat existence) into a quantitative
saving on arbitrary cuts. `Sale` saves *and* pays for an actual
intersection on a newly acquired row X. Used at small X.
`Clearing` just saves, used to acquire a large column.

§ Restriction.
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

variable {i : ℝ}

def Sale (P : Panel T) (i : ℝ) (f : Profile G) (r : ℝ) (X : MP G ℝ) : Prop :=
  ∀ Z : Cut S, (T.gauge i).Paid Z → P.row (.single i f) ≤ Z →
    (T.gauge i).cash (Z ⊔ P.row X) + (T.gauge i).cash (Z ⊓ P.row X)
      + r * (P.row X).gap Z ≤ (T.gauge i).cash Z

/-- Sale of size x avoiding prescribed slots; we will have this at
all sufficiently small sizes. -/
def Selling (P : Panel T) (i : ℝ) (f : Profile G) (r x : ℝ) : Prop :=
  ∀ A B : MP G ℝ, ∃ X, X.Fresh i ∧ X.mass = x ∧
    A + X = A ⊔ X ∧ B + X = B ⊔ X ∧ Sale P i f r X

private def rootPanel (P : Panel T) : Panel T :=
  ⟨P.p.pack.chart, P.q.pack.chart, P.ne⟩

private theorem row_pack (P : Panel T) (X : MP G ℝ) :
    (rootPanel P).row X = T.slots.atPack P.p.pack X ⊗ᵤ Cut.axis P.q.pack.keys := by
  change
    (T.slots.obj (P.p.pack.chart.cut X) ⊗ᵥ T.slots.obj (P.q.pack.chart.cut 0)).lo = _
  have m : T.slots.MDS := T.mds
  simp [m.atPack_zero, Cut.tensor_bot, Ivl.tensor_lo, Slots.obj_lo, Slots.obj_hi]

namespace Geometry

private lemma row_join (w : Geometry T) (P : Panel T) (X : MP G ℝ)
    (hx : P.p.base + X = P.p.base ⊔ X) :
    P.row X = P.box.lo ⊔ (rootPanel P).row X := by
  have hp : (rootPanel P).cut P.p.base P.q.base = P := by
    cases P
    simp [Panel.cut, rootPanel, Chart.chart_cut]
  conv_lhs => rw [← hp, Panel.row, Panel.den_cut, hx]
  rw [add_zero, show P.box.lo = (rootPanel P).den P.p.base P.q.base from
    congrArg (fun Q => Q.box.lo) hp.symm]
  simpa only [sup_of_le_left (show (0 : MP G ℝ) ≤ P.q.base from zero_le)] using
    w.den_sup _ P.p.base P.q.base X 0

private lemma root_sale (w : Geometry T) {P : Panel T} (hp : P.Fresh i)
    {f} {r : ℝ} {X : MP G ℝ} (hx : X.Fresh i) (he : P.p.base + X = P.p.base ⊔ X)
    (b : (T.gauge i).Budget (max r 0) (fun W => W.cut ((rootPanel P).row X) ≤
      W.cut ((rootPanel P).row (.single i f)))) : Sale P i f r X := by
  intro Z hz h
  rw [w.row_join P _ (add_single_fresh hp.1 _)] at h
  rw [w.row_join P X he]
  rcases sup_le_iff.mp h with ⟨hl,hr⟩
  let Y := (rootPanel P).row X
  let L := P.box.lo
  have fy := w.flat_row (rootPanel P) ⟨MP.fresh_zero i, MP.fresh_zero i⟩ hx
  have hi := b.save_loss (le_max_right ..) hz fy (fun _ h => ⟨h,le_rfl⟩)
  rw [Cut.gap_of_le hr, sub_zero, inf_comm Z Y, ← Cut.gap_def] at hi
  have hg : (L ⊔ Y).gap Z = Y.gap Z := by
    rw [Cut.gap_eq, Cut.gap_eq, sup_comm L, sup_assoc, sup_of_le_right hl]
  rw [hg, ← sup_assoc, sup_of_le_left hl, inf_comm, sup_inf_assoc_of_le Y hl]
  apply le_trans _ hi
  gcongr
  · have fl := w.flat hp
    have hm := ((T.gauge i).paid_flat fl).submod (((T.gauge i).paid_flat fy).inf hz)
    rw [(T.gauge i).cash_flat fl, zero_add] at hm
    exact le_trans (le_add_of_nonneg_right ((T.gauge i).cash_nonneg _)) hm
  · exact Cut.gap_nonneg ..
  · exact le_max_left ..

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private lemma eventually_sep (A : MP G ℝ) :
    ∀ᶠ j in atBot, ∀ f, A + Finsupp.single j f = A ⊔ Finsupp.single j f := by
  obtain ⟨b,hb⟩ := A.support.finite_toSet.bddBelow
  filter_upwards [eventually_lt_atBot b] with j hj
  apply add_single
  by_contra hh
  exact hj.not_ge (hb (Finsupp.mem_support_iff.mpr hh))

lemma selling [T2Space G] [SecondCountableTopology G] (w : Geometry T) {P : Panel T}
    (hp : P.Fresh i) {f : Profile G} (hf : f.Jordan) {r} (hr : r < f.moment) :
    ∀ᶠ x in 𝓝[>] 0, Selling P i f r x := by
  obtain ⟨s,hs⟩ := T.forum.column_seat P.p.pack hf hr
  have m : 0 < s.profile.mass := s.mass_pos
  filter_upwards [Ioc_mem_nhdsGT m] with x hx
  intro A B
  obtain ⟨j,hj,ha,hb,hc⟩ := (show ∀ᶠ j in atBot, _ from
    (eventually_lt_atBot i).and ((eventually_sep A).and
      ((eventually_sep B).and (eventually_sep P.p.base)))).exists
  let a : ℝ≥0 := ⟨x/s.profile.mass, div_nonneg hx.1.le m.le⟩
  have a1 : a ≤ 1 := (div_le_one m).mpr hx.2
  let X : MP G ℝ := Finsupp.single j (a • s.profile)
  have fx := fresh_single hj (a • s.profile)
  refine ⟨X, fx, ?_, ha _, hb _, w.root_sale hp fx (hc _) ?_⟩
  · rw [MP.mass_single, Profile.mass_smul]
    exact div_mul_cancel₀ _ m.ne'
  rcases le_total r 0 with hr|hr
  · exact Space.Gauge.Budget.of_nonpos (max_le hr le_rfl)
  have q : Apart P.p.pack.wire (Cut.axis P.q.pack.keys : Cut S) :=
    P.q.pack.apart_axis (apart_wire_wire.mpr P.ne)
  have b := hs hj (zero_lt_one) le_rfl q
  simp only [NNReal.coe_one, one_mul, one_smul] at b
  have le : X ≤ Finsupp.single j s.profile := by
    apply Finsupp.single_le_single.mpr
    intro y
    exact mul_le_of_le_one_left (s.profile.nonneg y) a1
  rw [max_eq_left hr]
  refine b.mono ?_
  intro W hw
  apply le_trans (W.cut_mono (w.den_mono (rootPanel P) le le_rfl))
  change W.cut ((rootPanel P).row _) ≤ _
  rw [row_pack, row_pack]
  exact hw

lemma split [T2Space G] [SecondCountableTopology G] (w : Geometry T) {P : Panel T}
    (hp : P.Fresh i) {f : Profile G} (hf : f.Jordan) {r} (hr : r < f.moment)
    {m : ℝ} (hm : 0 < m) :
    ∃ (n : ℕ) (u : ℝ), 0 < u ∧ n*u = m ∧ Selling P i f r u := by
  have lim : Tendsto (fun n : ℕ => m / n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hm (by positivity)
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (w.selling hp hf hr))).exists
  refine ⟨n,m/n,by positivity,?_,hs⟩
  rw [mul_comm, div_mul_cancel₀ _ (by positivity)]

end Geometry

/-- We can sell a whole stack if not seeking the intersection charge. -/
def Clearing (P : Panel T) (i : ℝ) (g : Profile G) (q : ℝ) (Y : MP G ℝ) : Prop :=
  ∀ Z : Cut S, (T.gauge i).Paid Z → P.col (.single i g) ≤ Z →
    (T.gauge i).cash (Z ⊔ P.col Y) + q * (P.col Y).gap Z ≤ (T.gauge i).cash Z

namespace Geometry
variable (w : Geometry T) {P : Panel T} {g : Profile G} {q : ℝ}
include w

lemma clear [T2Space G] [SecondCountableTopology G]
    (hp : P.Fresh i) (hg : g.Jordan) (hq : q < g.moment) {m : ℝ} (hm : 0 < m) :
    ∃ Y : MP G ℝ, Y.Fresh i ∧ Y.mass = m ∧ Clearing P i g q Y := by
  have sw : P.swap.Fresh i := ⟨hp.2,hp.1⟩
  obtain ⟨n,u,_,eq,hs⟩ := w.split sw hg hq hm
  suffices ∀ k : ℕ, ∃ Y : MP G ℝ, Y.Fresh i ∧ Y.mass = k * u ∧ Clearing P i g q Y by
    rw [← eq]
    exact this n
  intro k
  induction k with
  | zero =>
    refine ⟨0, MP.fresh_zero i, by simp, fun Z _ le => ?_⟩
    have := (w.den_mono P (zero_le : (0 : MP G ℝ) ≤ 0) zero_le).trans le
    unfold Panel.col
    rw [sup_of_le_left this, Cut.gap_of_le this, mul_zero, add_zero]
  | succ k ih =>
    obtain ⟨A,fa,ma,ca⟩ := ih
    obtain ⟨X,fx,mx,ax,-,cx⟩ := hs A A
    refine ⟨A+X, fresh_add fa fx, by simp [MP.mass_add, ma, mx, add_mul], fun Z hz le => ?_⟩
    have swab (Y) : P.swap.row Y = P.col Y := P.swap_den Y 0
    have cup : P.col (A+X) = P.col A ⊔ P.col X := by
      simp only [ax, ← swab, w.row_sup]
    simp only [Sale, swab] at cx
    have ix := cx (Z ⊔ P.col A) (hz.sup ((T.gauge i).paid_flat (w.flat_col P hp fa)))
      (le.trans le_sup_left)
    have gap : (P.col (A+X)).gap Z = (P.col X).gap (Z ⊔ P.col A) + (P.col A).gap Z := by
      rw [cup, Cut.gap_eq, Cut.gap_eq, Cut.gap_eq, sup_comm (P.col A) Z]
      rw [sup_comm _ Z, ← sup_assoc, sup_comm (P.col X)]
      ring
    rw [gap, cup, ← sup_assoc, mul_add]
    linarith only [ix,ca Z hz le,(T.gauge i).cash_nonneg ((Z ⊔ P.col A) ⊓ P.col X)]

end Geometry

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
