module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Sell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin

/-!
# Net values and the full-column strategy
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

structure Fuel (T : Stage G ℝ S) (g : Profile G) : Prop where
  jordan : g.Jordan
  fin : intercept T.slots.number g ≠ ∞

def energy (T : Stage G ℝ S) (g : Profile G) : ℝ :=
  (intercept T.slots.number g).toReal

lemma energy_nonneg (T : Stage G ℝ S) (g : Profile G) : 0 ≤ energy T g :=
  ENNReal.toReal_nonneg

lemma Fuel.ofReal {g : Profile G} (h : Fuel T g) :
    ENNReal.ofReal (energy T g) = intercept T.slots.number g :=
  ENNReal.ofReal_toReal h.fin

namespace Panel

/-- Cost, less value of remaining space. -/
def net (P : Panel T) (i r : ℝ) (Z : Cut S) : ℝ :=
  (T.gauge i).cash Z - r * P.box.hi.gap Z

/-- Cost, plus value of occupied space. -/
def gross (P : Panel T) (i r : ℝ) (Z : Cut S) : ℝ :=
  (T.gauge i).cash Z + r * P.box.size Z

variable {P : Panel T} {i r : ℝ}

lemma net_eq {Z} (hz : P.box.Has Z) :
    P.net i r Z = P.gross i r Z - r * P.box.rk := by
  rw [net,gross,Ivl.gap_hi_eq hz]
  ring

lemma gross_add (hr : 0 ≤ r) {Z W} (hz : P.box.Has Z) (hw : P.box.Has W)
    (pz : (T.gauge i).Paid Z) (pw : (T.gauge i).Paid W) :
    P.gross i r (Z ⊔ W) ≤ P.gross i r Z + P.gross i r W := by
  unfold gross
  have h : P.box.size (Z ⊔ W) ≤ _ :=
    (le_add_of_nonneg_right (hz.inf hw).size_nonneg).trans_eq (P.box.size_sup_add_size_inf ..)
  linear_combination pz.submod pw + (T.gauge i).cash_nonneg (Z ⊓ W) + r*h

lemma net_cut (P : Panel T) (X Y i r Z) :
    (P.cut X Y).net i r Z = P.net i r Z := by
  unfold net
  rw [P.hi_cut]

end Panel

namespace Desk

open Langlands

variable (b : Desk T) {i : ℝ}
include b

lemma unary {Q : Chart G ℝ} (hq : Q.Fresh i) {g : Profile G} (hg : g.Jordan)
    {r} (hr : 0 ≤ r) :
    T.slots.number g r Q.width + r * (T.slots.obj Q).lo.rk ≤
      (T.gauge i).bid r (T.slots.slot Q (.single i g)) := by
  obtain ⟨W,h⟩ := (T.gauge i).best_exists hr (T.slots.slot Q (.single i g))
  let I := T.slots.obj Q
  have hx := b.pr.seams.mds.has_slot Q (.single i g)
  have hw : I.Has W := ⟨hx.1.trans h.le, h.bound ((T.period i).flat_obj hq).2 hx.2⟩
  rw [← h.cash_eq hr]
  suffices T.slots.number g r Q.width ≤ (T.gauge i).cash W + r * I.size W by
    rw [I.size_def] at this
    linear_combination this
  have hn := (T.gauge i).cash_nonneg W
  have hs := mul_nonneg hr hw.size_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hs), ENNReal.ofReal_add hn hs,
    h.paid.ofReal]
  exact b.pr.le_cost hq hg hr h.le hw.2

/-- Value of a column R (amplification of a unary slot),
with price constraint on its superspaces.
We use the latter at rate slightly above moment to probe
the cost of those W that are small relative to total panel size. -/
lemma column {P : Panel T} {d e} (hp : P.At i d e) {g : Profile G}
    (hg : Fuel T g) (hd : 0 ≤ d) (he : g.mass < e) :
    let R := P.col (.single i g)
    (T.gauge i).Paid R ∧
    P.net i g.moment R = d * energy T g ∧
    ∀ {r}, 0 ≤ r → ∀ {W}, R ≤ W → (T.gauge i).Paid W →
      d * T.slots.number g r e ≤ P.gross i r W := by
  intro R
  let I := T.slots.obj P.q
  let J := T.slots.obj P.p
  let V := T.slots.slot P.q (.single i g)
  have v : I.Has V := b.pr.seams.mds.has_slot ..
  have box : P.box = I ⊗ᵥ J := P.swap_box.symm
  have rc : R = I.cyl J V := by
    rw [show R = P.swap.den _ _ from (P.swap_den _ _).symm, Panel.den]
    change (_ ⊗ᵥ T.slots.obj (P.p.cut 0)).lo = _
    rw [Chart.cut_zero]
    exact (b.pr.seams.mds.slotIn_eq ..).symm
  have dim : J.rk = d :=
    (b.pr.seams.mds.rk_obj _).trans (by rw [← hp.left] at hd ⊢; exact max_eq_left hd)
  have far : Apart J P.q := (T.mobile.apart_obj (b.pr.seams.pair P.ne).apart.symm).symm
  have dj : Apart J I := T.mobile.apart_obj far
  have dv : Apart J V := T.mobile.apart_slot far _
  have bare : J.Bare := T.slots.bare_obj _
  have split : (T.gauge i).SplitI J := (T.period i).split_obj hp.fresh.1
  have fl : (T.gauge i).Flat I.hi := ((T.period i).flat_obj hp.fresh.2).2
  have e' : P.q.width = e := hp.right
  have fee := (T.gauge i).cut_cyl split bare fl v dj dv
  have nz := mul_nonneg (sub_nonneg.mpr he.le) g.moment_nonneg
  have vf : (T.gauge i).cut V = _ := slot_affine b.pr b.tail hp.fresh.2 hg.jordan (e'.symm ▸ he)
  rw [← rc,dim,vf,e', ← hg.ofReal, ← ENNReal.ofReal_add nz (energy_nonneg ..),
    ← ENNReal.ofReal_mul hd] at fee
  refine ⟨Space.Gauge.paid_of_le fee.le, ?_, ?_⟩
  · have gap := b.gap_den P 0 (.single i g)
    rw [hp.left,hp.right,MP.mass_zero,MP.mass_single, sub_zero, max_eq_left hd,
      max_eq_left (sub_nonneg.mpr he.le)] at gap
    change P.box.hi.gap R = _ at gap
    rw [Panel.net,gap, Space.Gauge.cash,fee, ENNReal.toReal_ofReal
      (mul_nonneg hd (add_nonneg nz (energy_nonneg ..)))]
    ring
  · intro r hr W le hw
    have sz := Ivl.size_cyl v bare dj dv
    rw [← rc, ← box, dim, P.box.size_def, I.size_def] at sz
    have bid := (T.gauge i).bid_cyl hr split bare fl v dj dv
    rw [← rc, dim] at bid
    have un := b.unary hp.fresh.2 hg.jordan hr
    rw [e'] at un
    rw [Panel.gross,P.box.size_def]
    linear_combination d*un + hw.bid_le hr le - bid - r*sz

lemma reserve {P : Panel T} {d e} (hp : P.At i d e) {g : Profile G}
    (hg : Fuel T g) {q} (hq : q < g.moment) {Y : MP G ℝ} (hy : Y.Fresh i)
    (clear : Clearing P i g q Y)
    (hd : 0 ≤ d) (he : g.mass < e - Y.mass)
    {B} (pb : (T.gauge i).Paid B) (hb : P.col (.single i g) ≤ B)
    (hb' : B ≤ P.col (Y + .single i g)) :
    P.gross i g.moment (P.col (.single i g)) ≤
      P.gross i g.moment B + (g.moment - q) * P.box.rk := by
  let R := P.col (.single i g)
  let R' := P.col (Y + .single i g)
  have sup : B ⊔ P.col Y = R' := by
    have : R' = P.col Y ⊔ R := by
      simp only [R', R, Panel.col, add_single_fresh hy, ← b.den_sup, sup_idem]
    exact le_antisymm (sup_le hb' (this.symm ▸ le_sup_left))
      (this.le.trans (sup_le le_sup_right (hb.trans le_sup_left)))
  have hp' := hp.cut (MP.fresh_zero i) hy
  rw [MP.mass_zero,sub_zero] at hp'
  have net := (b.column hp' hg hd he).2.1
  rw [P.net_cut, Panel.col,P.den_cut,add_zero] at net
  rw [← (b.column hp hg hd (he.trans_le (sub_le_self _ Y.mass_nonneg))).2.1] at net
  have hr : P.box.Has R' := b.has_den ..
  have hB : P.box.Has B := ⟨(b.has_den ..).1.trans hb,hb'.trans hr.2⟩
  have price := clear B pb hb
  rw [sup, P.box.gap_eq_size_sup_sub, sup_comm, sup] at price
  rw [Panel.net_eq hr, Panel.net_eq (b.has_den ..)] at net
  rw [← sub_left_inj.mp net]
  unfold Panel.gross
  have err := mul_le_mul_of_nonneg_left
    ((sub_le_self _ hB.size_nonneg).trans hr.size_le) (sub_nonneg.mpr hq.le)
  linear_combination price + err

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
