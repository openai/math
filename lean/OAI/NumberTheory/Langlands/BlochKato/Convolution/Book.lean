module

public import OAI.NumberTheory.Langlands.SlotPeriod
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Flow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Langlands

open Langlands.ArithmeticIntersections.Packet Langlands.TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Preparing fresh packets
-/

section

/-! Good charts of any width. -/

theorem Good.exists_width {i : ℝ} (hi : i < 0) {u : Set Wire} (hu : Local u) (w : ℝ) :
    ∃ P : Chart G ℝ, Good i u P ∧ P.width = w := by
  obtain ⟨p, hp⟩ := Pack.exists_size w
  obtain ⟨f, hf⟩ := exists_profile_mass G (sub_nonneg.mpr hp.le)
  let P : Chart G ℝ := ⟨p, .single i f⟩
  obtain ⟨g, hg⟩ := hu.exists_fresh_chart P
  refine ⟨g • P, ⟨Finsupp.fresh_single hi f, fun a ha => ?_, hg⟩, ?_⟩
  · exact Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
  · rw [Chart.width_smul]
    simp [Chart.width, P, MP.mass_single, hf]

theorem Good.exists_away {i : ℝ} (hi : i < 0) {u : Set Wire} (hu : Local u) (w : ℝ) (v : Wire) :
    ∃ P : Chart G ℝ, Good i u P ∧ P.width = w ∧ P.wire ≠ v := by
  obtain ⟨P, h, hw⟩ := Good.exists_width (G := G) hi (hu.insert v) w
  exact ⟨P, ⟨h.fresh, h.epoch, fun hv => h.away (Or.inr hv)⟩, hw, fun hv => h.away (Or.inl hv)⟩

/-- Separated fresh charts. -/
structure Deck (A : Slots G ℝ S) (u : Set Wire) (P Q : Chart G ℝ) : Prop
    extends Spread A u P Q where
  pf : P.Fresh 0
  qf : Q.Fresh 0

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}
  {M : Mix G S} {h : S.Gauge}

theorem Deck.symm (d : Deck A u P Q) : Deck A u Q P :=
  ⟨d.toSpread.symm, d.qf, d.pf⟩

theorem Deck.cut (d : Deck A u P Q) {f : MP G ℝ} (hf : f.Fresh 0) : Deck A u P (Q.cut f) :=
  ⟨d.toSpread.cut f, d.pf, d.qf.cut hf⟩

theorem Deck.widen (d : Deck A u P Q) (w : ℝ) : ∃ R, Deck A u P R ∧ R.width = w := by
  obtain ⟨R, h, hw, ne⟩ := Good.exists_away (G := G) (i := -1) (by norm_num) d.loc w P.wire
  exact ⟨R, ⟨⟨d.a, d.loc, d.left, h.away, ne.symm⟩, d.pf, h.fresh⟩, hw⟩

theorem Deck.resize (d : Deck A u P Q) (w v : ℝ) :
    ∃ P' Q', Deck A u P' Q' ∧ P'.width = w ∧ Q'.width = v := by
  obtain ⟨_, e, hv⟩ := d.widen v
  obtain ⟨_, f, hw⟩ := e.symm.widen w
  exact ⟨_, _, f.symm, hw, hv⟩

/-- Working hypotheses on the two track problem. -/
structure Bench (A : Slots G ℝ S) (M : Mix G S) (h : S.Gauge) : Prop
    extends Mix.Valid A M h where
  a : A.Seams
  period : A.Period h 0

namespace Bench

variable (b : Bench A M h)
include b

theorem deck (hp : Good M.i M.banned P) (hq : Good M.i M.banned Q)
    (ne : P.wire ≠ Q.wire) : Deck A M.banned P Q :=
  ⟨⟨b.a, b.local_exclusions, hp.away, hq.away, ne⟩, hp.fresh, hq.fresh⟩

theorem sub : M.u ⊆ M.banned := union_subset b.left.support b.right.support

theorem restrict {α : Type} [SMul Sym α] {x : α} (hx : Apart M.banned x) : Apart M.u x :=
  (hx.symm.of_support b.local_exclusions ((supports_self _).mono b.sub)).symm

theorem neutral (hx : Apart M.banned x) (hx' : h.Flat x) : Neutral M x :=
  Mix.neutral b.price (b.restrict hx) hx'

variable (d : Deck A M.banned P Q)
include d

theorem flat : h.FlatI (A.box P Q) := b.period.flat_box d.pf d.qf

theorem bottom : Neutral M (A.box P Q).lo := b.neutral d.box.loK (b.flat d).1
theorem top : Neutral M (A.box P Q).hi := b.neutral d.box.hiK (b.flat d).2

theorem flat_tri (f) : h.Flat (A.tri P Q f) :=
  b.period.flat_tri b.a.toGenerated d.ne d.pf d.qf f

theorem tri (f) : Neutral M (A.tri P Q f) :=
  b.neutral (d.away.tri b.a.mobile d.symm.away f) (b.flat_tri d f)

end Bench

/-- Price control when adding a passive fresh packet. -/
theorem Bench.lower (b : Bench A M h) (hp : Good M.i M.banned P) (hx : Member A M.banned P x)
    {a : ℝ} (ha : a < M.p x) :
    ∃ K : ℝ, ∀ Q, Deck A M.banned P Q → 0 < Q.width →
      ∀ y, (A.box P Q).Has y →
        ((Q.width * a - K * dist y (cyl A P Q x) : ℝ) : EReal) ≤ M.p y := by
  have dp := b.a.mobile.apart_obj (Chart.apart_right.mpr
    (b.local_exclusions.apart_wire_iff.mpr hp.away))
  obtain ⟨passive, r, hr⟩ := b.reset
  obtain ⟨K, _, g⟩ := r (A.bare_obj P) (b.restrict dp) (b.period.flat_obj hp.fresh) hx.has a ha
  refine ⟨K, ?_⟩
  intro Q d hq y hy
  have du := b.restrict d.symm.obj
  have apart := (du.symm.prod (d.separate.symm.prod (d.sep hx))).symm
  have e : (A.obj Q).rk = Q.width := (b.a.mds.rk_obj _).trans (max_eq_left hq.le)
  rw [← e]
  exact g (A.bare_obj Q) apart (b.period.flat_obj d.qf) (hr Q d.qf hq) hy

end

/-!
## Product prices at the chart pair
-/

section

structure Entry (A : Slots G ℝ S) (L : Track G S) (i : ℝ) (u : Set Wire) (P : Chart G ℝ) : Prop where
  a : A.Seams
  v : L.Valid A i u
  good : Good i u P
  width : P.width ∈ Ioc L.d₀ L.d

structure Book (A : Slots G ℝ S) (M : Mix G S) (h : S.Gauge) (P Q : Chart G ℝ) : Prop
    extends Bench A M h where
  l : Entry A M.L M.i M.banned P
  r : Entry A M.R M.i M.banned Q
  ne : P.wire ≠ Q.wire

structure Peak (A : Slots G ℝ S) (M : Mix G S) (h : S.Gauge) (P Q : Chart G ℝ) : Prop
    extends Book A M h P Q where
  widthL : P.width = M.L.d
  widthR : Q.width = M.R.d

def book (A : Slots G ℝ S) (M : Mix G S) (P Q : Chart G ℝ) : Ledger G S where
  O := (A.box P Q).lo
  W := cyl A P Q (M.L.X P) ⊔ cyl A Q P (M.R.X Q)
  tri := A.tri P Q

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}
  {M : Mix G S} {h : S.Gauge}

namespace Entry

variable {L : Track G S} {i : ℝ} (e : Entry A L i u P)
include e

theorem pos : 0 < P.width := e.v.nonneg.trans_lt e.width.1
theorem d_pos : 0 < L.d := e.pos.trans_le e.width.2

theorem mem : Member A L.u P (L.X P) := e.v.member e.a e.good e.width.1
theorem member : Member A u P (L.X P) := e.mem.mono e.v.support

theorem gen (f : Entry A L i u P') : Generated A u P P' (L.X P) (L.X P') :=
  (e.v.gen e.good f.good e.width.1 f.width.1).mono e.v.support

theorem rk : (A.obj P).rk = P.width := (e.a.mds.rk_obj _).trans (max_eq_left e.pos.le)
theorem size : (A.obj P).size (L.X P) = L.t := e.v.size e.good e.width
theorem nonneg : 0 ≤ L.t := e.size ▸ e.mem.has.size_nonneg

theorem codim : (A.obj P).hi.rk - (L.X P).rk = P.width - L.t := by
  rw [← e.size, ← e.rk, Ivl.rk, Ivl.size]
  ring

theorem price : L.p (L.X P) = L.pay P.width := e.v.price e.good e.width
theorem finite : L.p (L.X P) ≠ ⊤ := by rw [e.price]; exact EReal.coe_ne_top _

theorem supports : Supports (insert P.wire L.u) (L.u, A.obj P, L.X P) :=
  ((supports_self _).mono (subset_insert ..)).prod
    (((e.a.mobile.supports_obj _).mono (by simp)).prod e.mem.supports)

theorem ferry (f : Entry A L i u P') (g : Ferry A u P Q P' Q' F) :
    F.image (cyl A P Q (L.X P)) = cyl A P' Q' (L.X P') :=
  g.image_cyl (e.gen f) (e.size.trans f.size.symm)

end Entry

namespace Book

variable (b : Book A M h P Q)
include b

theorem deck : Deck A M.banned P Q := b.toBench.deck b.l.good b.r.good b.ne

theorem corect : (book A M P Q).W = (A.obj P).corect (A.obj Q) (M.L.X P) (M.R.X Q) :=
  (Ivl.corect_eq b.l.mem.has b.r.mem.has).symm

theorem apart : Apart (M.L.u, A.obj P, M.L.X P) (M.R.u, A.obj Q, M.R.X Q) := by
  have pl := b.local_exclusions.subset b.left.support
  have pr := b.local_exclusions.subset b.right.support
  refine ⟨_, _, pl.insert _, pr.insert _, b.l.supports, b.r.supports, ?_⟩
  rw [disjoint_insert_left, disjoint_insert_right]
  exact ⟨fun h => h.elim b.ne (fun h => b.deck.left (b.right.support h)),
    fun h => b.deck.right (b.left.support h), b.disjoint⟩

omit b in
private theorem side {α : Type} [MulAction Sym α] {x : α} {I : Ivl S} {y : Cut S}
    (d : Apart x (u, I, y)) : Apart x (u, I.hi, y) :=
  d.fst.prod (d.snd.fst.hiK.prod d.snd.snd)

theorem cost : M.p (book A M P Q).W = M.cost P.width Q.width := by
  rw [b.corect, Ivl.corect,
    b.sum _ _ (A.obj_hi _) (A.obj_hi _) (A.bare_obj _).hi (A.bare_obj _).hi
      b.l.mem.has.2 b.r.mem.has.2 (side (side b.apart.symm).symm) b.l.finite b.r.finite,
    b.l.price, b.r.price, b.l.codim, b.r.codim, Mix.cost]
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]

theorem size : (A.box P Q).size (book A M P Q).W = M.bulk P.width Q.width := by
  have d := A.bare_obj Q
  have h := Ivl.size_corect b.l.mem.has b.r.mem.has d b.apart.snd.symm.snd
  rw [Ivl.rk_tensor d b.deck.separate.symm, b.l.rk, b.r.rk, b.l.size, b.r.size] at h
  rw [b.corect, Slots.box, Mix.bulk]
  linear_combination -h

theorem bill : (book A M P Q).Bill M (A.box P Q) P.width Q.width where
  denom := rfl
  bottom := b.bottom b.deck
  top := b.top b.deck
  has := by rw [b.corect]; exact b.l.mem.has.corect b.r.mem.has
  cost := b.cost
  size := b.size

theorem image
    (hom : F.Hom (A.box P Q) (A.box P' Q'))
    (l : F.image (cyl A P Q (M.L.X P)) = cyl A P' Q' (M.L.X P'))
    (r : F.image (cyl A Q P (M.R.X Q)) = cyl A Q' P' (M.R.X Q')) :
    F.image (book A M P Q).W = (book A M P' Q').W :=
  (hom.image_sup (b.l.mem.cyl _) _).trans (congrArg₂ (· ⊔ ·) l r)

end Book

namespace Peak

open Analysis.Langlands

variable (b : Peak A M h P Q)
include b

theorem bill : (book A M P Q).Bill M (A.box P Q) M.L.d M.R.d := by
  rw [← b.widthL, ← b.widthR]
  exact b.toBook.bill

theorem ready [T2Space G] [SecondCountableTopology G] : (book A M P Q).Ready M where
  price := b.price.toCore
  left := b.l.d_pos
  right := b.r.d_pos
  nonneg k := add_nonneg b.l.nonneg (mul_nonneg (Age.u_pos k).le b.r.nonneg)
  denom := b.bill.bottom
  pair := b.bill.has.1
  cost := b.bill.cost
  bulk := b.bill.size
  tri f := (A.has_tri P Q f).1
  neutral := b.tri b.deck
  mono := fun _ _ => A.tri_mono _ _
  sup := b.a.tri_sup_jordan b.ne
  market := ⟨A.number, b.a.market, fun f => by
    rw [← b.widthL, ← b.widthR]
    exact b.a.size b.ne f⟩

theorem transfer (b' : Peak A M h P' Q') (f : Ferry A M.banned P Q P' Q' F)
    (flat : h.Flat F)
    {k a} (hi : (book A M P' Q').Inside M k a) : (book A M P Q).Inside M k a :=
  b.bill.transfer b'.bill b.price.toCore f.iso (b.neutral f.l.apart flat).zero
    (b.image f.iso.hom (b.l.ferry b'.l f) (b.r.ferry b'.r f.swap))
    (A.has_tri _ _) f.tri hi

end Peak

namespace Bench

variable (b : Bench A M h)
include b

theorem peak (hp : Good M.i M.banned P) (hq : Good M.i M.banned Q) (ne : P.wire ≠ Q.wire)
    (wp : P.width = M.L.d) (wq : Q.width = M.R.d) : Peak A M h P Q :=
  ⟨⟨b, ⟨b.a, b.left, hp, ⟨b.left.wide.trans_le wp.ge, wp.le⟩⟩,
    ⟨b.a, b.right, hq, ⟨b.right.wide.trans_le wq.ge, wq.le⟩⟩, ne⟩, wp, wq⟩

theorem exists_book {d e} (hd : d ∈ Ioc M.L.d₀ M.L.d) (he : e ∈ Ioc M.R.d₀ M.R.d) :
    ∃ P Q, Book A M h P Q ∧ P.width = d ∧ Q.width = e := by
  obtain ⟨Q, hq, wq⟩ := Good.exists_width (G := G) b.epoch b.local_exclusions e
  obtain ⟨P, hp, wp, ne⟩ := Good.exists_away (G := G) b.epoch b.local_exclusions d Q.wire
  subst d e
  exact ⟨P, Q, ⟨b, ⟨b.a, b.left, hp, hd⟩, ⟨b.a, b.right, hq, he⟩, ne⟩, rfl, rfl⟩

theorem exists_peak : ∃ P Q, Peak A M h P Q := by
  obtain ⟨P, Q, c, wp, wq⟩ := b.exists_book ⟨b.left.wide, le_rfl⟩ ⟨b.right.wide, le_rfl⟩
  exact ⟨P, Q, ⟨c, wp, wq⟩⟩

end Bench

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
