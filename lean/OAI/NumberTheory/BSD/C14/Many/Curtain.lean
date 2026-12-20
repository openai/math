module

public import OAI.NumberTheory.BSD.C13.Placement
public import OAI.NumberTheory.BSD.C14.Many.Bid
public import OAI.NumberTheory.BSD.C14.Many.Geometry
public import OAI.NumberTheory.BSD.C14.Many.Sector
public import OAI.NumberTheory.BSD.C14.Register.API
public import OAI.NumberTheory.BSD.C14.Separate.Spans
public import OAI.NumberTheory.BSD.C14.Signed.Spec
import OAI.NumberTheory.BSD.C14.Dual.Sat

@[expose] public noncomputable section
set_option autoImplicit false

/-!
## Orders for the many-word comparison

We package a comparison request: a stage with probe and horizontal
sectors, a round on this stage (window, fresh index, cap), and offers in
the round (active and spare inputs, weight). For an offer we derive the
movement error and apply our charge bound.
-/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness HeckeWeil.AR HeckeWeil.JM Signed
open scoped BigOperators

variable {σ : Type*} {B : Bank σ} {u : Param}

structure Stand (B : Bank σ) (u : Param) where
  s : Separator u B
  Z : Finset (Addr σ)
  blocks : Blocks B.L (Key u)
  here (k) : B.Here Z (blocks.block k)
  apart : Disjoint (bits s.I) Z

structure Round (a : Stand B u) where
  shield : Shield a.s
  w : Finset ℕ
  wZ : Disjoint (bits w) a.Z
  fresh : Disjoint w a.s.I
  n : ℕ
  free (x) : Addr.slot x n ∉ a.Z
  D : ℝ
  pos : 0 < D

variable {a : Stand B u}

structure Offer (r : Round a) where
  b : Bid u
  x : Reg u.Box
  y : Finset ℕ
  f : Key u → B.X
  xw : x.bits ⊆ r.w
  yw : y ⊆ r.w
  apart : Disjoint x.bits y
  inputs : Collision.Inputs B Twins y f
  center (k) : len (f k) = 0
  cap (k) : InCap (-r.D) r.D (f k)

namespace Round
variable (r : Round a)

def word := r.w ∪ a.s.I

def paper : Finset (Addr σ) := bits r.w ∪ bits a.s.I

/-- All sites potentially used by comparison in this round
(except the fresh auxiliary and the vertical slot). -/
def sites := a.Z ∪ r.paper

lemma word_eq : bits r.word = r.paper := bits_union _ _

lemma wI : Disjoint (bits (σ := σ) r.w) (bits a.s.I) := disjoint_bits.mpr r.fresh

lemma clean : Disjoint a.Z r.paper :=
  Finset.disjoint_union_right.mpr ⟨r.wZ.symm, a.apart.symm⟩

lemma paper_sub : r.paper ⊆ r.sites := Finset.subset_union_right

lemma word_sub : bits r.word ⊆ r.sites := by rw [r.word_eq]; exact r.paper_sub

lemma sub : bits r.w ⊆ r.sites :=
  Finset.subset_union_left.trans r.paper_sub

lemma disj_aux (x) : Disjoint {Addr.slot x r.n} r.sites := by
  simp [sites, r.free, paper]

end Round

namespace Offer

variable {r : Round a} (o : Offer r)

lemma fresh : Disjoint o.x.bits a.s.I := r.fresh.mono_left o.xw

lemma subword : o.x.bits ∪ a.s.I ⊆ r.word := Finset.union_subset_union o.xw le_rfl

def move : Move B (Key u) where
  x := o.x.bits
  u := a.s.I
  Z := a.Z
  xu := o.fresh
  clean := by
    apply r.clean.symm.mono_left
    rw [← r.word_eq]
    exact bits_mono o.subword
  sectors := a.blocks
  support := a.here
  X := a.s.X
  probe := a.s.here
  g := glide a.s o.x
  on_bits := glide_on a.s o.x

lemma move_add (k j) : o.move.g (k+j) = o.move.g k * o.move.g j :=
  glide_add o.fresh k j

lemma on_word (k) : (o.move.g k).On r.word :=
  (o.move.on_bits k).mono o.subword

lemma desk : o.move.desk ⊆ r.paper := by
  rw [← r.word_eq]
  exact bits_mono o.subword

lemma work : o.move.work ⊆ r.sites :=
  Finset.union_subset (o.desk.trans r.paper_sub) Finset.subset_union_left

lemma spare : bits o.y ⊆ r.sites := (bits_mono o.yw).trans r.sub

lemma spare_desk : Disjoint (bits o.y) o.move.desk :=
  disjoint_bits.mpr (Finset.disjoint_union_right.mpr ⟨o.apart.symm, r.fresh.mono_left o.yw⟩)

lemma spare_work : Disjoint (bits o.y) o.move.work :=
  Finset.disjoint_union_right.mpr ⟨o.spare_desk, r.wZ.mono_left (bits_mono o.yw)⟩

def active (k) := dil o.b.w (r.shield.H o.x k)

def C (k) := cadd (o.active k) (o.f k)

lemma active_on : Collision.Inputs B Twins o.x.bits o.active :=
  (r.shield.inputs o.x).dil _

lemma active_cap (k) : InCap (-o.b.active) o.b.active (o.active k) := by
  rw [Bid.active, ← mul_neg]
  exact (r.shield.cap o.x k).dil o.b.pos.le

lemma active_center (k) : len (o.active k) = 0 := by
  rw [active, len_dil o.b.pos.le, r.shield.center, mul_zero]

lemma valid : Collision.Inputs B Twins (o.x.bits ∪ o.y) o.C :=
  (o.active_on.mono Finset.subset_union_left).cadd (o.inputs.mono Finset.subset_union_right)

lemma region : bits o.x.bits ∪ bits o.y ⊆ bits (σ := σ) r.w :=
  Finset.union_subset (bits_mono o.xw) (bits_mono o.yw)

lemma step (k) : B.Step (bits o.x.bits ∪ bits o.y) (o.C k) := by
  rw [← bits_union]
  exact o.valid.step k

lemma C_center (k) : len (o.C k) = 0 := by
  rw [C, len_cadd, o.active_center, o.center, add_zero]

lemma C_cap (k) :
    InCap (-(o.b.active + r.D)) (o.b.active + r.D) (o.C k) := by
  rw [neg_add]
  exact cap_add (o.active_cap k) (o.cap k)

lemma invariant (j k) : B.act (o.move.g j) (o.C k) = o.C k := by
  rw [C, active, B.act_cadd, B.act_dil,
    (o.inputs.step k).supp.act_fix (o.move.on_bits j) o.spare_desk.symm]
  exact congrArg (fun z => cadd (dil o.b.w z) _) (r.shield.act_glide o.fresh k j)

lemma to_base (k) : o.C k ≤ shift (o.f k) o.b.active := by
  rw [← cadd_anchor, cadd_comm]
  exact cadd_mono (o.active_cap k).2 le_rfl

lemma of_base (k) : o.f k ≤ shift (o.C k) o.b.active := by
  rw [le_shift_iff, ← cadd_anchor, cadd_comm]
  exact cadd_mono (o.active_cap k).1 le_rfl

def guard (k) := guardFlag a.s (r.shield.H o.x k)

lemma active_paid (k) : paid o.move.X o.b.penalty (o.active k) =
    shift (dil o.b.penalty (o.guard k)) (-o.b.penalty) := by
  rw [guard, guardFlag, dil_cadd, dil_dil o.b.penalty_pos.le u.X_pos.le, o.b.penalty_eq]
  rfl

lemma displacement (k) :
    d1 (B.act (o.move.g (-k)) (paid o.move.X o.b.penalty (o.active k)))
      (paid o.move.X o.b.penalty (o.active k)) =
      o.b.penalty * d1 (B.act (o.move.g k) (o.guard k)) (o.guard k) := by
  have e : o.move.g (-k) = (o.move.g k)⁻¹ := glide_neg o.fresh k
  rw [e, ← B.d1_act (o.move.g k), B.act_act_inv, d1_comm,
    active_paid, B.act_shift, B.act_dil]
  simp only [d1, gap_shift, gap_dil o.b.penalty_pos.le, mul_add]

/-- Properties needed from the comparison maps, for one offer on one
slot. Here Λ and F are sampled on `C`, base on `f`. -/
structure Trio (N : ℕ+) (S : Finset (Addr σ)) (slot : Box → B.L)
    (cell : (bins u N).Ticket → B.L) (Λ base F : B.X) : Prop where
  disj : Disjoint S r.sites
  supp : B.On (S ∪ (bits o.x.bits ∪ bits o.y)) Λ
  supp_base : B.On (S ∪ bits o.y) base
  invariant (k) : B.act (o.move.g k) Λ = Λ
  to_base : Λ ≤ shift base o.b.active
  of_base : base ≤ shift Λ o.b.active
  cap : Λ ≤ anchor (o.b.cap r.D N)
  cap_paint : InCap (-(o.b.cap r.D N)) (o.b.cap r.D N) F
  rect (i v) : cell i ⊓ cut (o.C i.1) v ≤ cut F ((bins u N).z u.P i + v)
  edge (D) : D ≤ o.b.box → value (slot D) Λ = 0

def J (F : B.X) := o.move.turnF (paid a.s.X o.b.penalty F)

/-- Two properties needed to obtain the price bound. -/
structure Tally (slot : Box → B.L) (Λ F : B.X) (V : B.L) : Prop where
  len_lb : len a.s.X ≤ len V
  charge (D) : D ≤ o.b.box → D.h = o.b.box.h →
    value (slot D ⊓ V) Λ - value (slot D ⊓ V) (o.J F) ≤ o.b.bias * len (slot D)

variable {H : Type*} [AddCommGroup H] [Infinite H] {t : Tags u.Γ H}

theorem tally {N : ℕ+} {e : ℝ} {Λ base F : B.X}
    (h : o.b.Ready r.D N) (he : half u ≤ e)
    (w : Board (h.schedule he) t o.move) (hκ : w.κ e ≤ len a.s.X + 1 / u.X^10)
    (z : o.Trio N w.S w.slot w.tile.bins.block Λ base F) :
    o.Tally w.slot Λ F w.V := by
  let tr : Trial o.move w.tile w.V := {
    spare := bits o.y
    slot_work := w.apart_work
    slot_spare := z.disj.mono_right o.spare
    spare_work := o.spare_work
    supp_V := w.here
    a := o.b.active
    b := o.b.penalty
    g := r.D
    c := o.b.cap r.D N
    ha := o.b.active_pos.le
    hb := o.b.penalty_pos
    hc := (o.b.cap_pos r.pos.le N).le
    slack := fun i => by
      change _ ≤ (bins u N).z u.P i + _
      unfold Bid.cap
      linear_combination (abs_le.mp (z_bound u N i)).1
    active := o.active
    G := o.f
    on_active := fun k => (o.active_on.step k).supp
    on_G := fun k => (o.inputs.step k).supp
    cap_active := o.active_cap
    cap_G := o.cap
    mean_active := o.active_center
    mean_G := o.center
    Λ := Λ
    base := base
    paint := F
    cap := z.cap
    cap_paint := z.cap_paint
    to_base := z.to_base
    of_base := z.of_base
    supp := z.supp
    supp_base := z.supp_base
    invariant := z.invariant
    paint_rect := z.rect }
  have move_error : tr.movement ≤ o.b.penalty * u.X ^ (-1/8 : ℝ) := by
    change (𝔼 k, d1 (B.act (o.move.g (-k)) (paid o.move.X o.b.penalty (o.active k)))
      (paid o.move.X o.b.penalty (o.active k))) ≤ _
    simp_rw [o.displacement, ← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (r.shield.movement o.x o.fresh) o.b.penalty_pos.le
  have charge (I : Band) (hi : I ≤ o.b.box.band) :=
    w.charge hi hκ tr (h.gain he) z.edge
  constructor
  · have hlen := (charge _ le_rfl).1
    have one : len (w.R o.b.box.band) = 1 :=
      (w.len_slot le_rfl).trans (div_self o.b.box.m_pos.ne')
    rw [one, one_mul] at hlen
    exact hlen.trans (len_mono inf_le_right)
  · intro D hd eq
    have e : w.slot D = w.R D.band := congrArg w.slot (Box.ext rfl eq)
    rw [e, mul_comm o.b.bias]
    apply (charge D.band hd.1).2.trans
    apply mul_le_mul_of_nonneg_left _ (len_nonneg _)
    exact add_le_add (add_le_add le_rfl move_error) (h.charge_error he)

end Offer

open Filter

/-- A single comparison that responds to all bids ready for `N`. -/
def Responds (r : Round a) (q : Purse B) (N : ℕ+) : Prop :=
  ∃ P : Collision.Comparison B (Twins (u := u)) r.word r.n,
    (∀ f, Collision.Inputs B Twins r.word f → B.Neutral (P.lam f)) ∧
    ∀ o : Offer r, o.b.Ready r.D N →
      q.turn a.blocks o.move.g
        (cadd (dil o.b.box.m⁻¹ (P.lam o.C)) (indic a.s.X)) ≤ u.X ^ (-1/16 : ℝ)

theorem simultaneous {q : Purse B} (h : ∀ (r : Round a) N, Responds r q N) :
    Simultaneous a.s a.Z q a.blocks (scale u) := by
  intro shield w hwZ hws n free menu _ pos D hD
  let r : Round a := ⟨shield, w, hwZ, hws, n, free, D, hD⟩
  let bid (i : ↥menu) : Bid u := ⟨i, pos _ i.property⟩
  have hn : ∀ᶠ N in atTop, ∀ i, (bid i).Ready D N :=
    eventually_all.mpr (fun i => (bid i).eventually_ready D)
  obtain ⟨N, ok⟩ := hn.exists
  obtain ⟨P, neutral, low⟩ := h r N
  refine ⟨P, neutral, ?_⟩
  intro c hc x hx y hy d f hf center cap
  let o : Offer r := ⟨bid ⟨c, hc⟩, x, y, f, hx, hy, d, hf, center, cap⟩
  have k := low o (ok ⟨c, hc⟩)
  rw [Bid.inv_mass] at k
  exact k

end OAI.NumberTheory.BSD.C14.Many

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR C07 Frames
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w} {u : Param}

def tags (u : Param) : Tags u.Γ Dyad where
  label := ⟨u.asDyad, u.asDyad_injective⟩
  fresh := (Set.finite_range u.asDyad).exists_notMem.choose
  diff k e := (Set.finite_range u.asDyad).exists_notMem.choose_spec ⟨k, e⟩

def label (u : Param) : Key u → Fin u.d → Dyad := (tags u).idx

lemma tags_add (x y : u.Γ) : (tags u).label (x + y) = (tags u).label x + (tags u).label y :=
  u.asDyad.map_add _ _

/-- Common horizontal data. -/
structure Counter (a : Stand F.B u) where
  H : A.Bundle
  frame : F.Frame H a.Z
  tab : Fin u.d → Dyad → ℝ → H.DCut
  block_le (k) : a.blocks.block k ≤ ⨅ i,
    frame.send (tab i (label u k i) (u.wid / (Fintype.card u.Γ : ℝ)))
  probe : a.s.Cheap
  raw : ℚ → A.Bundle
  pkt : ∀ c, Fin u.d → Dyad → ℝ → (raw c).DCut
  span (c : ℚ) : (u.wid : ℝ) ≤ (c : ℝ) → (c : ℝ) ≤ 2 * u.wid →
    a.s.Many (raw c) (pkt c)
  rank : H.rank = (raw u.wid).rank
  transfer (K : A.Bundle) (k : Key u → K.DCut) (y v) :
    len (statistic tab (fun j => y + label u j) k v) =
      len (statistic (pkt u.wid) (label u) k v)

variable {a : Stand F.B u}

namespace Round

variable (r : Round a)

abbrev book := w.page r.w ⊗ᵦ w.page a.s.I

def bookFrame : F.Frame r.book r.paper :=
  (F.page r.w).tens (F.page a.s.I) r.wI

end Round

namespace Offer

variable {r : Round a} (o : Offer r)

/-- Copies of the horizontal test. -/
def shot (j : Key u) : r.book.DCut :=
  r.bookFrame.back (o.move.echo j)

lemma send_shot (j) : r.bookFrame.send (o.shot j) = o.move.echo j :=
  r.bookFrame.send_back ((o.move.echo_here j).mono o.desk)

lemma cover : bits (a.s.I ∪ o.x.bits) ⊆ r.paper := by
  rw [Finset.union_comm]
  exact o.desk

end Offer

namespace Counter

variable (c : Counter a)

def pktBank (i g d) := c.frame.send (c.tab i g d)

abbrev table (r : Round a) := c.H ⊗ᵦ r.book

def tableFrame (r : Round a) : F.Frame (c.table r) r.sites :=
  c.frame.tens r.bookFrame r.clean

variable {r : Round a} (o : Offer r)

include c in
lemma good_shot (j) : r.book.DGood (o.shot j) := by
  have hx : bits a.s.I ⊆ r.paper := Finset.subset_union_right
  obtain ⟨e, he⟩ := r.bookFrame.exists_handles (o.move.on_bits j) o.desk
  have hv := (c.probe r.bookFrame hx).1.dcomap e.hom
  suffices e.hom.fiber.dcomap (r.bookFrame.back a.s.X) = o.shot j from this ▸ hv
  apply r.bookFrame.send_injective
  exact (he _).trans
    ((congrArg _ (r.bookFrame.send_back (a.s.here.mono hx))).trans (o.send_shot j).symm)

lemma tester_cost (t : ℚ) (ht₀ : (u.wid : ℝ) ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 2 * u.wid)
    (v) (hv : v ≤ 2 * half u) :
    (c.raw t ⊗ᵦ r.book).cost (statistic (c.pkt t) (label u) o.shot v) ≤
      ↑((c.raw t ⊗ᵦ r.book).rank * 3) := by
  rw [AC.Bundle.cost_le_coe, mul_comm _ (3 : ℝ)]
  exact (c.span t ht₀ ht₁).cheap o.x o.fresh.symm r.bookFrame o.cover v hv

lemma len_through (y v) :
    len (through (tags u) o.move c.pktBank y v) =
      (c.table r).rank⁻¹ * len (statistic (c.pkt u.wid) (label u) o.shot v) := by
  rw [← c.transfer r.book o.shot y v, ← (c.tableFrame r).len_send]
  rw [through, statistic, testedJoin, Generic.send_iSup]
  refine congrArg len (iSup_congr fun i => Eq.symm ?_)
  refine (c.frame.tens_send r.bookFrame r.clean _ _).trans ?_
  simp only [stairCut, Generic.send_iSup, Generic.send_iInf, o.send_shot]
  rfl

lemma uniform (y v) :
    len (through (tags u) o.move c.pktBank y v) = len (through (tags u) o.move c.pktBank 0 v) := by
  rw [len_through, len_through]

lemma fraction (y v) (hv : v ≤ 2 * half u) :
    len (through (tags u) o.move c.pktBank y v) ≤ len a.s.X + 1 / u.X^10 := by
  rw [len_through, inv_mul_le_iff₀ (c.tableFrame r).pos, mul_comm _ (_ + _)]
  have e : (c.table r).rank = (c.raw u.wid ⊗ᵦ r.book).rank := by
    simp only [table, AC.Bundle.rank_tens, c.rank]
  rw [e]
  have hw := c.span u.wid (by simp) (by
    rw [Rat.cast_natCast]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  exact hw.len o.x o.fresh.symm r.bookFrame o.cover v hv

end Counter
end OAI.NumberTheory.BSD.C14.Many

/-!
## The curtain

Common vertical data on top of a counter: a placement at width `N`,
paired with the horizontal bundle, with crossing label motion. We set
up the loom and scored sector, and obtain, for any ready offer, a witness
in its cone-threshold window on which we have both the geometric
rules and the amplified cheap price.
-/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR C13 Loom
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {pr : Set Nat.Primes} {u : Param} {a : Stand F.B u}

/-- Zone: representative of the simultaneous orbit. Use the same
index type; non-representatives have empty sector. -/
def zone (u : Param) (k : Key u) : Key u := (Quotient.mk (twinSetoid u) k).out

lemma twins_zone (k : Key u) : Twins (zone u k) k :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (twinSetoid u) k))

lemma zone_twins {k k' : Key u} (h : Twins k k') : zone u k = zone u k' :=
  congrArg Quotient.out (Quotient.sound (s := twinSetoid u) h)

def Counter.arena (c : Counter a) (P : Placement A pr u.d) : Arena A pr u.d :=
  ⟨P, c.H, c.tab⟩

def tol (N : ℕ+) := 1 / ((N : ℕ) : ℝ)
lemma tol_pos (N : ℕ+) : 0 < tol N := one_div_pos.mpr (by positivity)

structure Curtain (V : PlaceEnv A pr) (p q : pr) (c : Counter a) (N : ℕ+) where
  P : Placement A pr u.d
  rel : Relabel V
  C : ℝ
  small : C ∈ Set.Icc 0 u.X
  ne : p ≠ q
  motion : (tags u).Motion (zone u) rel
  valid : P.Valid V rel (N : ℕ) C
  rules : (c.arena P).Rules V (N : ℕ) u.wid
  cheap : (c.arena P).Cheap (N : ℕ) u.wid (tol N) C c.raw c.pkt

namespace Curtain

variable {V : PlaceEnv A pr} {p q : pr} {c : Counter a} {N : ℕ+}
  (k : Curtain V p q c N)

def loom : Loom V p q := ⟨k.P.R⟩

lemma ok : k.loom.OK := ⟨k.valid.full, k.ne, k.valid.rho_pos⟩

lemma warp : (bins u N).Warp k.loom k.P.pkt k.rel := by
  refine ⟨k.ok, ?_⟩
  have h := k.valid.packet
  simp only [Rat.cast_natCast] at h
  exact h

lemma vertical (i g d) : k.loom.Cheap (fun B => k.P.pkt B 0 i g d) :=
  (k.ok.cheap_pkt_iff (k.warp.law.one i) g d).mpr (fun B => k.valid.cheap B i g d)

def sector : k.loom.Sector (bins u N).Ticket (Key u) :=
  (bins u N).sector k.loom (tags u) k.P.pkt (zone u) u.P

abbrev arena := c.arena k.P

variable {r : Round a} (o : Offer r)

abbrev market := k.arena.obj o.b.box o.b.box.m ⊗ᵦ r.book

def tested (e : ℝ) : (k.market o).DCut :=
  k.arena.tested o.b.box o.b.box.m (label u) r.book o.shot o.b.slope e

structure Witness (e : ℝ) : Prop where
  lo : half u ≤ e
  hi : e ≤ 2 * half u
  rules (j : Key u) : C07.ConeRules o.b.box
    (k.arena.slot o.b.box o.b.box.m)
    (k.arena.v o.b.box o.b.box.m)
    (fun i g => k.arena.h o.b.box o.b.box.m i (g + label u j i))
    (fun _ => (bins u N).W) (fun _ => u.wid) o.b.slope e
    (k.arena.cone o.b.box o.b.box.m (label u j) o.b.slope e)
  dgood : (k.market o).DGood (k.tested o e)
  fee : (k.market o).fee (k.tested o e) ≤ (k.market o).rank * u.X ^ 2

theorem exists_witness (h : o.b.Ready r.D N) : ∃ e, k.Witness o e := by
  have hN : (0 : ℚ) < (N : ℕ) := by positivity
  have hw : (0 : ℚ) < u.wid := Nat.cast_pos.mpr u.wid_pos
  obtain ⟨x,y,gain,hx₀,hx₁,hy₀,hy₁⟩ :=
    Gain.exists_widths (a := (N : ℕ)) u.d_pos o.b.box.band.lower_pos hw
      (by simp only [Rat.cast_natCast]; exact h.wide)
  simp only [Rat.cast_natCast] at hx₀ hx₁
  have ylo : (u.wid : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy₀
  have yhi : (y : ℝ) ≤ 2 * u.wid := by exact_mod_cast hy₁
  have hD : half u ≤ 2 * half u := le_mul_of_one_le_left (half_scale_pos u).le (by norm_num)
  have window : 2 * half u ≤ min (o.b.box.band.lower * ((N : ℕ) : ℚ)) ((u.wid : ℚ) : ℝ) / 8 := by
    simp only [Rat.cast_natCast]
    exact h.window
  obtain ⟨e, he, _, dgood, fee⟩ := k.cheap o.b.box (label u) r.book o.shot r.bookFrame.neutral
    r.bookFrame.pos (c.good_shot o) o.b.upper (half_scale_pos u) hD window gain
    (show (0:ℝ) ≤ 3 from by norm_num) (fun v hv => c.tester_cost o y ylo yhi v hv.2)
  refine ⟨e, ?_, he.2.le, fun j => ?_, dgood, fee.trans ?_⟩
  · linarith only [he.1]
  · obtain ⟨hp, hb⟩ := witness_bounds o.b.box.band.lower_pos hN hw hD window he
    have rules := k.rules.many o.b.box o.b.box.m (label u j) o.b.upper hp hb
    simp only [Rat.cast_natCast] at rules
    exact rules
  · exact mul_le_mul_of_nonneg_left (h.fee_budget hx₀ hx₁ ylo yhi k.small.1 k.small.2)
      (k.market o).rank_nonneg

end Curtain
end OAI.NumberTheory.BSD.C14.Many
