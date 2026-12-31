module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BScoreDrop

/-!
# Cut, symmetry and assembly

Here we use Score.Drop to identify exact leading coefficients (e.g.,
pay for just one transaction; the corresponding coefficient, even
with the whole solver running, might as well have been run with just
that one pencil).

We also put together the full accounting, completing CentsTheory;
and establish the required solver symmetries, completing Theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section
section
namespace Pen

open ZoomCalc

/-! ## Depending on a subset of stamps -/

namespace Page

variable [Zoom] {σ : Type} {s : Staff}
variable (a : Page s) (f : Fog s) (d : Drum KC)
variable {p q : Ink K KC} {stamp : Coin s.size → σ} {m : MI σ}

theorem emit_empty (p : Ink K KC) (h : ∀ k, m (stamp k) = 0) :
    a.emit f d p stamp m = 0 := by
  refine Finset.sum_eq_zero fun n _ => ite_eq_right fun hn => ?_
  have lt := n.basis_le_degree stamp (n.counts stamp m) (stamp n.leaf)
  rw [hn.1, MI.basis_self, h] at lt
  contradiction

theorem emit_paid
    (h : ∀ (l : s.Lane) e t, m (stamp (.marker (s.batch l) t)) ≠ 0 → p l e t = q l e t) :
    a.emit f d p stamp m = a.emit f d q stamp m := by
  unfold emit
  refine Finset.sum_congr rfl fun n _ => ?_
  split
  · unfold Glyph.write
    refine congrArg (fun v => (_ * v) • _) (Finset.prod_congr rfl fun t _ => ?_)
    by_cases hz : n.counts stamp m t = 0
    · rw [hz, pow_zero, pow_zero]
    · simp only [Glyph.spot, Glyph.mark, h _ _ t hz]
  · rfl

end Page
end Pen
end

section
namespace Credit

open Crown ZoomCalc Pen Set

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {a b : Board e.toParcel}

/-- Crop from b (big) to a (small), perhaps with change of sheet. Don't
care about inputs at stamps not used at the degree in question. -/
structure Crop (f : Cast e a) (g : Cast e b)
    (s t : OrderSheet e.y) (n : e.Index) : Prop where
  now : a.plan.now ⊆ b.plan.now
  ahead : a.plan.ahead ⊆ b.plan.ahead
  visits : a.plan.visits → b.plan.visits
  guest (h) : g.guest (visits h) = f.guest h
  sheet : t.root = s.root
  soft (i) : n (.soft i) ≠ 0 → t.soft i = s.soft i
  pen {c} : c ∈ a.plan.now →
    ∀ lane wing neg, n (.now c (.marker (laneBatch e.y lane) neg)) ≠ 0 →
      channel (t.ink c) lane wing neg = channel (s.ink c) lane wing neg
  pass {c} : c ∈ b.plan.now → c ∉ a.plan.now → ∀ k, n (.now c k) = 0
  passAhead {c} : c ∈ b.plan.ahead → c ∉ a.plan.ahead → ∀ k, n (.ahead c k) = 0
  passGuest : b.plan.visits → ¬a.plan.visits → ∀ j, n (.guest j) = 0

namespace Crop

variable {s t : OrderSheet e.y} {n m : e.Index}
variable {f : Cast e a} {g : Cast e b} (h : Crop f g s t n)

abbrev leaf (i : a.plan.Leaf) : b.plan.Leaf :=
  ⟨i.stand, i.cell, by
    rcases i with ⟨_|_, _, hi⟩
    · exact h.ahead hi
    · exact h.now hi⟩

abbrev crop : a.plan.tune.Crop b.plan.tune where
  id p := p.id
  clean _ _ hp := hp
  mem p := by
    induction p using a.plan.packetCases with
    | pen i => exact (h.leaf i).seat.mem
    | tone => exact b.seat.mem
    | guest va =>
      have vb := h.visits va
      cases a; swap; · cases va
      cases b; swap; · cases vb
      exact (Plan.guestSeat _ vb).mem

include h

theorem range_pen (i : b.plan.Leaf) (j) (hi : i.cell ∈ a.plan.cells i.stand) :
    i.seat.note j ∈ range h.crop.note :=
  ⟨(Plan.Leaf.seat (p := a.plan) ⟨i.stand, i.cell, hi⟩).note j, rfl⟩

theorem range_guest (va : a.plan.visits) :
    b.plan.guestNote (h.visits va) ∈ range h.crop.note := by
  refine ⟨a.plan.guestNote va, ?_⟩
  have vb := h.visits va
  cases a; swap; · cases va
  cases b; swap; · cases vb
  rfl

variable [Press] [Chief]

theorem pipe (v : K) (u : a.plan.tune.Note) (θ) :
    (g.score v).pipe (h.crop.note u) θ = (f.score v).pipe u (h.crop.clocks θ) := by
  unfold Cast.score
  induction u using a.plan.noteCases with
  | tone _ i =>
    rw [Tape.pipe_tone _ _ b.rings i, Tape.pipe_tone]
    rfl
  | guest va =>
    have vb := h.visits va
    cases a; swap; · cases va
    cases b; swap; · cases vb
    rw [Tape.pipe_guest _ _ vb, Tape.pipe_guest]
    exact congrArg (fun r => (r.single v).pipe) (h.guest va)
  | pen i j =>
    rw [Tape.pipe_pen _ _ (h.leaf i) j, Tape.pipe_pen]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases i with ⟨_|_, _, hi⟩
    · have hb := h.ahead hi
      cases a; swap; · exact (Finset.notMem_empty _ hi).elim
      cases b; swap; · exact (Finset.notMem_empty _ hb).elim
      rcases hj with rfl|rfl|rfl <;> rfl
    · rcases hj with rfl|rfl|rfl <;> rfl

theorem seed (hm : m ≤ n) (v : K) (u : a.plan.tune.Note) :
    h.crop.Pairs ((f.ink s v).seed u m) ((g.ink t v).seed (h.crop.note u) m) := by
  unfold Cast.ink
  induction u using a.plan.noteCases with
  | tone _ i =>
    rw [Tape.seed_tone _ _ _ _ _ b.rings i, Tape.seed_tone]
    exact fun _ _ => rfl
  | guest va =>
    have vb := h.visits va
    cases a; swap; · cases va
    cases b; swap; · cases vb
    rw [Tape.seed_guest _ _ _ _ _ vb, Tape.seed_guest]
    intro θ x
    exact congrArg (fun r => (r.single v).emit Stamp.guest m (θ (Plan.guestNote _ vb), x))
      (h.guest va)
  | pen i j =>
    rw [Tape.seed_pen _ _ _ _ _ (h.leaf i) j, Tape.seed_pen]
    intro θ x
    unfold Pen.Device.seed
    split; swap; · rfl
    rcases i with ⟨_|_, c, hi⟩
    · have hb := h.ahead hi
      cases a; swap; · exact (Finset.notMem_empty _ hi).elim
      cases b; swap; · exact (Finset.notMem_empty _ hb).elim
      rfl
    · apply Page.emit_paid
      intro lane wing neg hn
      exact congrFun (congrFun (h.pen hi lane wing neg
        (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (hm _)))) v) (θ b.note)

end Crop

namespace Cast

variable [Press] [Chief] (g : Cast e b) (t : OrderSheet e.y) {n m : e.Index}

theorem seed_pen (v) (hm : m ≤ n) (i : b.plan.Leaf)
    (h : ∀ k, n (b.stamps.pen i k) = 0) (j) :
    (g.ink t v).seed (i.seat.note j) m = 0 := by
  unfold ink
  rw [Tape.seed_pen]
  funext x
  unfold Pen.Device.seed
  split; swap; · rfl
  exact Page.emit_empty _ _ _ _ fun k =>
    Nat.eq_zero_of_le_zero ((hm _).trans (h k).le)

omit [Press] [Chief] in
theorem marker (hm : m ≤ n) {k} (he : MI.basis k = m) : n k ≠ 0 :=
  Nat.ne_of_gt ((show 1 ≤ m k by rw [← he, MI.basis_self]).trans (hm k) : 1 ≤ _)

theorem seed_guest (v) (hm : m ≤ n) (vb : b.plan.visits)
    (h : ∀ j, n (.guest j) = 0) :
    (g.ink t v).seed (b.plan.guestNote vb) m = 0 := by
  unfold ink
  rw [Tape.seed_guest]
  funext x
  exact congrFun (Single.emit_of_ne _ _ fun j he => marker hm he (h (b.color j))) _

end Cast

variable {s t : OrderSheet e.y} {n m : e.Index}
variable {f : Cast e a} {g : Cast e b} (h : Crop f g s t n)

namespace Crop

include h

theorem bed (hm : m ≤ n) (v) : e.series t v m = e.series s v m := by
  by_cases hz : m = 0
  · rw [hz, Parcel.series_zero, Parcel.series_zero, h.sheet]
  by_cases hm' : ∀ i, m ≠ MI.basis (.soft i)
  · rw [Parcel.series_off _ _ _ hz hm', Parcel.series_off _ _ _ hz hm']
  push Not at hm'
  obtain ⟨i, rfl⟩ := hm'
  rw [Parcel.series_soft, Parcel.series_soft, h.soft i (Cast.marker hm rfl)]

variable [Press] [Chief]

theorem skipped (hm : m ≤ n) (v) (u) (hu : u ∉ range h.crop.note) :
    (g.ink t v).seed u m = 0 := by
  induction u using b.plan.noteCases with
  | tone _ i => exact (hu ⟨a.plan.toneNote a.rings i, rfl⟩).elim
  | guest vb =>
    exact g.seed_guest t v hm vb
      (h.passGuest vb fun va => hu (h.range_guest va))
  | pen i j =>
    have skip := mt (h.range_pen i j) hu
    refine g.seed_pen t v hm i ?_ j
    rcases i with ⟨_|_, _, hi⟩
    · cases b; swap; · exact (Finset.notMem_empty _ hi).elim
      exact h.passAhead hi skip
    · exact h.pass hi skip

end Crop

variable [Press] [Chief] [Theory] [Score.Theory]
variable {l : Lease} {w : ℝ}

theorem Cast.Legal.converges (hg : g.Legal l) (ht : b.Buys e l w t)
    (hn : n.size ≤ e.y.depth) (v) :
    (g.score v).Converges (g.ink t v) (Iic n) ∧ (g.score v).Silent := by
  obtain ⟨_,_,hp⟩ := hg.admit
  have pf := hp.built.played (hp.use ht)
  have both := And.intro
    (pf.correct.converges (D := Iic n) (fun _ hm => (MI.size_mono hm).trans hn)
      (Parcel.point v))
    (pf.chain.silent (Parcel.point v))
  rw [hp.badge.booking.score, hp.badge.assigned.score, hp.badge.assigned.ink] at both
  exact both

include h

theorem Crop.coeff [RawTheory] (hg : g.Legal l) (ht : b.Buys e l w t)
    (hn : n.size ≤ e.y.depth) :
    g.coeff t n = f.coeff s n := by
  have drop (v) : Score.Drop h.crop (f.score v) (g.score v)
      (f.ink s v) (g.ink t v) (Iic n) :=
    let hp := hg.converges ht hn v
    ⟨MI.down_le n,hp.1,rfl,h.pipe v, fun _ => hp.2 _, fun hm => h.bed hm v,
      fun hm => h.seed hm v, fun hm => h.skipped hm v⟩
  apply Prod.ext
  · exact funext fun v => funext fun x => (drop v).e isLowerSet_univ self_mem_Iic 0 x
  · exact funext fun v => funext fun z => (drop v).ham isLowerSet_univ self_mem_Iic 0 z

end Credit
end

/-! ## Soft leading term

In any degree of size one, quadratic terms vanish — seen by the
unlimited reserve trick, so we need no separate determinism argument.
-/

section
namespace Score.Hall.Played

open Set ZoomCalc

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ] [PriceTheory]
variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}
variable {n : MI σ}

theorem atom_cost (h : H.Played L G k) (hn : n ∈ H.D) (h1 : n.size = 1)
    (b) (r : ℝ) :
    ∃ p q, (H.score L b).Cost (k b) (H.Ω b) n p q r := by
  obtain ⟨p, hp⟩ := h.bound_box hn
  let w := max H.w H.ow
  have hw : 0 < w := h.chain.ok.w_pos.trans_le (le_max_left ..)
  let q := p - w
  let τ : Logic.Tariff σ := ⟨Iic n, fun _ => q, max (10^6*w) (r + 10^4*w - q)⟩
  have plan : H.PricePlan τ w := by
    refine ⟨⟨MI.down_le n, ?_⟩, fun _ => h.chain.ok.down.mem hn,
      le_max_left .., le_max_right ..,le_max_left ..⟩
    intro i j hs hi hj
    have := MI.size_pos.mpr hi
    have := MI.size_pos.mpr hj
    have hl := MI.size_mono (show i+j ≤ n from hs)
    rw [MI.size_add] at hl
    omega
  have f : (k b).Funds τ w := ⟨
    fun hs _ => (hp _ hs b).1.mono (sub_le_self _ hw.le),
    fun hs _ a => ((hp _ hs b).2 a).mono (sub_add_cancel p w).le⟩
  refine ⟨_,_,(h.cost plan f (show n ≤ n from le_rfl) (MI.size_pos.mp (by omega))).mono
    le_rfl le_rfl ?_⟩
  rw [le_sub_iff_add_le,add_comm (τ.p n), ← sub_le_iff_le_add]
  exact le_max_right ..

variable [Theory]

theorem linear (h : H.Played L G k) (hn : n ∈ H.D) (h1 : n.size = 1) (b) :
    let p := H.score L b; let i := k b
    (∀ x, p.e i univ n (0,x) = Raw.L p.Λ i.lead (i.bed n) x) ∧
      (∀ z ∈ H.Ω b, p.ham i univ n (0,z) = DQ i.lead (i.bed n) z) := by
  intro p i
  constructor
  · have hr : p.reaction i univ n = 0 := by
      refine zero_of_price fun r => ?_
      obtain ⟨_,_,hc⟩ := h.atom_cost hn h1 b r
      exact hc.reaction isLowerSet_univ
    change p.e i univ n - Raw.lin p.Λ i.lead (p.h i univ n) = 0 at hr
    rw [h.correct.h_univ hn] at hr
    exact fun x => congrFun (sub_eq_zero.mp hr) _
  · intro z hz
    have hr : p.trailing i univ n (0,z) = 0 := by
      refine zero_of_price fun r => ?_
      obtain ⟨_,_,hc⟩ := h.atom_cost hn h1 b r
      exact hc.trailing isLowerSet_univ _ hz
    change p.ham i univ n (0,z) - dq i.lead (p.h i univ n) (0,z) = 0 at hr
    rw [h.correct.h_univ hn] at hr
    exact sub_eq_zero.mp hr

end Score.Hall.Played
end

section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom] [Press] [Chief]

theorem Cast.Legal.soft [Theory] [Score.Theory] [Score.PriceTheory]
    {e : Venue} {a : Board e.toParcel} {f : Cast e a} {l} (hf : f.Legal l)
    {w s} (hs : a.Buys e l w s) (hn : s.root = e.nom) (i) (r) :
    Head.Worth r (f.coeff s (MI.basis (.soft i)) - e.linear (s.soft i)) := by
  obtain ⟨_,_,hp⟩ := hf.admit
  have hd : (MI.basis (.soft i) : e.Index).size ≤ e.y.depth := by
    rw [MI.size_basis]; exact le_trans (by decide) (fifty_le e.y)
  have pf (v) := (hp.built.played (hp.use hs)).linear hd (MI.size_basis _) (Parcel.point v)
  simp only [hp.badge.booking.score,hp.badge.assigned.score,hp.badge.assigned.ink] at pf
  have he (v) : (f.ink s v).bed = e.series s v := rfl
  simp only [Score.Ink.lead, he, Parcel.series_zero, Parcel.series_soft, hn] at pf
  constructor
  · intro v x
    have h : (f.coeff s (MI.basis (.soft i)) - e.linear (s.soft i)).1 v x = 0 :=
      sub_eq_zero.mpr ((pf v).1 x)
    rw [h]; exact Price.zero
  · intro v z hz
    have h : (f.coeff s (MI.basis (.soft i)) - e.linear (s.soft i)).2 v z = 0 :=
      sub_eq_zero.mpr ((pf v).2 z hz)
    rw [h]; exact Price.zero

end Credit
end

/-! ## Applications of exact comparison -/

section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {r : Visitor e.toParcel} {s : OrderSheet e.y}
variable {n : e.Index} {i : Fin e.y.steps} {k : Bool} {b : Bid e k}

namespace Crop

theorem unspent (hn : ¬e.Spent i k n) :
    Crop (e.playCast r) (e.playCast r) s (b.add i s) n where
  now _ h := h
  ahead _ h := h
  visits h := h
  guest _ := rfl
  sheet := rfl
  soft j hj := by
    rw [Bid.add_soft, ite_eq_right]
    rintro rfl
    exact hn (.inl hj)
  pen _ lane wing neg hn' := by
    rw [b.same]
    rintro ⟨x,rfl,hx⟩
    rw [hx] at hn'
    exact hn (.inr ⟨x,neg,hn'⟩)
  pass h hh := (hh h).elim
  passAhead h hh := (hh h).elim
  passGuest h hh := (hh h).elim

theorem pit (hn : n ∈ e.leading i k) :
    Crop e.pitCast (e.playCast r) s s n where
  now _ h := h
  ahead := Finset.empty_subset _
  visits _ := rfl
  guest h := by cases h
  sheet := rfl
  soft _ _ := rfl
  pen _ _ _ _ _ := rfl
  pass h hh := (hh h).elim
  passAhead _ _ := Venue.no_ahead hn _
  passGuest _ _ j := by
    rcases Venue.mem_leading.mp hn with rfl | ⟨x,hx⟩
    · exact MI.basis_ne (by simp)
    by_contra h
    obtain ⟨_,hh,_⟩ := e.support_head hx h
    cases hh

theorem trial {x : Part e k} (hx : n ∈ x.heads i) :
    Crop (e.trialCast x.cell) e.pitCast
      (e.sample (x.addr i) (b.item x)) (e.nominal (b.add i s)) n where
  now := Finset.singleton_subset_iff.mpr (Parcel.active_through x.active)
  ahead := Finset.empty_subset _
  visits h := h
  guest h := by cases h
  sheet := rfl
  soft _ h := by
    obtain ⟨_,hh,_⟩ := e.support_head hx h
    cases hh
  pen _ lane wing neg hn := by
    obtain ⟨_,hh,hb⟩ := e.support_head hx hn
    cases hh
    have hc : x.Covers i x.cell (laneBatch e.y lane) :=
      ⟨rfl, by
        generalize laneBatch e.y lane = z at hb ⊢
        rcases z with ⟨_|_, _⟩ <;> exact hb⟩
    exact congrFun (congrFun (b.post s hc) wing) neg
  pass _ hh _ := by
    by_contra h
    obtain ⟨_,hh',_⟩ := e.support_head hx h
    cases hh'
    exact hh (Finset.mem_singleton_self _)
  passAhead h hh := (hh h).elim
  passGuest h hh := (hh h).elim

end Crop

namespace Venue

/-- Like standing but leave next year's pencils out (for leak control). -/
abbrev localize (e : Venue) : Board e.toParcel := .long (e.through e.j) ∅

abbrev localCast (e : Venue) (r : Visitor e.toParcel) : Cast e e.localize := ⟨fun _ => r⟩

theorem localize_plays : e.localize.Plays e.j := ⟨fun _ h => h,Finset.empty_subset _⟩

theorem crop_local (hn : ∀ c coin, n (.ahead c coin) = 0) :
    Crop (e.localCast r) (e.playCast r) s s n where
  now _ h := h
  ahead := Finset.empty_subset _
  visits h := h
  guest _ := rfl
  sheet := rfl
  soft _ _ := rfl
  pen _ _ _ _ _ := rfl
  pass h hh := (hh h).elim
  passAhead _ _ := hn _
  passGuest h hh := (hh h).elim

end Venue

variable [Press] [Chief] [Theory] [Score.Theory] [RawTheory]
variable {l : Lease}

namespace Venue.Campaign

theorem fixed (hs : e.Campaign r l (b.add i s)) (hn : n.size ≤ e.y.depth)
    (h : ¬e.Spent i k n) : b.delta r s i n = 0 :=
  sub_eq_zero.mpr <| (Crop.unspent h).coeff hs.legal (hs.buys hs.legal.board) hn

theorem here (hs : e.Campaign r l s) (hn : n.size ≤ e.y.depth)
    (h : ∀ c coin, n (.ahead c coin) = 0) :
    e.earned r s n = (e.localCast r).coeff s n :=
  (crop_local h).coeff hs.legal (hs.buys hs.legal.board) hn

theorem stays [SpotTheory] [Tuning.Theory] [Rotate.PenTheory] [Rotate.Theory]
    (hs : e.Campaign r l s) (hs' : e.Campaign r l (b.add i s)) (hf : e.Fresh s i.val k)
    (hn : n.size ≤ e.y.depth)
    {v U guard} (h : e.Guard v U guard) (hu : b.Screened v U)
    (hg : guard = false → ∀ c coin, n (.ahead c coin) = 0) :
    Head.Vanishes v U (b.delta r s i n) := by
  cases guard with
  | true =>
    exact hs.legal.same_on (hs.buys hs.legal.board) (hs'.buys hs.legal.board)
      h (.inl rfl) hu hf hn
  | false =>
    have hl : (e.localCast r).Legal l := ⟨hs.ok,localize_plays,hs.lease,fun _ => hs.ready⟩
    rw [Bid.delta, hs'.here hn (hg rfl), hs.here hn (hg rfl)]
    exact hl.same_on (hs.buys hl.board) (hs'.buys hl.board) h (.inr rfl) hu hf hn

variable {d : ℝ}

theorem replace (hs : e.Campaign r l s) (hw : e.Extra s i k d)
    (hn : n ∈ e.leading i k) :
    MapsTo e.y k d (e.earned r s n) (e.pitCast.coeff (e.nominal s) n) := by
  rw [earned,(Crop.pit hn).coeff hs.legal (hs.buys hs.legal.board)
    (MI.mem_cap.mp (leading_subset hn))]
  exact hs.head_value hw hn

theorem isolate [Score.PriceTheory]
    (hs : e.Campaign r l (b.add i s)) (hw : e.Extra (b.add i s) i k d) :
    b.LeadingComparison i d (e.earned r (b.add i s)) where
  soft := by
    have h := hs.replace hw (mem_leading.mpr (.inl rfl))
    refine ⟨h.worth, ?_⟩
    have hi : (e.nominal (b.add i s)).soft i = b.soft := ite_eq_left rfl
    rw [← hi, ← sub_add_sub_cancel _
      (e.pitCast.coeff (e.nominal (b.add i s)) (MI.basis (.soft i)))]
    exact h.error.add (hs.pit_legal.soft hs.nominal_buys rfl i _)
  pen x _ hx := by
    have hn := mem_leading.mpr (.inr ⟨x,hx⟩)
    rw [Bid.isolated, ← (Crop.trial hx).coeff hs.pit_legal hs.nominal_buys
      (MI.mem_cap.mp (leading_subset hn))]
    exact hs.replace hw hn

variable [SpotTheory] [Tuning.Theory] [Rotate.PenTheory] [Rotate.Theory] [Score.PriceTheory]

theorem conclude (hs : e.Campaign r l s) (hf : e.Fresh s i.val k)
    (hd : 52 * e.y.p e.j ≤ d) (hb : b.Funded l i d) :
    Award b r s i d := by
  have hs' := hs.add hd hb
  have hw := extra_add s hb
  apply Bid.Review.award
  exact {
    long := hs.ok.long
    floor := hd
    start := hs.screens (hf.extra _)
    stop := hs'.screens hw
    leading := hs'.isolate hw
    fixed hn h _ := by rw [hs'.fixed hn h]; exact .zero
    stays := hs.stays hs' hf
  }

end Venue.Campaign

end Credit
end

section
namespace Credit

open ZoomCalc Pen

public theorem makeCentsTheory [Request] [Design] [Forecast] [Press] [Chief]
    [Theory] [RawTheory] [Score.Theory] [Score.PriceTheory] [ArcTheory]
    [SpotTheory] [Tuning.Theory] [Stave.Theory] [Rotate.PenTheory] [Rotate.Theory] :
    CentsTheory where
  award := Venue.Campaign.conclude
  pale := fun he hl hb hp => Bid.pale he hl hb hp

end Credit
end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Credit.makeCentsTheory

/-! ## Symmetries under the permit -/

section
namespace Credit

open Crown ZoomCalc Pen Rotate Set

variable [Request] [Design] [Forecast] [Zoom] [Press] [Chief]
variable {e : Venue} {b : Board e.toParcel} {f : Cast e b} {l : Lease}
variable {t : Troupe e b l} {G : (e.agent b l).board.Stack}
variable {s : OrderSheet e.y} {w : ℝ}

namespace Troupe.Permit

variable [Tuning.Theory]

theorem matching_motion [ArcTheory]
    (ht : t.Permit G f) (hs : b.Buys e l w s) (hr : b.Reflects e s)
    {φ v v' q g} (hm : e.Motion φ v v') (hg : f.GuestMatch φ v v' q g) :
    CrownMatch φ univ zone 1 (b.switch q) (fun _ => true) (b.pg g) (e.twist φ g)
      (e.agent b l).D
      t.user (b.plays s) (Parcel.point v)
      t.user (b.plays s) (Parcel.point v') where
  domains := zone_domains _ ExactPrice.one
  years := rfl
  leaflet _ := rfl
  cell i := hm.cell ht.badge.ok ht.badge.board.ok i
  guest h _ _ _ := by
    rw [ht.badge.assigned.pilot, ht.badge.assigned.pilot]
    exact hg.pilot h
  tone _ j _ _ _ := by
    rw [ht.badge.assigned.part]
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    exact hm.tone ht.badge.ok
  coverage := by
    refine ⟨ht.badge.licensed.down, Subset.rfl, ?_⟩
    intro n hn
    change MI.size _ ≤ _
    rwa [size_perm]
  token := b.token _ _
  lambda := (φ.scalar_ofK e.Λ).symm
  bed := hm.bed hs _ _
  pen i _ _ hz := hm.ink hr i hz _ _ _
  guestSeed h := by
    rw [ht.badge.assigned.single, ht.badge.assigned.single]
    exact hg.seed h
  toneSeed _ _ := by
    intro _ _ _ _ _ _ _
    exact (map_zero φ.mat).symm

variable [CrownTheory]

theorem pair [ArcTheory]
    (ht : t.Permit G f) (hs : b.Buys e l w s) (hr : b.Reflects e s)
    {φ v v'} (hm : e.Motion φ v v') :
    f.PairSync s φ v v' := by
  obtain ⟨q,g,hg⟩ := ht.badge.guest_match hm
  refine ⟨q,g,hg.off,?_⟩
  have hy := (ht.matching_motion hs hr hm hg).sync
    ht.badge.licensed ht.badge.booking (ht.use hs)
    ht.badge.licensed ht.badge.booking (ht.use hs)
  simp only [ht.badge.assigned.score, ht.badge.assigned.ink] at hy
  exact hy

theorem spins [ArcTheory] (ht : t.Permit G f) (hs : b.Buys e l w s)
    (hr : b.Reflects e s) : f.Spins s :=
  ⟨fun _ _ _ _ hj => ht.pair hs hr (.jump hj), fun v => ht.pair hs hr (.star v)⟩

theorem dilation (ht : t.Permit G f) (hs : b.Buys e l w s)
    (hr : f.Sun) : f.Dilation s := by
  intro v c hp hc
  have geo : CrownGeometry .ident univ zone c .off (fun _ => true)
      t.user (Parcel.point v) t.user (Parcel.point v) := by
    refine .dilate ht.badge.licensed hp (zone_phase _ hc) ?_ ?_
    · intro h _
      rw [ht.badge.assigned.pilot]
      exact hr.pilot v hp hc h
    · intro _ j _
      rw [ht.badge.assigned.part]
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      subst j
      exact Venue.pilot_match ht.badge.ok (e.symmetry_self v rfl _) (zone_domains _ hc)
  have hy := geo.sync_self ht.badge.licensed ht.badge.booking
    (e.agent b l).allows_zero (ht.use hs)
  rw [ht.badge.assigned.score, ht.badge.assigned.ink, funext Switch.note_off] at hy
  exact hy

end Troupe.Permit
end Credit
end

section
namespace Credit

open ZoomCalc Pen DSL Crown

public theorem makeTheory [Request] [Design] [Forecast] [Press] [Chief]
    [Rotate.CrownTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [RawTheory]
    [ChartTheory] [Stave.Theory] [Crown.Theory] [Performance] [Pay] [HullTheory] [CupTheory]
    [Score.Theory] [Lucid.LucidTheory] [Tuning.Theory] :
    Theory where
  admit := obtain_permit
  spins := fun hf hs hr =>
    let ⟨_,_,ht⟩ := obtain_permit hf
    ht.spins hs hr
  dilation := fun hf hs hr =>
    let ⟨_,_,ht⟩ := obtain_permit hf
    ht.dilation hs hr

end Credit
end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Credit.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
