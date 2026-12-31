module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Pen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade

/-!
# Leading sets for activation

Counting multiindices through a single activation change (`i`, brush or paint).
The soft head and the transaction/solo heads are unambiguous. To isolate them
we exploit the exact settled-bills rule enforced by the solver. In particular,
for the optical move's hot marks, the **two** heads only occur together:
their Tone charges have to cancel. Two markers by themselves wouldn't force
two whole transaction blocks from mere frequency balance; we use *presence*
(inside settlement) too. Thus one copy of each corresponding priced wave,
even in a mixed-era billed term.

Later in the file we prove the localization (and drive) rule
using score symmetry and the Pilot certificates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]

namespace Parcel

variable (p : Parcel)

/-- Charge carrier: the only stamp carrying this badge at given sign. -/
abbrev badgeStamp (u : Keys p.y) (neg : Bool) : Stamp p :=
  .now u.1 (.marker (hot u).batch neg)

private theorem rate_key (u : Keys p.y) (k : Stamp p) :
    k.rate u =
      (if k = p.badgeStamp u false then 1 else 0) -
      (if k = p.badgeStamp u true then 1 else 0) := by
  have at_stamp (neg) : (p.badgeStamp u neg).rate u = sign neg := by
    rw [badgeStamp, Stamp.rate, ite_eq_right (by rintro ⟨⟩)]
    change (batchRate p.y u.1 (hot u).batch neg u) = sign neg
    simp only [batchRate, and_self, ↓reduceIte]
  have hne : p.badgeStamp u false ≠ p.badgeStamp u true := by rintro ⟨⟩
  split_ifs with hf ht ht
  · exact False.elim (hne (hf.symm.trans ht))
  · rw [hf, at_stamp, sub_zero]; rfl
  · rw [ht, at_stamp, zero_sub]; rfl
  rw [sub_self]
  cases k with
  | now c coin =>
    rw [Stamp.rate]
    split
    · rfl
    next hw =>
      rw [batchRate]
      split
      next h =>
        exfalso
        have cash : coin = .marker coin.batch coin.neg := by
          cases coin <;> (first | rfl | cases hw rfl)
        have hm : Stamp.now c coin = p.badgeStamp u coin.neg := by
          rw [badgeStamp, h.1, ← h.2]
          exact congrArg _ cash
        cases neg : coin.neg <;> rw [neg] at hm
        · exact hf hm
        · exact ht hm
      · rfl
  | _ => rfl

theorem charge_key (n : p.Index) (u : Keys p.y) :
    p.charge n u = (n (p.badgeStamp u false) : ℤ) - n (p.badgeStamp u true) := by
  induction n using MI.induction with
  | zero => simp [charge_zero]
  | step n k ih =>
    rw [charge_add, charge_basis, Pi.add_apply, ih, p.rate_key]
    simp only [Pi.add_apply, MI.basis_apply]
    simp only [eq_comm (a := k)]
    split_ifs <;> omega

theorem cancel {n : p.Index} (hc : p.charge n = 0)
    {c : Year.Cell} {a : Addr p.y} (ha : a.task = .heat) :
    n (.now c (.marker a.batch false)) = n (.now c (.marker a.batch true)) := by
  have hu : hot (a.key c) = a := by cases a; cases ha; rfl
  have hk := p.charge_key n (a.key c)
  rw [hc, Pi.zero_apply, badgeStamp, badgeStamp, hu] at hk
  exact_mod_cast sub_eq_zero.mp hk.symm

private theorem both_txn_le {n : p.Index} {c : Year.Cell} {b : Fin (Print.size p.y.menu)}
    (hs : Settled (n ∘ Stamp.now c)) (he : n (.now c (.mark b false)) = n (.now c (.mark b true)))
    {neg : Bool} (h : n (.now c (.mark b neg)) ≠ 0) :
    txnHead (Stamp.now c) b false + txnHead (Stamp.now c) b true ≤ n := by
  have halves (s) : txnHead (Stamp.now c) b s ≤ n := by
    apply hs.txnHead_le (Stamp.now_inj _)
    · cases s <;> cases neg <;> omega
    · cases s
      · exact he.ge
      · exact he.le
  intro k
  rw [Pi.add_apply]
  by_cases hk : k ∈ Set.range (Stamp.now c)
  · obtain ⟨coin, rfl⟩ := hk
    cases hc : coin.neg
    · have he' : txnHead (σ := Stamp p) (Stamp.now c) b true (.now c coin) = 0 := by
        rw [txnHead_stamp (Stamp.now_inj _), ite_eq_right]
        exact fun h' => Bool.false_ne_true (hc.symm.trans h'.2)
      rw [he', add_zero]
      exact halves false _
    · have he' : txnHead (σ := Stamp p) (Stamp.now c) b false (.now c coin) = 0 := by
        rw [txnHead_stamp (Stamp.now_inj _), ite_eq_right]
        exact fun h' => Bool.false_ne_true (h'.2.symm.trans hc)
      rw [he', zero_add]
      exact halves true _
  · rw [txnHead_off _ _ _ hk, zero_add]
    exact halves true _

/-! ## Heads of an address -/

variable (c : Year.Cell) (a : Addr p.y)

/-- Degrees selected by the leading response rule. For a hot transaction,
the *single* head containing both signs; otherwise, one head per sign. -/
def heads : Finset p.Index :=
  if a.task = .heat then {p.degree c a false + p.degree c a true}
  else {p.degree c a false, p.degree c a true}

theorem mem_heads {n} : n ∈ p.heads c a ↔
    if a.task = .heat then n = p.degree c a false + p.degree c a true
    else ∃ neg, n = p.degree c a neg := by
  unfold heads
  split <;> simp

theorem sum_heads {M : Type} [AddCommMonoid M] (f : p.Index → M) :
    ∑ n ∈ p.heads c a, f n = p.select c a f := by
  simp only [heads, select]
  split
  · exact Finset.sum_singleton ..
  · rw [Finset.sum_insert, Finset.sum_singleton]
    rw [Finset.mem_singleton, degree, degree, billHead_eq_iff (Stamp.now_inj _)]
    exact fun h => Bool.false_ne_true h.2

variable {c a}

private theorem some_bill {n : p.Index} (hs : Settled (n ∘ Stamp.now c))
    {b : Batch p.y} {neg}
    (h : n (.now c (.marker b neg)) ≠ 0) :
    ∃ s, billHead (Stamp.now c) b s ≤ n := by
  rcases b with ⟨_ | _, b⟩
  · exact hs.some_txnHead_le (Stamp.now_inj _) h
  · exact ⟨neg, hs.soloHead_le (Stamp.now_inj _) h⟩

theorem extract {n : p.Index} (hc : p.charge n = 0) (hs : Settled (n ∘ Stamp.now c))
    {neg} (h : n (.now c (.marker a.batch neg)) ≠ 0) :
    ∃ m ∈ p.heads c a, m ≤ n := by
  by_cases ha : a.task = .heat
  · refine ⟨_, (p.mem_heads ..).mpr ((ite_eq_left ha).mpr rfl), ?_⟩
    have he := p.cancel (c := c) hc ha
    cases a
    cases ha
    exact p.both_txn_le hs he h
  · obtain ⟨s,hs⟩ := p.some_bill hs h
    refine ⟨_, (p.mem_heads ..).mpr ?_, hs⟩
    rw [ite_eq_right ha]
    exact ⟨s,rfl⟩

theorem marker_degree (c a neg) :
    p.degree c a neg (.now c (.marker a.batch neg)) = 1 := by
  rw [degree, billHead_marker (Stamp.now_inj _), ite_eq_left ⟨rfl,rfl⟩]

theorem marker_of_head {n} (h : n ∈ p.heads c a) :
    ∃ neg, n (.now c (.marker a.batch neg)) ≠ 0 := by
  rw [mem_heads] at h
  split at h
  · subst n
    refine ⟨false, ?_⟩
    rw [Pi.add_apply, marker_degree]
    omega
  · obtain ⟨s,rfl⟩ := h
    refine ⟨s, ?_⟩
    rw [marker_degree]; exact one_ne_zero

private theorem support_bill {b : Batch p.y} {neg k}
    (h : billHead (σ := Stamp p) (Stamp.now c) b neg k ≠ 0) :
    ∃ coin, k = Stamp.now c coin ∧ coin.batch = b := by
  by_cases hk : k ∈ Set.range (Stamp.now c)
  · obtain ⟨coin, rfl⟩ := hk
    refine ⟨coin, rfl, ?_⟩
    by_contra ne
    apply h
    rcases b with ⟨_ | _, b⟩
    · rw [billHead, txnHead_stamp (Stamp.now_inj _), ite_eq_right fun h' => ne h'.1]
    · rw [billHead, soloHead_stamp (Stamp.now_inj _), ite_eq_right fun h' => ne h'.1]
  · exfalso; apply h
    rcases b with ⟨_ | _, b⟩
    · exact txnHead_off _ _ _ hk
    · exact soloHead_off _ _ _ hk

theorem support_head {n} (h : n ∈ p.heads c a) {k} (hk : n k ≠ 0) :
    ∃ coin, k = Stamp.now c coin ∧ coin.batch = a.batch := by
  rw [mem_heads] at h
  split at h
  · subst n
    by_cases hz : p.degree c a false k = 0
    · rw [Pi.add_apply, hz, zero_add] at hk
      exact p.support_bill hk
    · exact p.support_bill hz
  · obtain ⟨s,rfl⟩ := h
    exact p.support_bill hk

theorem size_head {n} (h : n ∈ p.heads c a) : MI.size n ≤ 50 := by
  rw [mem_heads] at h
  split at h
  · subst n
    rw [MI.size_add]; exact Nat.add_le_add (p.size_degree_le ..) (p.size_degree_le ..)
  · obtain ⟨s,rfl⟩ := h
    exact (p.size_degree_le ..).trans (by decide)

end Parcel

/-! ## Leading set -/

omit [Zoom] in
theorem fifty_le (y : Year) : 50 ≤ y.depth := by yearprice []

variable {e : Venue} {i : Fin e.y.steps} {k : Bool}

abbrev Part.marker (x : Part e k) (i : Fin e.y.steps) (neg : Bool) : Stamp e.toParcel :=
  .now x.cell (.marker (x.batch i) neg)

abbrev Part.heads (x : Part e k) (i : Fin e.y.steps) : Finset e.Index :=
  e.heads x.cell (x.addr i)

namespace Venue

variable (e i k)

/-- Change uses a stamp whose inputs may have changed. -/
def Spent (n : e.Index) : Prop :=
  n (.soft i) ≠ 0 ∨ ∃ (x : Part e k) (neg : Bool), n (x.marker i neg) ≠ 0

/-- Leading set of the change. Includes the soft head also on the brush
move, simply getting zero there. -/
def leading : Finset e.Index :=
  insert (MI.basis (.soft i)) (Finset.univ.biUnion fun x : Part e k => x.heads i)

variable {e i k}

theorem mem_leading {n} :
    n ∈ e.leading i k ↔ n = MI.basis (.soft i) ∨ ∃ x : Part e k, n ∈ x.heads i := by
  simp [leading]

private theorem disjoint {x y : Part e k} {n} (hx : n ∈ x.heads i)
    (hy : n ∈ y.heads i) : x = y := by
  obtain ⟨neg, hn⟩ := e.marker_of_head hx
  obtain ⟨coin, he, hb⟩ := e.support_head hy hn
  obtain ⟨hc, rfl⟩ := Stamp.now.inj he
  have hm (b : Batch e.y) : (Coin.marker b neg).batch = b := by
    rcases b with ⟨_ | _, i⟩ <;> rfl
  rw [hm] at hb
  exact Part.Covers.unique (i := i) ⟨rfl,rfl⟩ ⟨hc,hb⟩

private theorem not_soft {x : Part e k} : MI.basis (.soft i) ∉ x.heads i := by
  intro h
  obtain ⟨coin, he, _⟩ := e.support_head h
    (k := .soft i) (by rw [MI.basis_self]; exact one_ne_zero)
  cases he

theorem sum_leading (e : Venue) (i : Fin e.y.steps) (k : Bool)
    {M : Type} [AddCommMonoid M] (f : e.Index → M) :
    ∑ n ∈ e.leading i k, f n =
    (∑ x : Part e k, e.select x.cell (x.addr i) f) + f (MI.basis (.soft i)) := by
  rw [leading, Finset.sum_insert, Finset.sum_biUnion, add_comm]
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => e.sum_heads ..
  · exact fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ hx hy => h (disjoint hx hy)
  · rintro h
    obtain ⟨_,_,hh⟩ := Finset.mem_biUnion.mp h
    exact not_soft hh

theorem size_leading {n} (hn : n ∈ e.leading i k) : MI.size n ≤ 50 := by
  rcases mem_leading.mp hn with rfl | ⟨x,hx⟩
  · rw [MI.size_basis]; decide
  · exact e.size_head hx

theorem leading_subset : e.leading i k ⊆ MI.cap e.y.depth := fun _ hn =>
  MI.mem_cap.mpr ((size_leading hn).trans (fifty_le e.y))

theorem spent_leading {n} (hn : n ∈ e.leading i k) : e.Spent i k n := by
  rcases mem_leading.mp hn with rfl | ⟨x,hx⟩
  · left; rw [MI.basis_self]; exact one_ne_zero
  · exact .inr ⟨x,e.marker_of_head hx⟩

theorem no_ahead {n} (hn : n ∈ e.leading i k) (c coin) : n (.ahead c coin) = 0 := by
  rcases mem_leading.mp hn with rfl | ⟨x,hx⟩
  · exact MI.basis_ne (by rintro ⟨⟩)
  · by_contra h
    obtain ⟨_,he,_⟩ := e.support_head hx h
    cases he

/-- Classification through spent bills, in particular also mixed bills
potentially using the guest and/or next-year stamps. -/
theorem contains_leading {n} (hn : e.Spent i k n) (hc : e.charge n = 0)
    (hs : ∀ c ∈ e.active e.j, Settled (n ∘ Stamp.now c)) :
    ∃ m ∈ e.leading i k, m ≤ n := by
  rcases hn with h | ⟨x,neg,h⟩
  · exact ⟨_, mem_leading.mpr (.inl rfl), MI.basis_le_iff.mpr (Nat.pos_of_ne_zero h)⟩
  · obtain ⟨m,hm,hle⟩ := e.extract hc (hs _ x.active) h
    exact ⟨m, mem_leading.mpr (.inr ⟨x,hm⟩), hle⟩

end Venue

/-! ## Asking prices

We use a single asking price list on all bills.

* Waves here pay actual fare; in particular, transaction waves pay the
  full unit of their layer.
* Every next-year stamp pays at least the cheapest wave of that year.
* This-change markers here and the soft stamp for this change pay their
  exact posted wages (on a brush move the soft stamp is blank).
* Everything else, at least the minimum.
-/

namespace Venue

variable (e i k) (d : ℝ)

open Classical in
def piece (c : Year.Cell) (b : Batch e.y) : ℝ :=
  if h : ∃ x : Part e k, x.Covers i c b
  then wage e.y e.j d h.choose.2
  else minimum e.y

def stipends : Stamp e.toParcel → ℝ
  | .now c coin =>
    if coin.Wave then e.y.batchFare c coin.batch
    else e.piece i k d c coin.batch
  | .ahead .. => e.z.cheap 0
  | .soft j => if j = i then (if k then d else softWage e.y d)
    else minimum e.y
  | .guest .. => minimum e.y

theorem stipends_wave (c coin) (h : coin.Wave = true) :
    e.stipends i k d (.now c coin) = e.y.batchFare c coin.batch := by
  rw [stipends, ite_eq_left h]

theorem stipends_marker (c b neg) :
    e.stipends i k d (.now c (.marker b neg)) = e.piece i k d c b := by
  rcases b with ⟨_ | _, b⟩ <;> rfl

variable {e i k}

theorem piece_cover {c b} {x : Part e k} (h : x.Covers i c b) :
    e.piece i k d c b = wage e.y e.j d x.2 := by
  have h' : ∃ x : Part e k, x.Covers i c b := ⟨_, h⟩
  rw [piece, dite_eq_left h', h'.choose_spec.unique h]

theorem piece_other {c b} (h : ¬∃ x : Part e k, x.Covers i c b) :
    e.piece i k d c b = minimum e.y := by
  rw [piece, dite_eq_right h]

/-! ## Gross head values -/

private theorem gross (i : Fin e.y.steps) (x : Part e k) (neg : Bool) :
    MI.weight (e.stipends i k d) (e.degree x.cell (x.addr i) neg) =
    (if x.2.val.solo then 2 else 24) * e.y.fare e.j false x.2.val.solo +
      wage e.y e.j d x.2 := by
  rw [Parcel.degree, weight_bill _ _ _ _ (e.y.batchFare x.cell (x.batch i)),
    stipends_marker, piece_cover _ (x := x) ⟨rfl,rfl⟩]
  · rw [Year.batchFare, x.rank, (x.addr i).not_muted]
    rfl
  intro coin hw hc
  rw [stipends_wave _ _ _ _ _ _ hw, hc]

private def penalty (y : Year) (k : Bool) : ℝ :=
  if k then y.x * c 157 else y.x * c 166

omit [Zoom] in
private theorem gross_calc (y : Year) (j : Year.Rank) (t : Task) :
    (if t.solo then 2 else 24) * y.fare j false t.solo + wage y j d t =
    (if t = .heat then d/2 else d) - penalty y t.brush := by
  have cancel (x y z : ℝ) : x + (y - x - z) = y - z := by
    rw [← add_sub_assoc, add_sub_cancel ..]
  cases t <;> exact cancel _ _ _

private theorem gross' (i : Fin e.y.steps) (x : Part e k) (neg : Bool) :
    MI.weight (e.stipends i k d) (e.degree x.cell (x.addr i) neg) =
    (if x.2.val = .heat then d/2 else d) - penalty e.y k := by
  rw [gross, gross_calc, x.2.property]

private theorem gross_bound {n} (hn : n ∈ e.leading i k) :
    d - 2 * penalty e.y k ≤ MI.weight (e.stipends i k d) n := by
  have hp : 0 ≤ penalty e.y k := by
    unfold penalty
    split <;> exact mul_nonneg e.y.pos.le (Nat.cast_nonneg _)
  have h1 : d - 2 * penalty e.y k ≤ d - penalty e.y k :=
    sub_le_sub_left (le_mul_of_one_le_left hp one_le_two) _
  rcases mem_leading.mp hn with rfl | ⟨x,hx⟩
  · rw [MI.weight_basis, stipends, ite_eq_left rfl]
    cases k
    · exact h1
    · exact h1.trans (sub_le_self _ hp)
  have he := (e.mem_heads ..).mp hx
  split at he
  next hh =>
    have hh : x.2.val = .heat := hh
    subst n
    rw [MI.weight_add, gross', gross', ite_eq_left hh, sub_add_sub_comm, add_halves, ← two_mul]
  next hh =>
    obtain ⟨neg,rfl⟩ := he
    have hh : x.2.val ≠ .heat := hh
    rw [gross', ite_eq_right hh]
    exact h1

/-! ## Short and long tax losses -/

variable (e i k)

/-- After tax, for an arbitrary tax rate. -/
abbrev proceedsAt (tax : ℝ) (n : e.Index) :=
  MI.weight (e.stipends i k d) n - MI.size n * tax

abbrev here := e.proceedsAt i k d (e.y.x * c 155.1)

abbrev there := e.proceedsAt i k d (e.z.x * c 191.1)

variable {e i k}

private theorem net_bound {n} (hn : n ∈ e.leading i k)
    {tax : ℝ} (ht : 0 ≤ tax) :
    d - 2 * penalty e.y k - 50 * tax ≤ e.proceedsAt i k d tax n :=
  sub_le_sub (gross_bound d hn)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size_leading hn) ht)

/-- Leading payment with short tax, at full step price less
an activation wage allowance. -/
theorem here_leading {n} (hn : n ∈ e.leading i k) :
    (if k then d - e.y.x * c 159 else d - e.y.x * c 168) ≤ e.here i k d n := by
  apply le_trans _ (net_bound d hn (mul_nonneg e.y.pos.le (Nat.cast_nonneg _)))
  unfold penalty
  split <;> yearprice []

theorem there_leading {n} (hn : n ∈ e.leading i k) (hl : e.mileage.Long) :
    d - minimum e.y / 8 ≤ e.there i k d n := by
  apply le_trans _ (net_bound d hn (mul_nonneg e.z.pos.le (Nat.cast_nonneg _)))
  have hx : e.z.x = e.y.f := hl.2
  rw [hx]
  unfold penalty
  split <;> yearprice []

theorem there_add (e : Venue) (i k d) (m n : e.Index) :
    e.there i k d (m+n) = e.there i k d m + e.there i k d n := by
  unfold there proceedsAt
  rw [MI.weight_add, MI.size_add, Nat.cast_add, add_mul, add_sub_add_comm]

theorem minimum_le_future (hl : e.mileage.Long) :
    minimum e.y ≤ e.z.cheap 0 := by
  have hx : e.z.x = e.y.f := hl.2
  have hv : e.y.menu.v 222 ≤ e.z.menu.v 222 := hl.1.le _
  unfold minimum
  rw [← hx]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) e.z.pos.le).trans
    (by yearprice [])

variable {d}

omit [Zoom] in
private theorem minimum_batchFare (y : Year) (c : Year.Cell) (b : Batch y) :
    minimum y ≤ y.batchFare c b := by
  unfold Year.batchFare Year.fare
  split
  · split <;> yearprice []
  · yearprice []

theorem minimum_stipends (hl : e.mileage.Long) (hd : 52 * e.y.p e.j ≤ d) (s) :
    minimum e.y ≤ e.stipends i k d s := by
  cases s with
  | now =>
    rw [stipends]
    split
    · exact minimum_batchFare ..
    rw [piece]
    split
    · exact minimum_wage hd _
    · exact le_rfl
  | ahead => exact minimum_le_future hl
  | soft j =>
    rw [stipends]
    split
    · have hm := minimum_softWage hd
      split
      · exact hm.trans (sub_le_self _ (mul_nonneg e.y.pos.le (Nat.cast_nonneg _)))
      · exact hm
    · exact le_rfl
  | guest => exact le_rfl

variable (hl : e.mileage.Long) (hd : 52 * e.y.p e.j ≤ d)
include hl

private theorem tax_le : e.z.x * c 191.1 ≤ minimum e.y / 8 := by
  rw [show e.z.x = e.y.f from hl.2]
  yearprice []

include hd

private theorem there_stamp (s) :
    minimum e.y - minimum e.y / 8 ≤ e.there i k d (MI.basis s) := by
  unfold there proceedsAt
  rw [MI.weight_basis, MI.size_basis, Nat.cast_one, one_mul]
  exact sub_le_sub (minimum_stipends hl hd s) (tax_le hl)

theorem there_nonneg (n) : 0 ≤ e.there i k d n := by
  induction n using MI.induction with
  | zero => simp [there, proceedsAt]
  | step n s ih =>
    rw [there_add]
    refine add_nonneg ih (le_trans ?_ (there_stamp hl hd s))
    exact sub_nonneg.mpr (div_le_self (mul_nonneg e.y.f_pos.le (Nat.cast_nonneg _)) (by norm_num))

theorem there_mono : Monotone (e.there i k d) := by
  intro m n h
  obtain ⟨delta,rfl⟩ := exists_add_of_le h
  rw [there_add]
  exact le_add_of_nonneg_right (there_nonneg hl hd delta)

/-- With extra stamp over a leading bill, even the full long tax
leaves payment at the higher order. -/
theorem there_extra {m n} (hm : m ∈ e.leading i k) (hn : m < n) :
    d + e.y.f * e.y.menu.v 221 ≤ e.there i k d n := by
  obtain ⟨delta,rfl⟩ := exists_add_of_le hn.le
  have ne : delta ≠ 0 := by
    rintro rfl; rw [add_zero] at hn; exact lt_irrefl _ hn
  obtain ⟨s,hs⟩ := MI.exists_basis_le ne
  rw [there_add]
  apply le_trans _ (add_le_add (there_leading d hm hl)
    ((there_stamp hl hd s).trans (there_mono hl hd hs)))
  yearprice []

/-- With ahead stamp, the extra pays at least half the cheapest
next-year fare after losses. -/
theorem there_ahead {m n} (hm : m ∈ e.leading i k) (hn : m ≤ n)
    {c coin} (ha : n (.ahead c coin) ≠ 0) :
    d + e.z.cheap 0 / 2 ≤ e.there i k d n := by
  obtain ⟨delta,rfl⟩ := exists_add_of_le hn
  rw [Pi.add_apply, no_ahead hm, zero_add] at ha
  have hb := MI.basis_le_iff.mpr (Nat.pos_of_ne_zero ha)
  have hw : e.z.cheap 0 - minimum e.y / 8 ≤ e.there i k d delta := by
    apply le_trans _ (there_mono hl hd hb)
    unfold there proceedsAt
    rw [MI.weight_basis, MI.size_basis, Nat.cast_one, one_mul, stipends]
    exact sub_le_sub le_rfl (tax_le hl)
  rw [there_add]
  apply le_trans _ (add_le_add (there_leading d hm hl) hw)
  yearprice [minimum_le_future hl]

/-- Overfilling this-change wages, suitable for the starting play since
the stamps are still blank there. Gives higher-order payment even with
no extra stamp. -/
theorem there_blank {m n} (hm : m ∈ e.leading i k) (hn : m ≤ n) :
    d + e.y.f * e.y.menu.v 221 ≤ e.there i k (d + minimum e.y) n := by
  have hd' : 52 * e.y.p e.j ≤ d + minimum e.y :=
    hd.trans (le_add_of_nonneg_right (mul_nonneg e.y.f_pos.le (Nat.cast_nonneg _)))
  apply le_trans _ (there_mono hl hd' hn)
  apply le_trans _ (there_leading _ hm hl)
  yearprice []

end Venue
end Credit
end

/-! ## Assembling an award

Put the estimates together here, factoring out the local entry points
that will use the mechanics of the actual era plays.
-/

section
namespace Credit

open ZoomCalc Pen Head

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {i : Fin e.y.steps} {k : Bool} {d : ℝ}

/-- Contraction to leading orders. -/
structure MapsTo (y : Year) (k : Bool) (d : ℝ) (actual nominal : Head) : Prop where
  worth : Worth (wageFloor y d k) actual
  error : Worth (d + y.x * c 174) (actual - nominal)

namespace MapsTo

variable {y : Year} {a b c d' : Head}

theorem zero : MapsTo y k d 0 0 :=
  ⟨Worth.zero, by rw [sub_self]; exact Worth.zero⟩

theorem add (h : MapsTo y k d a b) (h' : MapsTo y k d c d') :
    MapsTo y k d (a+c) (b+d') where
  worth := h.worth.add h'.worth
  error := by rw [add_sub_add_comm]; exact h.error.add h'.error

theorem sum {ι : Type} {t : Finset ι} {f g : ι → Head}
    (h : ∀ i ∈ t, MapsTo y k d (f i) (g i)) :
    MapsTo y k d (∑ i ∈ t, f i) (∑ i ∈ t, g i) where
  worth := Worth.sum fun i hi => (h i hi).worth
  error := by
    rw [← Finset.sum_sub_distrib]
    exact Worth.sum fun i hi => (h i hi).error

end MapsTo

omit [Request] [Design] [Forecast] in
private theorem vanishWorth {r : Head} (h : ∀ v, Vanishes v Set.univ r)
    {w : ℝ} : Worth w r :=
  ⟨fun v x => (h v).on.fst x trivial, fun v z => (h v).on.snd z trivial⟩

namespace Venue

/-- Local certificates through depth for one play at a step.
At any nonzero coefficient on the zone, all pens settle and Tone
charge is neutral. -/
structure Screens (e : Venue) (i : Fin e.y.steps) (k : Bool) (d : ℝ)
    (f : e.Index → Head) : Prop where
  force {n} : MI.size n ≤ e.y.depth →
    (e.charge n = 0 ∧ ∀ c ∈ e.active e.j, Settled (n ∘ Stamp.now c)) ∨
      ∀ v, Vanishes v Set.univ (f n)
  price {n} : MI.size n ≤ e.y.depth → n ≠ 0 →
    Worth (e.there i k d n) (f n)

theorem Spent.ne_zero {n} (h : e.Spent i k n) : n ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨x,s,h⟩ <;> exact h rfl

theorem Screens.worth {f n} (h : e.Screens i k d f)
    (hn : MI.size n ≤ e.y.depth) (hs : e.Spent i k n) {w : ℝ}
    (hw : ∀ m ∈ e.leading i k, m ≤ n → w ≤ e.there i k d n) : Worth w (f n) := by
  rcases h.force hn with ⟨hc,hb⟩ | h0
  · obtain ⟨m,hm,hle⟩ := contains_leading hs hc hb
    exact (h.price hn hs.ne_zero).mono (hw m hm hle)
  · exact vanishWorth h0

end Venue

variable [Press] [Chief]

namespace Bid

/-- Isolated nominal response at the particular degree (ignores the
step index outside the address). -/
abbrev isolated (b : Bid e k) (i : Fin e.y.steps) (x : Part e k) (n : e.Index) : Head :=
  (e.trialCast x.cell).coeff (e.sample (x.addr i) (b.item x)) n

/-- Nominal comparison for just the leading degrees. -/
structure LeadingComparison (b : Bid e k) (i : Fin e.y.steps) (d : ℝ) (f : e.Index → Head) :
    Prop where
  soft : MapsTo e.y k d (f (MI.basis (.soft i))) (e.linear b.soft)
  pen (x : Part e k) {n} : n ∈ x.heads i → MapsTo e.y k d (f n) (b.isolated i x n)

theorem LeadingComparison.total {b : Bid e k} {f} (h : b.LeadingComparison i d f) :
    MapsTo e.y k d (proceeds e i k f) (b.reward i) := by
  rw [proceeds, reward, Fintype.sum_prod_type]
  refine MapsTo.add (MapsTo.sum fun w _ => ?_) h.soft
  rw [Venue.wingHead]
  refine MapsTo.sum fun t _ => ?_
  rw [Venue.item, ← Parcel.sum_heads, ← Parcel.sum_heads]
  exact MapsTo.sum fun n hn => h.pen (w,t) hn

end Bid

abbrev Venue.earned (e : Venue) (r : Visitor e.toParcel) (s : OrderSheet e.y) :=
  (e.playCast r).coeff s

namespace Bid

variable (b : Bid e k) (r : Visitor e.toParcel) (s : OrderSheet e.y)

abbrev delta (i : Fin e.y.steps) (n : e.Index) : Head :=
  e.earned r (b.add i s) n - e.earned r s n

theorem change_sum (i : Fin e.y.steps) :
    b.change r s i = ∑ n ∈ MI.cap e.y.depth, b.delta r s i n :=
  by simp only [delta, Finset.sum_sub_distrib]; rfl

structure Review (i : Fin e.y.steps) (d : ℝ) : Prop where
  long : e.mileage.Long
  floor : 52 * e.y.p e.j ≤ d
  start : e.Screens i k (d + minimum e.y) (e.earned r s)
  stop : e.Screens i k d (e.earned r (b.add i s))
  leading : b.LeadingComparison i d (e.earned r (b.add i s))
  fixed {n} : MI.size n ≤ e.y.depth → ¬e.Spent i k n →
    ∀ v, Vanishes v Set.univ (b.delta r s i n)
  stays {n} : MI.size n ≤ e.y.depth →
    ∀ {v U guard}, e.Guard v U guard → b.Screened v U →
    (guard = false → ∀ c coin, n (.ahead c coin) = 0) →
    Vanishes v U (b.delta r s i n)

namespace Review

open Venue
variable {b r s}
variable (h : b.Review r s i d)
include h

theorem blank {n} (hn : MI.size n ≤ e.y.depth) (hs : e.Spent i k n) :
    Worth (d + e.y.f * e.y.menu.v 221) (e.earned r s n) :=
  h.start.worth hn hs fun _ => there_blank h.long h.floor

theorem tail {n} (hn : MI.size n ≤ e.y.depth) (h' : n ∉ e.leading i k) :
    Worth (d + e.y.f * e.y.menu.v 221) (b.delta r s i n) := by
  by_cases hs : e.Spent i k n
  · refine Worth.sub (h.stop.worth hn hs fun m hm hle => ?_) (h.blank hn hs)
    exact there_extra h.long h.floor hm
      (lt_of_le_of_ne hle (fun he => h' (he ▸ hm)))
  · exact vanishWorth (h.fixed hn hs)

theorem residual :
    Worth (d + e.y.f * e.y.menu.v 221)
      (b.change r s i - proceeds e i k (e.earned r (b.add i s))) := by
  rw [change_sum, proceeds, ← sum_leading,
    ← Finset.sum_sdiff (leading_subset (e := e) (i := i) (k := k)),
    add_sub_assoc, ← Finset.sum_sub_distrib]
  refine Worth.add (Worth.sum fun n hn => ?_) (Worth.sum fun n hn => ?_)
  · obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hn
    exact h.tail (MI.mem_cap.mp h1) h2
  · rw [delta, sub_right_comm, sub_self]
    exact Worth.zero.sub (h.blank (MI.mem_cap.mp (leading_subset hn)) (spent_leading hn))

theorem high {n} (hn : MI.size n ≤ e.y.depth) {c coin} (ha : n (.ahead c coin) ≠ 0) :
    Worth (d + e.z.cheap 0 / 2) (b.delta r s i n) := by
  by_cases hs : e.Spent i k n
  · refine Worth.sub (h.stop.worth hn hs fun _ hm hle => there_ahead h.long h.floor hm hle ha)
      (h.start.worth hn hs fun _ hm hle => ?_)
    have hd : d ≤ d + minimum e.y :=
      le_add_of_nonneg_right (mul_nonneg e.y.f_pos.le (Nat.cast_nonneg _))
    exact (add_le_add_left hd _).trans (there_ahead h.long (h.floor.trans hd) hm hle ha)
  · exact vanishWorth (h.fixed hn hs)

theorem award : Award b r s i d where
  change := by
    have hw := h.leading.total.worth
    have hres := (h.residual.mono (by unfold wageFloor; split <;> yearprice [])).add hw
    rwa [sub_add_cancel] at hres
  main := by
    have hm := h.leading.total.error
    have hres := (h.residual.mono (by yearprice [])).add hm
    rwa [sub_add_sub_cancel] at hres
  residual := h.residual
  leak hg hs := by
    rw [change_sum]
    refine WorthOn.sum fun n hn => ?_
    rw [MI.mem_cap] at hn
    by_cases ha : ∀ c coin, n (.ahead c coin) = 0
    · exact (h.stays hn hg hs (fun _ => ha)).on
    · push Not at ha
      obtain ⟨_,_,ha⟩ := ha
      exact (h.high hn ha).on
  stay hg hs := by
    rw [change_sum]
    exact Vanishes.sum fun _ hn => h.stays (MI.mem_cap.mp hn) hg hs (by rintro ⟨⟩)

end Review
end Bid
end Credit
end

/-! ## Charging the steps

The era-long tariff actually yields the through-prices needed above.
An extracted head only uses stamps of the current year. On such degrees
we'll crop exactly to a short-meter solver; we thus check our inputs pay
the short tariff on *all* kept fields. -/

section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {l : Lease} {r : Visitor e.toParcel}
variable {s : OrderSheet e.y} {i : Fin e.y.steps} {k : Bool} {d : ℝ} {b : Bid e k}

namespace Venue

open Pen.Print

/-- Adequate payment through every marker we claim as fresh.
Also holds at arbitrarily large `d` before those markers are used. -/
structure Extra (e : Venue) (s : OrderSheet e.y) (i : Fin e.y.steps) (k : Bool)
    (d : ℝ) : Prop where
  soft (v x) : Price (if k then d else softWage e.y d) (s.soft i v x)
  part (p : Part e k) (lane) : laneBatch e.y lane = p.batch i → ∀ wing neg v X z,
    Price (wage e.y e.j d p.2) (channel (s.ink p.cell) lane wing neg v X z)

theorem Fresh.blank (h : e.Fresh s i.val k) (p : Part e k) {lane}
    (hl : laneBatch e.y lane = p.batch i) :
    channel (s.ink p.cell) lane = 0 :=
  h.ink _ p.active (p.addr i) (.inr ⟨rfl,p.2.property.le⟩) lane hl

theorem Fresh.extra (h : e.Fresh s i.val k) (d : ℝ) : e.Extra s i k d where
  soft _ _ := by rw [h.soft _ le_rfl]; exact .zero
  part p lane hl _ _ _ _ _ := by rw [h.blank p hl]; exact .zero

theorem extra_add (s : OrderSheet e.y) (h : b.Funded l i d) :
    e.Extra (b.add i s) i k d where
  soft v x := by
    rw [Bid.add_soft, ite_eq_left rfl]
    split
    · rename_i hk; rw [h.brush hk]; exact .zero
    · exact h.soft.price v x
  part p lane hl wing neg v X z := by
    rw [b.post s (x := p) (show p.Covers .. from ⟨rfl,hl⟩)]
    exact ((h.item p).ink lane wing neg).price v X z

theorem Extra.price (h : e.Extra s i k d) (hs : e.Paying l s)
    (c : Year.Cell) (hc : c ∈ e.through e.j) (lane wing neg v X z) :
    Price (e.piece i k d c (laneBatch e.y lane))
      (channel (s.ink c) lane wing neg v X z) := by
  by_cases hp : ∃ p : Part e k, p.Covers i c (laneBatch e.y lane)
  · obtain ⟨p,hp⟩ := hp
    rw [piece_cover d hp, hp.1]
    exact h.part p lane hp.2 wing neg v X z
  · rw [piece_other d hp]
    exact (hs.ink c hc lane wing neg).price v X z

omit [Zoom] in
theorem cheap_zero (y : Year) (j : Year.Rank) : y.cheap 0 ≤ y.cheap j := by
  unfold Year.cheap Year.p
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _))
    (mul_nonneg y.f_pos.le (Nat.cast_nonneg _))

theorem Extra.allowance (h : e.Extra s i k d) (hs : e.Paying l s)
    {q : Board e.toParcel} (hq : q.Plays e.j) :
    q.Allowance s (e.stipends i k d) where
  guest _ := le_rfl
  soft j v x := by
    rw [stipends]
    split
    · subst j; exact h.soft v x
    · exact (hs.soft j).price v x
  pen leaf v X := by
    rcases leaf with ⟨_ | _,c,hc⟩
    · cases q
      · change Counter.Wage e.z c 0 (e.stipends i k d ∘ Stamp.ahead c)
        exact ⟨fun _ _ => (cheap_zero _ _).trans (Counter.fare_ge ..),
          fun _ _ _ _ => .zero⟩
      · exact (Finset.notMem_empty c hc).elim
    · change Counter.Wage e.y c (s.ink c v X) (e.stipends i k d ∘ Stamp.now c)
      constructor
      · exact fun coin hw => (stipends_wave _ _ _ _ _ coin hw).le
      · intro lane wing neg z
        erw [Function.comp_apply, stipends_marker]
        exact h.price hs c (hq.now hc) lane wing neg v X z

end Venue

variable [Press] [Chief] [Theory] {n : e.Index}

namespace Cast.Legal

variable {q : Board e.toParcel} {f : Cast e q} {m : ℝ}
    {w : Stamp e.toParcel → ℝ}

theorem worth (hf : f.Legal l) (hs : q.Buys e l m s) (hw : q.Allowance s w)
    (hn : n.size ≤ e.y.depth) (h0 : n ≠ 0) :
    Head.Worth ((q.meter l).wt w n) (f.coeff s n) := by
  obtain ⟨_,_,ht⟩ := hf.admit
  have H (v) := ht.rated.cost (ht.use hs) (ht.badge.bill hw (Parcel.point v)) hn h0
  simp only [ht.badge.assigned.score, ht.badge.assigned.ink] at H
  exact ⟨fun v x => (H v).e isLowerSet_univ (0,x), fun v z hz =>
    (H v).ham isLowerSet_univ (0,z) hz⟩

theorem change_cost (hf : f.Legal l) {s'}
    (hs : q.Buys e l m s) (hs' : q.Buys e l m s')
    (hw : q.Allowance s w) (hw' : q.Allowance s' w)
    (hc : ∀ z, (e.agent q l).Close (q.plays s) (q.plays s') z (e.agent q l).D w d)
    (hn : n.size ≤ e.y.depth) (h0 : n ≠ 0) :
    Head.Worth ((q.meter l).wt w n + d) (f.coeff s n - f.coeff s' n) := by
  obtain ⟨_,_,ht⟩ := hf.admit
  have H (v) := ht.rated.delta (ht.use hs) (ht.use hs')
    (ht.badge.bill hw _) (ht.badge.bill hw' _) (hc (Parcel.point v)) hn h0
  simp only [ht.badge.assigned.score, ht.badge.assigned.ink] at H
  exact ⟨fun v x => (H v).e isLowerSet_univ (0,x), fun v z hz =>
    (H v).ham isLowerSet_univ (0,z) hz⟩

theorem silence (hf : f.Legal l) (hs : q.Buys e l m s) (hn : n.size ≤ e.y.depth)
    (h : ¬(e.charge n = 0 ∧ ∀ i, Settled (q.wallet i n))) (v) :
    Head.Vanishes v Set.univ (f.coeff s n) := by
  obtain ⟨_,_,ht⟩ := hf.admit
  by_cases hc : e.charge n = 0
  · obtain ⟨i,hi⟩ := not_forall.mp fun h' => h ⟨hc,h'⟩
    have H := ht.settles hs
    have h₁ := not_not.mp fun h' =>
      hi (H.e (b := Parcel.point v) (i := i) hn q.loose h')
    have h₂ := not_not.mp fun h' =>
      hi (H.ham (b := Parcel.point v) (i := i) hn q.loose h')
    rw [ht.badge.assigned.score, ht.badge.assigned.ink] at h₁ h₂
    exact ⟨fun x _ => congrFun h₁ (0,x), fun z _ hz => @h₂ (0,z) hz⟩
  · obtain ⟨h₁,h₂⟩ := (ht.rays hs).null hn hc
    exact ⟨fun x _ => h₁ v x, fun z _ hz => h₂ v z hz⟩

end Cast.Legal

namespace Venue

theorem Campaign.screens (hs : e.Campaign r l s) (hw : e.Extra s i k d) :
    e.Screens i k d (e.earned r s) where
  force {n} hn := or_iff_not_imp_left.mpr fun h =>
    hs.legal.silence (hs.buys hs.legal.board) hn fun ⟨hc,hs⟩ =>
      h ⟨hc,fun c hc => hs ⟨.now,c,e.active_through hc⟩⟩
  price hn h0 := by
    have h := hs.legal.worth (hs.buys hs.legal.board)
      (hw.allowance hs.paying hs.legal.board) hn h0
    rw [Counter.Meter.wt_eq] at h
    exact h

end Venue

namespace Venue

variable (e)

/-- Retain the present-year pens only. -/
abbrev pit : Board e.toParcel := .short (e.through e.j)

abbrev pitCast : Cast e e.pit := ⟨fun h => by cases h⟩

abbrev nominal (s : OrderSheet e.y) : OrderSheet e.y :=
  { s with root := e.nom }

variable {e}

namespace Campaign

section
omit [Press] [Chief] [Theory]

theorem pit_legal (hs : e.Campaign r l s) : e.pitCast.Legal l :=
  ⟨hs.ok, ⟨fun _ h => h, fun _ h => by cases Finset.notMem_empty _ h⟩, hs.lease,
   fun hv => by cases hv⟩

theorem nominal_buys (hs : e.Campaign r l s) :
    e.pit.Buys e l (minimum e.y) (e.nominal s) where
  now := hs.ok.nom.mono (le_trans (by yearprice []) hs.lease.S_lo)
  sound h := by cases h
  soft := hs.paying.soft
  ink := hs.paying.ink

theorem near (hs : e.Campaign r l s) (w z) :
    (e.agent e.pit l).Close (e.pit.plays s) (e.pit.plays (e.nominal s))
      z (e.agent e.pit l).D w (e.y.x * c 179) where
  lead := by
    change Price (e.y.x * c 155.1 + _) (e.series s (z.2 ()) 0 - e.series _ _ 0)
    rw [Parcel.series_zero, Parcel.series_zero]
    exact fun x => (Film.lift_close (hs.sound.now (z.2 ()) x)).mono (by yearprice [])
  bed {n} _ hn := by
    change Price _ (e.series s (z.2 ()) n - e.series _ _ n)
    by_cases he : ∃ i, n = MI.basis (.soft i)
    · obtain ⟨_, rfl⟩ := he
      rw [Parcel.series_soft, Parcel.series_soft]
      rw [nominal]
      dsimp only
      rw [sub_self]
      exact .zero
    · rw [e.series_off _ _ hn (not_exists.mp he), e.series_off _ _ hn (not_exists.mp he),
          sub_self]
      exact .zero
  pen i θ lane wing neg := by
    change Price _ ((e.pit.panel s i _ _ _ _ _) - (e.pit.panel (e.nominal s) i _ _ _ _ _))
    have H : e.pit.panel (e.nominal s) i = e.pit.panel s i := by
      rcases i with ⟨_ | _, _, _⟩ <;> rfl
    rw [H,sub_self]; exact .zero
  tone _ _ _ _ := by
    change Price _ (0 - (0 : _))
    rw [sub_self]; exact .zero

end

theorem head_value (hs : e.Campaign r l s) (hw : e.Extra s i k d) (hn : n ∈ e.leading i k) :
    MapsTo e.y k d (e.pitCast.coeff s n) (e.pitCast.coeff (e.nominal s) n) := by
  have h := hs.pit_legal
  have h₁ := hs.buys h.board
  have h₂ := hw.allowance hs.paying h.board
  have h₃ : e.pit.Allowance (e.nominal s) (e.stipends i k d) := by
    refine ⟨h₂.soft, ?_, h₂.guest⟩
    rintro ⟨_ | _, c, hc⟩
    · exact h₂.pen ⟨_,c,hc⟩
    · exact h₂.pen ⟨_,c,hc⟩
  have hsiz := (size_leading hn).trans (fifty_le e.y)
  have h0 := (spent_leading hn).ne_zero
  have hv : wageFloor e.y d k ≤ (e.pit.meter l).wt (e.stipends i k d) n := by
    rw [Counter.Meter.wt_eq]
    exact here_leading d hn
  constructor
  · exact (h.worth h₁ h₂ hsiz h0).mono hv
  · refine (h.change_cost h₁ hs.nominal_buys h₂ h₃ (hs.near _) hsiz h0).mono
      (le_trans ?_ (add_le_add hv le_rfl))
    unfold wageFloor
    split <;> yearprice []

end Campaign
end Venue
end Credit
end

/-!
# Active pens: through-marker rules

Paying for fresh pen programs: the rule about idle drives, and a
pointwise criterion ensuring they don't affect the seed at all.
-/

section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]
variable [Tuning.Theory]
variable {e : Venue} {l : Lease} {m : ℝ}

theorem Sticker.raw_hol {F tiled r} (hf : Sticker e.desk l tiled r m F)
    (he : e.OK) (hl : l.Good e.y e.j) (v X z x) :
    Hol (fun y => F v X (z,y)) (disc (e.y.aim e.j 800000) x) := by
  let b := e.standing
  obtain ⟨θ,hθ⟩ : ∃ θ : Clocks b.plan.tune.key, θ b.note = X :=
    ⟨Function.update 0 b.note X, Function.update_self ..⟩
  subst X
  let ū : Unit → K := fun _ => v
  have h := Venue.pipe_hol (b := b) he hl hf z (θ,ū,x) le_rfl
  intro γ hγ hd
  refine h ((Arc.const z).pair ((Arc.const θ).pair ((Arc.const ū).pair hγ))) ?_
  intro t ht
  refine ⟨mem_disc_self, ?_⟩
  exact High.pair mem_disc_self (High.pair mem_disc_self (hd ht))

variable [Stave.Theory]

theorem Sticker.drive_hol {F tiled r} (hf : Sticker e.desk l tiled r m F)
    (he : e.OK) (hl : l.Good e.y e.j)
    {c} (hc : c ∈ e.now) (v X) {u z a} (ha : (e.stave c v).Face u z a) :
    Hol (fun t => F v X (z, ((e.stave c v).wing u).chart.pos (a.1, t)))
      (disc (e.y.x * Design.c 153) a.2) := by
  have hr := (he.now_cell hc).quality.rich (fun _ => v)
  have hp := hr.pen u
  have hlit := hr.face_lit ha
  intro γ hγ hd
  have hb (t) (ht : t ∈ delta) : (a.1, γ t) ∈ disc (e.y.x * Design.c 153) a :=
    High.pair mem_disc_self (hd ht)
  have hb' (t) (ht : t ∈ delta) : (a.1, γ t) ∈ disc (e.gear c).b a :=
    High.mono (hb t ht) (by change e.y.charge ≤ _; yearprice [])
  refine hf.raw_hol he hl _ _ _ (((e.stave c v).wing u).chart.pos a)
    (hp.smooth.chart_pos.hol a ((Arc.const a.1).pair hγ) (fun t => hb' t)) ?_
  intro t ht
  exact (hp.motion hlit (hb' t ht) (High.price (hb t ht))).pos.high (by
    change _ < _ - e.y.charge
    yearprice [])

variable [ArcTheory]

namespace Bid

variable {i : Fin e.y.steps} {k : Bool} {d : ℝ} {b : Bid e k}
variable {s : OrderSheet e.y} {v : K} {x : K4}

open Pen.Print

theorem pale [Press] (he : e.OK) (hl : l.Good e.y e.j)
    (hb : b.Funded l i d) {c q}
    (how : c ∈ e.active e.j →
      k = true ∨ q ≤ d - 3 * e.y.p e.j ∨ b.Idles v x ∧ e.Padded c v x)
    {X}
    (hp : (e.snap c v).Pale q (s.ink c v X) (e.drum c) x) :
    (e.snap c v).Pale q ((b.add i s).ink c v X) (e.drum c) x := by
  refine ⟨hp.clean, ?_⟩
  intro u z a hx ha lane hs neg
  let drive (F : Signal) : K → KC :=
    fun t => F v X (z, ((e.stave c v).wing u).chart.pos (a.1,t))
  let P (F : Signal) : Prop :=
    (∃ w, Hol (drive F) (disc w a.2)) ∧
      Price q (e.drum c lane u 0 neg * difZ (drive F) a.2 1)
  change P (channel ((b.add i s).ink c) lane u neg)
  by_cases h : ∃ p : Part e k, p.Covers i c (laneBatch e.y lane)
  swap
  · rw [b.same s h]; exact hp.test u z a hx ha lane hs neg
  obtain ⟨p,h⟩ := h
  rw [b.post s h]
  obtain ⟨rfl,hm⟩ := h
  have hnow := (Parcel.mem_active.mp p.active).1
  have ht : p.2.val.solo = true := (congrArg Prod.fst hm.symm).trans hs
  have hi : p.2.val = .iso := by revert ht; cases p.2.val <;> decide
  have hf := (hb.item p).ink lane u neg
  have hg := hf.drive_hol he hl hnow v X ha
  refine ⟨⟨_,hg⟩,?_⟩
  rcases how p.active with h | h | ⟨hd,hpad⟩
  · have hk := p.2.property
    rw [hi,h] at hk
    cases hk
  · have h₁ := (he.now_cell hnow).leaflet.drum e.y.menu p.cell lane u 0 neg
    have h₂ := hg.price_difZ_disc (fun _ _ => hf.price v X _) mem_disc_self .one
    refine (h₁.price.mul h₂).mono (h.trans ?_)
    change _ ≤ e.y.batchFare _ (laneBatch _ lane) + _
    rw [hi,hm,Year.batchFare,p.rank,(p.addr i).not_muted]
    have hb : (p.batch i).1 = true := ht
    rw [hb,wage]
    have hr : e.y.x * Design.c 166 + e.y.x * Design.c 153 ≤ 2 * e.y.p e.j := by
      yearprice []
    linarith only [hr, fare_le e.y e.j false true]
  · suffices difZ (drive (channel (b.panel i p) lane u neg)) a.2 1 = 0 by
      rw [this, mul_zero]; exact .zero
    rw [panel, Item.channel_ink]
    split
    · rename_i hu
      obtain ⟨_,rfl⟩ := hu
      exact hd p.1 p.2 ht _ neg X z a ha hx (hpad _ _ _ ha hx)
    · exact difZ_const ..

end Bid
end Credit
end

section
namespace Pen

/-! ## Where can a marker appear? -/

open ZoomCalc DSL

variable [Zoom] {s : Staff} {U : Set K4}

/-- Sampling need not be on the input region, but is on a neighbouring
launch to the displayed point. Transport the face to that launch. -/
def SeenFrom (f : Wing K) (U : Set K4) (y : K4) : Prop :=
  ∃ a : Coord K, f.chart.pos a = y ∧ f.Lit a ∧
    ∃ t, 0.12 ≤ f.canvas (a.1,t) ∧ f.chart.pos (a.1,t) ∈ U

variable {k : Key} {r : Stave.Gear} {p : Snap s K} {e : Bool} {q : Spot}

theorem Snap.SpotAPI.visible (api : p.SpotAPI k r)
    (hq : p.face e q) (hw : Avg.Wide (k.w 0) U)
    (hx : p.hit e q ∈ U) {i}
    (hn : (p.record e i q).flare ≠ 0) :
    SeenFrom (p.wing e) U (p.record e i q).take.2 := by
  let a := (p.sample e i q).2
  refine ⟨a,rfl,(api.badge ..).lit hn,q.a.2,?_⟩
  have hf := api.face hq
  have hs : Price (k.w 44999) (a.1 - q.l) := by
    dsimp only [a, Snap.sample]
    split
    · change Price _ (q.l - q.l)
      rw [sub_self]; exact .zero
    · exact (api.payment hf.lit i).l0_sub
  let q' : Spot := (q.z,(a.1,q.a.2),q.t)
  have hb := api.badged.b
  have h₀ := k.pos 0
  have hp := k.gap 0 44999 (by decide) (by decide)
  have ha : Price (k.w 44999) (q'.a - q.a) :=
    hs.pair (show Price _ (q.a.2 - q.a.2) by rw [sub_self]; exact .zero)
  have ha' := ha.high (show r.b < _ by linarith only [hp,h₀,hb])
  have hh : q' ∈ disc r.b q :=
    High.pair mem_disc_self (ha'.pair mem_disc_self)
  constructor
  · by_contra! hl
    change (p.stave.wing e).canvas q'.a < 0.12 at hl
    have hq' : p.stave.Face e q'.z q'.a := (api.face_wide hh e).mp hq
    apply hq'.canvas
    refine ⟨1/20, by norm_num, ?_⟩
    rw [map_div₀,map_one,map_ofNat]
    linarith only [hl]
  · apply hw _ hx
    have hm := (api.rich.pen e).motion hf.lit ha' ha
    have he : k.w 0 < r.pitch - 2 * r.b := by
      rw [api.badged.pitch]
      linarith only [hb,h₀,k.gap 0 20000 (by decide) (by decide)]
    have hz := hm.pos.high (show k.w 0 < _ by linarith only [hp,hb,h₀])
    exact hz.sub_trans (hf.posed.hit_small.high he).sub_symm

/-- If the programs don't differ on any point sampled from this set. -/
def Snap.NoChange (p : Snap s K) (U : Set K4) (f g : Ink K KC) : Prop :=
  ∀ (l : s.Lane) e neg y, SeenFrom (p.wing e) U y.2 →
    g l e neg y = f l e neg y

variable [SpotTheory]

theorem Static.visible {d} (h : Static k p d) (hp : p.Ready k)
    (hw : Avg.Wide (k.w 0) U)
    {n : Nib s} (hn : n.Active)
    {ct cm z x} (hx : x ∈ U)
    (hb : (d.page ct cm z x n).base ≠ 0)
    (hf : (d.page ct cm z x n).flare ≠ 0) :
    SeenFrom (p.wing n.wing) U (d.page ct cm z x n).take.2 := by
  obtain ⟨q,hq,hl⟩ := h.foot hn hb
  have hr := h.record hn hq hl z
  rw [hr.pos hf]
  rw [hr.flare] at hf
  rw [hq.1] at hx
  obtain ⟨_,_,_,_,_,_,v,hp,rfl⟩ := hp
  have api := (SpotTheory.family hp.aligned.badged hp.mill hp.good.stave).at_snap v
  exact api.visible hl.1 hw hx hf

variable {σ : Type}

theorem Static.noChange_emit {d} (h : Static k p d) (hp : p.Ready k)
    (hw : Avg.Wide (k.w 0) U)
    {f g} (he : p.NoChange U f g)
    (ct cm fog drum stamp) (m : MI σ) (z : Clock (Fin 23))
    {x} (hx : x ∈ U) :
    d.emit ct cm fog drum g stamp m (z,x) = d.emit ct cm fog drum f stamp m (z,x) := by
  unfold Device.emit Page.emit
  refine Finset.sum_congr rfl ?_
  intro n _
  split
  swap; · rfl
  rename_i hn
  let a := d.page ct cm z x n
  change a.write _ _ _ _ _ = a.write _ _ _ _ _
  by_cases hb : a.base = 0
  · simp only [Glyph.write, hb, smul_zero]
  have hh : a.spot fog n g = a.spot fog n f := by
    funext t
    by_cases hf : a.flare = 0
    · simp [Glyph.spot,Glyph.mark,hf]
    · simp only [Glyph.spot,Glyph.mark,
        he n.lane _ t a.take (h.visible hp hw hn.2.1 hx hb hf)]
  simp only [Glyph.write,Glyph.extra,hh]

theorem Static.noChange_seed {d} (h : Static k p d) (hp : p.Ready k)
    (hw : Avg.Wide (k.w 0) U)
    {t : Tune} {f g : Clocks t.key → Ink K KC}
    (a : t.Seat .pen) (fog drum stamp i) (m : MI σ) (θ : Clocks t.key)
    (he : p.NoChange U (f θ) (g θ))
    {x} (hx : x ∈ U) :
    d.seed a fog drum g stamp i m (θ,x) = d.seed a fog drum f stamp i m (θ,x) := by
  unfold Device.seed
  split
  · exact h.noChange_emit hp hw he _ _ _ _ _ _ _ hx
  · rfl

end Pen
end

section
namespace Credit

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom] [Press]
variable {e : Venue} {i : Fin e.y.steps} {k : Bool} {b : Bid e k}
variable {s : OrderSheet e.y} {v : K} {U : Set K4}

theorem Bid.Screened.noChange (h : b.Screened v U) (hf : e.Fresh s i.val k)
    (c X) :
    (e.snap c v).NoChange U (s.ink c v X) ((b.add i s).ink c v X) := by
  intro lane u neg y hy
  change channel ((b.add i s).ink c) lane u neg v X y = channel _ _ _ _ _ _ _
  by_cases hp : ∃ p : Part e k, p.Covers i c (laneBatch e.y lane)
  swap
  · rw [b.same s hp]
  obtain ⟨p,hp⟩ := hp
  rw [b.post s hp]
  obtain ⟨rfl,hm⟩ := hp
  rw [hf.ink _ p.active (p.addr i) (Or.inr ⟨rfl,p.2.property.le⟩) lane hm]
  rw [panel,Item.channel_ink]
  split
  swap; · rfl
  rename_i hu
  obtain ⟨_,rfl⟩ := hu
  rcases y with ⟨z,y⟩
  obtain ⟨a,ha,hl,t,hc,hx⟩ := hy
  change _ = y at ha
  subst y
  by_contra hn
  exact h.kit p.1 p.2 _ neg X z a hl hn t hc hx

end Credit
end

/-! ## Comparing pilots on a set -/

section
namespace Pen

open ZoomCalc Rotate

variable [Zoom] {U : Set K4}

theorem diff_away {i : Type} {f g : MP i} :
    ProfileMatch .ident U (Mirror false) f g ↔ ∀ x ∈ U, Away (g - f) x := by
  constructor
  · intro h x hx θ
    exact sub_eq_zero.mpr (by simpa using h (mirror_false.mpr (Eq.refl θ)) hx)
  · intro h θ θ' hm x hx
    rw [mirror_false.mp hm, Map.iso_ident, Iso.pos_ident, Map.mat_ident]
    exact sub_eq_zero.mp (h _ hx _)

variable {s : Staff} {p : Snap s K} {k : Key}

theorem Certified.restrict
    {i : Type} [Finite i] {a : Score.Pilot i}
    (h : Certified k p p.Roll a) (hu : p.Stable U) :
    OpsMatch .ident U (Mirror false) a.zone a.zone a.ops a.ops := by
  have hl := (h.contracts .zero).linear
  constructor
  · intro f g hf hg he
    have hd := diff_away.mp he
    apply diff_away.mpr
    rw [← hl.C_sub hg hf]
    exact fun x hx => (h.local_op (h.sane (hl.subY hg hf)) (hd x hx)
      (fun y hr => hd y (hu hx hr))).1
  · intro f g hf hg he
    have hd := diff_away.mp he
    apply diff_away.mpr
    rw [← hl.T_sub hg hf]
    exact fun x hx => (h.local_op (hl.subF hg hf) (hd x hx)
      (fun y hr => hd y (hu hx hr))).2

variable [Chief] [PenTheory] {Y Ω : Avg.Port}

/-- For the device, one can compare with the spacetime restriction
removed (keeping the phase restriction). -/
theorem Static.restrict (h : Static k p (p.device k))
    (hp : p.Ready k) (hu : p.Stable U)
    (hd : Domains .ident U Y 1 Ω Ω)
    {t : Tune} (a : t.Seat .pen) (j θ) :
    PilotMatch .ident U Y 1 false Ω Ω ((p.device k).pilot a j θ) ((p.device k).pilot a j θ) := by
  refine ⟨(h.pilot_roll ..).restrict hu, ?_⟩
  have hd' : Domains .ident Set.univ Y 1 Ω Ω :=
    ⟨fun _ _ => .univ, hd.phase,fun _ _ => trivial⟩
  have hp' := (SnapMatch.refl (full := true) hp).pilots (.refl rfl ..) hd'
  have hr : Flips false a (fun _ => false) := ⟨rfl,rfl,rfl⟩
  exact (hp'.pilot hr (fun _ => mirror_false.mpr rfl) j).device

end Pen
end

namespace Credit

open ZoomCalc Rotate Pen Crown Set

variable [Request] [Design] [Forecast] [Zoom] [Press]
variable {e : Venue} {b : Board e.toParcel} {l : Lease} {f : Cast e b}
variable {v : K} {U : Set K4} {ahead : Bool}

theorem Venue.Guard.domains (h : e.Guard v U ahead) :
    Domains .ident U (Visitor.over U) 1 zone zone := by
  refine ⟨fun x hx => ⟨_,h.wide x hx⟩, ?_, fun _ hz => hz.1⟩
  have h₀ := zone_phase .ident ExactPrice.one
  refine ⟨one_ne_zero,?_,fun _ hz => hz.2,fun _ hz => h₀.mapsTo hz.2⟩
  intro z hz
  have h₁ : NearZ z (Prod.fst ⁻¹' U) :=
    ⟨_, fun _ hy => h.wide _ hz.1 (High.fst hy)⟩
  exact h₁.inter (h₀.near hz.2)

theorem Venue.Guard.stable (h : e.Guard v U ahead) (hp : b.Plays e.j)
    (ha : ahead = true ∨ b.plan.ahead = ∅) (i : b.plan.Leaf) :
    ((e.agent b l).snap i (Parcel.point v)).Stable U := by
  rcases i with ⟨_|_,c,hc⟩
  · change c ∈ b.plan.ahead at hc
    rcases ha with ha|ha
    · cases b with
      | long => exact h.future ha _ (hp.ahead hc)
      | short => exact (Finset.notMem_empty c hc).elim
    · exact (Finset.notMem_empty c (ha ▸ hc)).elim
  · exact h.now c (hp.now hc)

theorem Cast.Legal.guarded_pilot (hf : f.Legal l) (h : e.Guard v U ahead) (hb) :
    PilotMatch .ident U (Visitor.over U) 1 false zone zone (f.pilot v hb) (f.pilot v hb) := by
  cases b with
  | short => cases hb
  | long =>
    apply (hf.ready hb).restrict
    · exact fun x hx y hy => h.wide x hx (disc_anti (by yearprice []) hy)
    · exact fun _ _ hx => h.guest hx

variable {w : ℝ} {k : Bool} {s : OrderSheet e.y} {i : Fin e.y.steps} {r : Bid e k}

omit [Press] in
theorem Bid.Screened.bed (h : r.Screened v U) (hf : e.Fresh s i.val k)
    (n) {x} (hx : x ∈ U) :
    e.series (r.add i s) v n x = e.series s v n x := by
  by_cases hn : n = 0
  · rw [hn,Parcel.series_zero,Parcel.series_zero]; rfl
  by_cases hm : ∃ j, n = MI.basis (.soft j)
  · obtain ⟨j,rfl⟩ := hm
    rw [Parcel.series_soft,Parcel.series_soft,r.add_soft]
    split
    · subst j
      rw [hf.soft _ le_rfl,←Film.lift_apply,←Film.lift_apply,h.soft x hx]; rfl
    · rfl
  rw [Parcel.series_off _ _ _ hn (not_exists.mp hm),
    Parcel.series_off _ _ _ hn (not_exists.mp hm)]

theorem Bid.Screened.program (h : r.Screened v U) (hf : e.Fresh s i.val k)
    (a : b.plan.Leaf) (θ) :
    ((e.agent b l).snap a (Parcel.point v)).NoChange U
      ((b.play s v).pen a θ) ((b.play (r.add i s) v).pen a θ) := by
  rcases a with ⟨_|_,c,_⟩
  · intros _ _ _ _ _; rfl
  · exact h.noChange hf _ _

variable [Chief]

namespace Troupe.Permit

variable {t : Troupe e b l} {G : (e.agent b l).board.Stack}

theorem same_seed [SpotTheory] (ht : t.Permit G f)
    (h : e.Guard v U ahead) (hr : r.Screened v U) (hf : e.Fresh s i.val k)
    {x} (hx : x ∈ U) (a n θ) :
    (f.ink (r.add i s) v).seed a n (θ,x) = (f.ink s v).seed a n (θ,x) := by
  unfold Cast.ink
  cases a using b.plan.noteCases with
  | pen a j =>
    rw [Tape.seed_pen,Tape.seed_pen]
    have ha := ht.built.approved
    have hw : Avg.Wide ((a.key b.mileage).w 0) U := by
      intro x hx y hy
      exact h.wide x hx (disc_anti (ht.badge.board.entry ht.badge.ok.toHorizon _ _) hy)
    exact (ha.static a (Parcel.point v)).noChange_seed (ha.ready ..) hw _ _ _ _ j n θ
      (hr.program hf a θ) hx
  | guest => rw [Tape.seed_guest,Tape.seed_guest]
  | tone => rw [Tape.seed_tone,Tape.seed_tone]; rfl

variable [Tuning.Theory] [PenTheory]

theorem restricted (ht : t.Permit G f) (h : e.Guard v U ahead)
    (ha : ahead = true ∨ b.plan.ahead = ∅) (a θ) :
    PilotMatch .ident U (Visitor.over U) 1 false zone zone
      ((t.user.lines 0 a).pilot (Parcel.point v) θ)
      ((t.user.lines 0 a).pilot (Parcel.point v) θ) := by
  cases a using b.plan.noteCases with
  | pen a j =>
    rw [User.pilot_pen]
    have ap := ht.built.approved
    exact (ap.static a _).restrict (ap.ready ..) (h.stable ht.badge.board ha _) h.domains a.seat j θ
  | guest =>
    rw [User.lines_guest,ht.badge.assigned.pilot]
    exact ht.badge.guarded_pilot h _
  | tone hv j =>
    rw [User.lines_tone,ht.badge.assigned.part]
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    exact Venue.pilot_match ht.badge.ok (e.symmetry_self v rfl _) h.domains

theorem matching [SpotTheory] (ht : t.Permit G f) (h : e.Guard v U ahead)
    (ha : ahead = true ∨ b.plan.ahead = ∅)
    (hr : r.Screened v U) (hf : e.Fresh s i.val k) :
    ScoreMatch .ident U (Visitor.over U) 1 (fun _ => false) (.refl _) (e.agent b l).D
      (e.agent b l).hall (t.user.lines 0) (t.input s) (Parcel.point v)
      (e.agent b l).hall (t.user.lines 0) (t.input (r.add i s)) (Parcel.point v) := by
  have eq {θ θ' : Clocks b.plan.tune.key} (h : Mirrors (fun _ => false) θ θ') :
      θ' = θ := funext fun a => mirror_false.mp (h a)
  constructor
  · exact ⟨ht.badge.licensed.down,Subset.rfl,fun _ hx => hx⟩
  · exact h.domains
  · intro a θ θ' hh
    rw [eq hh]
    exact ht.restricted h ha a θ
  · rw [Map.scalar_ident]
  · rw [ht.badge.input,ht.badge.input]
    intro n _ x hx
    rw [Map.mat_ident, Map.iso_ident, Iso.pos_ident,perm_refl]
    exact hr.bed hf n hx
  · intro a
    rw [ht.badge.input,ht.badge.input]
    intro n _ θ θ' hh x hx
    rw [Map.mat_ident, Map.iso_ident, Iso.pos_ident,perm_refl,eq hh]
    exact ht.same_seed h hr hf hx a n θ

end Troupe.Permit

variable [Theory] [SpotTheory] [PenTheory] [Tuning.Theory] [Rotate.Theory]

theorem Cast.Legal.same_on (hf : f.Legal l)
    (hs : b.Buys e l w s) (hs' : b.Buys e l w (r.add i s))
    (h : e.Guard v U ahead) (ha : ahead = true ∨ b.plan.ahead = ∅)
    (hr : r.Screened v U) (hfresh : e.Fresh s i.val k)
    {n} (hn : n.size ≤ e.y.depth) :
    Head.Vanishes v U (f.coeff (r.add i s) n - f.coeff s n) := by
  obtain ⟨t,G,ht⟩ := hf.admit
  have sy := (ht.matching h ha hr hfresh).sync
    (ht.built.played (ht.use hs)) (ht.built.played (ht.use hs'))
  rw [ht.badge.booking.score, ht.badge.assigned.score,ht.badge.input,ht.badge.input] at sy
  constructor
  · intro x hx
    have hm := sy.e univ hn (Mirrors.zero _) hx
    rw [Map.mat_ident, Map.iso_ident, Iso.pos_ident,perm_refl] at hm
    exact sub_eq_zero.mpr hm
  · intro z hx hz
    have hm := sy.ham isLowerSet_univ hn (Mirrors.zero _) (show z ∈ Visitor.over U from ⟨hx,hz⟩)
    rw [Map.lift_ident, Map.scalar_ident,perm_refl,one_pow,one_smul] at hm
    exact sub_eq_zero.mpr hm

end Credit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
