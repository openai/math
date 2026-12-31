module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Rates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric

/-!
# Balanced estimates and completion of price list
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Stamp StampCalc

/-!
# Balanced wages

ADS jbelt. Context with the preferred slice of input powers and the
primitive-response laws. We submit wages to the cold tariff.
A pair helps twice:

* Per two waves we gain almost a full reward.
* A single pair gets a favorable tariff (no hard bond gap).
  Even with one reset: we use this for the sharp estimate.

We highlight the cells where there may be **predictions** (apart
from the pair, there's a pair with a speed and a bond quartet).
Payments and tests should have fine price *after* subtraction.
Here we get at least a coarse price off the pair; and a fine raw
price away from all predictions.
-/

section

open ZoomCalc Soft Pod Mint
open Det (Eligible TestSize)
open Anchor (Step)
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {b : Book}

/-- Bond quartet. -/
abbrev quad (b : Book) (i : b.Wave) : Ink b.Wave :=
  Ink.duo i + Ink.duo (b.bond i)

abbrev two (b : Book) (i : b.Wave) : Degree Empty :=
  waves b (Ink.duo i)

abbrev ride (b : Book) (i : b.Wave) :=
  two b i + Degree.ofToken (.pace (b.side i))

abbrev four (b : Book) (i : b.Wave) : Degree Empty :=
  waves b (quad b i)

@[simp] theorem card_quad (b : Book) (i) : (quad b i).card = 4 := by simp [quad]

@[simp] theorem size_two (b : Book) (i) : (two b i).size = 2 := by rw [two,waves_size]; rfl

@[simp] theorem size_ride (b : Book) (i) : (ride b i).size = 3 := by
  simp [ride,Degree.ofToken]

@[simp] theorem size_four (b : Book) (i) : (four b i).size = 4 := by rw [four,waves_size,card_quad]

theorem absent (b : Book) (m) (t) (ht : ∀ w, t ≠ .wave w) :
    (waves b m : Degree Empty).grade t = 0 :=
  waves_support b m (fun _ e => ht _ (Sum.inl.inj e))

theorem slim (b : Book) (m) : Slim (waves b m : Degree Empty) :=
  ⟨absent b m _ (by simp),absent b m _ (by simp)⟩

def Off (b : Book) (d : Degree Empty) (m : Ink b.Wave) :=
  ∀ i, d = two b i → m ≠ Ink.duo i

structure Tail (b : Book) (d : Degree Empty) (m : Ink b.Wave) : Prop where
  off : Off b d m
  ride (i) : d = ride b i → m ≠ Ink.duo i
  quad (i) : d = four b i → m ≠ quad b i

variable [Request] [Design] [Forecast]

/-- Reinforced prices from which we can deduce test error prices. -/
abbrev gross (s : Stage) (e : ℤˣ) := 2*s.reward e - s.fy (s.v 209)
abbrev gold (s : Stage) (e : ℤˣ) := 2*s.reward e - s.ny (s.v 230.478)

/-- Crude wage floor per pair or token. -/
abbrev crude (s : Stage) (e : ℤˣ) := s.reward e - s.fy (s.v 208.5)

theorem base (s : Stage) (e : ℤˣ) : 2*s.rCost ≤ s.reward e := by
  unfold Params.reward; split <;> stamp_price s.weight_pos

theorem vault (s : Stage) (e : ℤˣ) : s.reward e + s.rCost ≤ s.vault := by
  unfold Params.reward; split <;> stamp_price s.weight_pos

theorem port (s : Stage) : s.pole .tanPort = s.fy s.e := by simp [Params.pole]

theorem crude_nn (s : Stage) (e : ℤˣ) : 0 ≤ crude s e := by
  stamp_calc s.weight_pos [base s e]

variable {s : Stage} {e : ℤˣ}

/-! ## The bids -/

def wage (s : Stage) (e : ℤˣ) (p : ℝ) : Wage b where
  strike _ := purse s e / 2
  pace _ := speed s e
  reset := s.reward e - p
  needle := s.vault - s.fy (s.v 208)
  thru := s.vault - s.fy (s.v 208)

abbrev broad (s : Stage) (e : ℤˣ) : Wage b := wage s e (s.fy (s.v 208))

abbrev localBid (s : Stage) (e : ℤˣ) : Wage b := wage s e (s.ny (s.v 230.475))

namespace Fund
variable {r : Row b} (h : Fund s e r)
include h

theorem power_all (i) : Price (purse s e) (r.power i) := by
  by_cases g : b.side i = e
  · exact h.power i g
  rw [h.off_power i g]
  exact .zero

theorem strike (a j) : Price (purse s e/2) (r.strike a j) := by
  by_cases n : r.strike a j = 0
  · rw [n]; exact .zero
  obtain rfl := h.dc.strike a j n
  rcases a with ⟨u,i⟩

  rcases Int.units_eq_one_or u with rfl|rfl
  · have p := h.power_all i
    rw [Row.power,h.anchor] at p
    have l : Low (purse s e/2) (scale s e) := (ExactPrice.mon _).low.ofK
    have := p.div l
    rw [mul_div_cancel_right₀ _ l.ne_zero] at this
    exact this.mono (by stamp_price)
  rw [h.anchor]
  exact (ExactPrice.mon _).price.ofK

theorem pays {p U} (reset : ∀ X ∈ U, Price (s.reward e - p) (r.reset X)) :
    (wage s e p).Pays r U where
  strike a := by rw [add_zero]; exact h.strike a
  pace i := by
    rw [add_zero]
    intro j
    by_cases n : r.pace i j = 0
    · rw [n]; exact .zero
    obtain rfl := h.dc.pace i j n
    exact h.pace i (not_not.mp (mt (h.off_pace i) n))
  reset X hX := by rw [add_zero]; exact reset X hX
  thru := by rw [h.thru]; exact .zero
  needle := by
    rw [add_zero]
    intro i
    by_cases n : r.needle i = 0
    · rw [n]; exact .zero
    obtain rfl := h.dc.needle i n
    exact h.needle

theorem broad : (broad s e).Pays r := h.pays fun X _ => by
  by_cases g : e = -1
  · subst e
    exact h.global rfl X
  rw [h.off_reset g]
  exact Price.zero

theorem sharp : (localBid s e).Pays r (Soft.core s) := h.pays fun X hX => by
  by_cases g : e = -1
  · subst e
    exact h.core X rfl hX
  rw [h.off_reset g]
  exact Price.zero

end Fund

theorem sum_waves (s : Stage) (e) (p) (m : Ink b.Wave) :
    (wage s e p).sum s (waves b m : Degree Empty) m = m.card * (purse s e / 2) := by
  induction m using Multiset.induction with
  | empty => rw [waves_zero,Wage.sum_zero]; simp
  | cons a m ih =>
    rw [← Multiset.singleton_add,waves_add,waves_singleton,Wage.sum_add,
      Wage.sum_strike,ih,Multiset.card_add,Multiset.card_singleton,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rfl

/-- On terms without shift or venue, a crude return per pair or token. -/
theorem proceeds (s : Stage) (e) {d : Degree Empty} {m} (h : Count b d m)
    (hs : d.grade .shift = 0) (hv : d.grade .venue = 0) :
    (d.size - m.card / 2)*crude s e + m.card*s.volume ≤
      (broad s e).sum s d m - chargeFee (rent s) (overhead s) d m := by
  induction d, m, h using Count.induction with
  | zero => simp [Wage.sum_zero,chargeFee_zero]
  | stamp _ _ _ k => exact k.elim
  | strike d m _ a ih =>
    rw [Degree.grade_add,Pi.add_apply,add_eq_zero] at hs hv
    rw [chargeFee_add,chargeFee_strike,Wage.sum_add,Wage.sum_strike,
      MI.size_add,Multiset.card_add, Multiset.card_singleton,
      show (toll b a : Degree Empty).size = 1 from MI.size_basis _,
      show (broad s e).strike a = _ from (rfl : _ = purse s e / 2)]
    stamp_calc s.weight_pos [ih hs.1 hv.1]
  | token d m _ t ht ih =>
    rw [Degree.grade_add,Pi.add_apply,Degree.grade_ofToken,add_eq_zero] at hs hv

    rw [chargeFee_add_token,Wage.sum_add_token,MI.size_add,
      show (Degree.ofToken t : Degree Empty).size = 1 from MI.size_basis _]
    have k : crude s e + overhead s ≤ (broad (b:=b) s e).token s t := by
      cases t with
      | wave w => exact absurd rfl (ht w)
      | venue => simp at hv
      | shift => simp at hs
      | pace f =>
        change _ ≤ speed s e
        unfold speed
        rw [port]
        stamp_price s.weight_pos
      | reset =>
        change _ ≤ s.reward e - _
        stamp_price s.weight_pos
      | thru | needle =>
        change _ ≤ s.vault - _
        stamp_calc s.weight_pos [vault s e]
    show _ ≤ _
    stamp_calc s.weight_pos [ih hs.1 hv.1,k]

section
omit [Request] [Design] [Forecast]
variable {d : Degree Empty} {m : Ink b.Wave}

theorem Lot.pair (h : Lot b e d m) (few : m.card < 4) : ∃ i, m = Ink.duo i := by
  obtain ⟨i,n,rfl,hb⟩ := peel h.bal h.ne
  by_cases z : n = 0
  · exact ⟨i,by rw [z,add_zero]⟩
  have := Ink.word_zero_cost hb z
  rw [Multiset.card_add,Ink.card_duo] at few
  omega

theorem burden (h : Lot b e d m) (off : Off b d m) (c : Count b d m) :
    4 + m.card ≤ 2*d.size := by
  have := c.card_le
  by_cases few : m.card < 4
  · obtain ⟨i,rfl⟩ := h.pair few
    have : (Ink.duo i).card ≠ d.size := fun e => off i (c.eq_waves e) rfl
    simp only [Ink.card_duo] at *
    omega
  omega

/-- Short tail: a nonbond quartet or one extra token on a pair.
That token can't be a pace as private pace is on the given side. -/
theorem small (h : Lot b e d m) (g : Tail b d m) (c : Count b d m)
    (p : Private b e d m) (v : d.grade .venue = 0) (k : 2*d.size ≤ 4 + m.card) :
    (∃ i j, m = Ink.duo i + Ink.duo j ∧ d = waves b m ∧ b.bond i ≠ j) ∨
    (∃ i t, m = Ink.duo i ∧ d = waves b m + Degree.ofToken t ∧
      (t = .reset ∨ t = .thru ∨ t = .needle)) := by
  have := c.card_le
  by_cases few : m.card < 4
  · right
    have eq := burden h g.off c
    obtain ⟨i,rfl⟩ := h.pair few
    obtain ⟨u,rfl⟩ := exists_add_of_le c.waves_le
    have un : u.size = 1 := by
      rw [MI.size_add,waves_size,Ink.card_duo] at eq k
      omega
    obtain ⟨t,lt⟩ := MI.exists_basis_le (MI.size_pos.mp (by rw [un]; decide))
    have : MI.basis t = u := MI.eq_of_le_size lt (by simp [un])
    subst u
    rcases t with t|a
    case inr => exact a.elim
    refine ⟨i,t,rfl,rfl,?_⟩
    let w : Degree Empty := waves b (Ink.duo i)
    have n : (w + Degree.ofToken t).grade t ≠ 0 := by simp
    cases t with
    | wave wt =>
      have eq : (w + Degree.ofToken (.wave wt)).grade _ = w.grade (.wave wt) := c wt
      simp at eq
    | pace f =>
      have hi : b.side i = e := p.atom (1,i) (by simp)
      exact (g.ride i (by rw [(p.pace f n).1,ride,hi]) rfl).elim
    | shift => exact absurd h.shift n
    | venue => exact absurd v n
    | _ => simp
  left
  have wd := c.eq_waves (by omega)
  have cm : m.card = 4 := by omega
  obtain ⟨i,n,rfl,hb⟩ := peel h.bal h.ne
  rw [Multiset.card_add,Ink.card_duo] at cm
  obtain ⟨j,u,rfl,_⟩ := peel hb (by rintro rfl; simp at cm)
  simp at cm
  have z : u = 0 := Multiset.card_eq_zero.mp (by omega)
  subst u
  simp only [add_zero] at *
  exact ⟨i,j,rfl,wd,by rintro rfl; exact g.quad i wd rfl⟩
end

/-! ## Working context -/

structure Desk (S : Seats) (s : Stage) (G : Rest) (t : Step) (e : ℤˣ) (cap : ℕ)
    (r : Row S.toBook) : Prop extends Bank S s G t where
  min : 10 ≤ cap
  max : cap ≤ s.shelves
  fund : Fund s e r

abbrev scroll (S : Seats) (s : Stage) (G : Rest) (r : Row S.toBook) :=
  (S.scene s G).brew r

variable {S : Seats} {G : Rest} {t : Step} {cap : ℕ}

namespace Desk

variable {r : Row S.toBook} (h : Desk S s G t e cap r)
include h

theorem venue : Venue S s G cap := ⟨h.scene,h.min,h.max⟩

theorem room : 4 ≤ cap := le_trans (by decide) h.min

omit h in
theorem width : Width s (2*s.fy s.b') :=
  ⟨by stamp_price s.weight_pos,le_rfl⟩

theorem slot : 4 ≤ s.shelves := h.room.trans h.max

variable [ColdTheory]

theorem row : r.Valid s (2*s.fy s.b') :=
  let ⟨_,v⟩ := h.fund.valid
  h.venue.hand.mono v width v.width.2

theorem sound : Cold.Sound (S.scene s G) r (2*s.fy s.b') := h.scene.sound h.row

theorem ticket : (scroll S s G r).Ticket s r (2*s.fy s.b') cap := h.venue.receipt h.row

variable {d : Degree Empty} {m : Ink S.Wave} {x : Path S.toBook}

theorem broad_read (hd : d.size ≤ cap) (hx : x.Allowed s) :
    Price ((broad s e).sum s d m - chargeFee (rent s) (overhead s) d m)
      ((scroll S s G r).read d m 0 x) :=
  (h.sound.paid d m (hd.trans h.max) .all _ h.fund.broad).read 0 x hx

theorem sharp_read (hd : d.size ≤ cap) (hx : x.Allowed s) (sl : Slim d) (k : Keen s S.toBook m) :
    Price ((localBid s e).sum s d m - chargeFee (discount s) (discount s) d m)
      ((scroll S s G r).read d m 0 x) :=
  (h.sound.paid d m (hd.trans h.max) (.cheap sl k) _ h.fund.sharp).read 0 x hx

theorem layers {q : ℝ} (hd : d.size ≤ cap) (hx : x.Allowed s) (c : Count S.toBook d m)
    (hs : d.grade .shift = 0) (hv : d.grade .venue = 0)
    (many : q ≤ d.size - m.card / 2) :
    Price (q * crude s e + m.card*s.volume) ((scroll S s G r).read d m 0 x) :=
  (h.broad_read hd hx).mono ((add_le_add_left
    (mul_le_mul_of_nonneg_right many (crude_nn s e)) _).trans (proceeds s e c hs hv))

theorem off (hd : d.size ≤ cap) (l : Lot S.toBook e d m) (f : Off S.toBook d m)
    (x) (hx : x.Allowed s) :
    Price (gross s e + m.card*s.volume) ((scroll S s G r).read d m 0 x) := by
  by_cases z : (scroll S s G r).read d m 0 x = 0
  · rw [z]; exact .zero
  have fruit := (h.ticket.harvest d hd).support m 0 x hx z
  have n : 4 + (m.card:ℝ) ≤ 2*d.size := by exact_mod_cast burden l f fruit.count
  exact (h.layers (q:=2) hd hx fruit.count l.shift (fruit.venue (Degree.dry_empty _))
    (by linarith only [n])).mono (add_le_add_left (by stamp_price s.weight_pos) _)

theorem script {t : Token} (gt : t = .thru ∨ t = .needle) (i)
    (hd : (two S.toBook i + Degree.ofToken t).size ≤ cap) (hx : x.Allowed s) :
    Price (gold s e + (Ink.duo i).card*s.volume)
      ((scroll S s G r).read (two S.toBook i + Degree.ofToken t) (Ink.duo i) 0 x) := by
  have w : (broad (b:=S.toBook) s e).token s t = s.vault - s.fy (s.v 208) := by
    rcases gt with rfl|rfl <;> rfl
  refine (h.broad_read hd hx).mono ?_
  rw [two,Wage.sum_add_token,sum_waves,w,chargeFee_add_token,chargeFee,waves_size,Ink.card_duo]
  stamp_calc s.weight_pos [vault s e]

theorem sharp_waves (hm : m.card ≤ cap) (k : Keen s S.toBook m) (hx : x.Allowed s) :
    Price (m.card * (purse s e / 2) - m.card * discount s)
      ((scroll S s G r).read (waves S.toBook m) m 0 x) := by
  have := h.sharp_read (by rwa [waves_size]) hx (slim S.toBook m) k
  rwa [sum_waves,chargeFee,waves_size,sub_self,zero_mul,add_zero] at this

variable [BookTheory]

theorem tail (hd : d.size ≤ cap) (l : Lot S.toBook e d m) (g : Tail S.toBook d m)
    (x) (hx : x.Allowed s) :
    Price (gold s e + m.card*s.volume) ((scroll S s G r).read d m 0 x) := by
  by_cases z : (scroll S s G r).read d m 0 x = 0
  · rw [z]; exact .zero
  have fruit := (h.ticket.harvest d hd).support m 0 x hx z
  have v := fruit.venue (Degree.dry_empty _)
  by_cases n : 5 + m.card ≤ 2*d.size
  · have n' : 5 + (m.card:ℝ) ≤ 2*d.size := by exact_mod_cast n
    refine (h.layers (q:=5/2) hd hx fruit.count l.shift v
      (by linarith only [n'])).mono (add_le_add_left ?_ _)
    stamp_calc s.weight_pos [mul_le_mul_of_nonneg_left (base s e) (show 0 ≤ (1/2:ℝ) by norm_num)]
  rcases small l g fruit.count (l.private_side fruit) v (by omega)
    with ⟨i,j,rfl,rfl,nb⟩ | ⟨i,u,rfl,rfl,rfl|hu⟩
  · refine (h.sharp_waves (fruit.count.card_le.trans hd)
      (Prim.keen_quartet h.book h.stage nb) hx).mono ?_
    rw [Multiset.card_add,Ink.card_duo,Ink.card_duo]
    stamp_price s.weight_pos
  · have sl := slim S.toBook (Ink.duo i)
    refine (h.sharp_read hd hx ?_ (Prim.keen_duo h.book h.stage i)).mono ?_
    · simpa [Slim, MI.basis] using sl
    · rw [Wage.sum_add_token,sum_waves,show (localBid (b:=S.toBook) s e).token s .reset =
        s.reward e - s.ny (s.v 230.475) from rfl,
        chargeFee_add_token,chargeFee,waves_size,Ink.card_duo]
      stamp_price s.weight_pos
  · exact h.script hu i hd hx

theorem read (hd : d.size ≤ cap) (l : Lot S.toBook e d m) (hx : x.Allowed s) :
    Price (ask s e + m.card*s.volume) ((scroll S s G r).read d m 0 x) := by
  by_cases f : Off S.toBook d m
  · exact (h.off hd l f x hx).mono (add_le_add_left
      (by stamp_calc s.weight_pos [base s e]) _)
  unfold Off at f
  push Not at f
  obtain ⟨i,rfl,rfl⟩ := f
  rw [two,waves_size] at hd
  refine (h.sharp_waves hd (Prim.keen_duo h.book h.stage i) hx).mono ?_
  rw [Ink.card_duo]
  stamp_price s.weight_pos

end Desk
end

/-!
# Allocating the predicted earnings

ADS jbelt. At each of the three kinds of special cells, allocate
the amount to be subtracted. For the bond, this is supposed to
include the amounts from both legs; we can do it simply by tagging
a share on each wave and integrating those shares assigned to the
cell. For a paying cell, for example, we can give a whole bond's
prediction to a single wave.

We can now prove error estimates *after* subtracting aggregated
predictions by working on the errors at individual cells.
-/

section

open ZoomCalc Pod Mint
open Det (Eligible TestSize)
open Anchor (Step)
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {b : Book} {e : ℤˣ}
variable {i : b.Wave} {d : Degree Empty} {m : Ink b.Wave}

open Classical in
/-- Finances per wave per degree and ink. -/
def share (b : Book) (e : ℤˣ) (f g h : b.Wave → KC)
    (i : b.Wave) (d : Degree Empty) (m : Ink b.Wave) :=
  if b.side i = e then
    (if d = two b i ∧ m = Ink.duo i then f i else 0) +
    (if d = ride b i ∧ m = Ink.duo i then g i else 0) +
    (if d = four b i ∧ m = quad b i then h i else 0)
  else 0

def allocation (b : Book) (e) (f g h) (d) (m) :=
  ∫ᶻ i, share b e f g h i d m ∂tabZ b.Wave

variable {cap : ℕ}

section
variable [GenericTheory]

open Classical in
theorem delta (hd : d.size ≤ cap) (hm : m.card ≤ cap) (z : KC) :
    settle b cap (fun j k => if j = d ∧ k = m then z else 0) = z :=
  (settle_single hd hm (fun _ _ _ _ h => ite_eq_right h)).trans (ite_eq_left ⟨rfl,rfl⟩)

theorem settle_share (hc : 4 ≤ cap) (f g h) :
    settle b cap (share b e f g h i) =
      if b.side i = e then f i + g i + h i else 0 := by
  unfold share
  split
  · rw [settle_add,settle_add,delta,delta,delta] <;>
      simp [hc,show 2 ≤ cap by omega,show 3 ≤ cap by omega]
  · exact settle_zero ..
end

theorem lifts_duo (b : Book) : Lifts (Ink.duo (A:=b.Wave)) :=
  ((LiftsOn.const 1).pair .id).ms_cons (((LiftsOn.const (-1)).pair .id).ms_singleton)

section
variable [Request] [Design] [Forecast] {s : Stage}
variable (v : b.Valid s)
include v

theorem lifts_two : Lifts (two b) := (lifts_duo b).post (lifts_waves v.lifts_weight)

theorem lifts_quad : Lifts (quad b) :=
  (lifts_duo b).ms_add (v.lifts_bond.post (lifts_duo b))

theorem lifts_ride : Lifts (ride b) :=
  .pi fun i => (((lifts_two v).apply i).pair v.lifts_side).standard
    (fun (n,e) => n + Degree.ofToken (.pace e) i)

theorem lifts_four : Lifts (four b) := (lifts_quad v).post (lifts_waves v.lifts_weight)

variable {f g h : b.Wave → KC} (lf : Lifts f) (lg : Lifts g) (lh : Lifts h)
include lf lg lh

theorem lifts_share :
    Lifts (fun z : b.Wave × Ink b.Wave => share b e f g h z.1 d z.2) := by
  classical
  refine ((LiftsOn.id.fst.post v.lifts_side).eq (.const _)).if_then_else
    ((LiftsOn.add ?_ ?_).add ?_) (.const _)
  · exact (((LiftsOn.const _).eq (LiftsOn.id.fst.post (lifts_two v))).and
      (LiftsOn.id.snd.eq (LiftsOn.id.fst.post (lifts_duo b)))).if_then_else
        (LiftsOn.id.fst.post lf) (.const _)
  · exact (((LiftsOn.const _).eq (LiftsOn.id.fst.post (lifts_ride v))).and
      (LiftsOn.id.snd.eq (LiftsOn.id.fst.post (lifts_duo b)))).if_then_else
        (LiftsOn.id.fst.post lg) (.const _)
  · exact (((LiftsOn.const _).eq (LiftsOn.id.fst.post (lifts_four v))).and
      (LiftsOn.id.snd.eq (LiftsOn.id.fst.post (lifts_quad v)))).if_then_else
        (LiftsOn.id.fst.post lh) (.const _)

variable [GenericTheory]
theorem lifts_allocation : Lifts (allocation b e f g h d) :=
  LiftsOn.tabInt ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (lifts_share v lf lg lh))

theorem distribute (hc : 4 ≤ cap) :
    settle b cap (allocation b e f g h) =
      ∫ᶻ i, if b.side i = e then f i + g i + h i else 0 ∂tabZ b.Wave :=
  ((integralZ_settle (fun _ _ => (lifts_share v lf lg lh).mono (Set.subset_univ _))).symm.trans
    (tabInt_congr fun _ => settle_share hc f g h))
end

variable (f g h : b.Wave → KC)

theorem alloc_zero
    (no : ∀ i, b.side i = e →
      ¬ (d = two b i ∧ m = Ink.duo i) ∧
      ¬ (d = ride b i ∧ m = Ink.duo i) ∧
      ¬ (d = four b i ∧ m = quad b i)) :
    allocation b e f g h d m = 0 := by
  refine (tabInt_congr ?_).trans (integralZ_zero _)
  intro i
  rw [share]
  split
  next hi => rw [ite_eq_right (no i hi).1, ite_eq_right (no i hi).2.1, ite_eq_right (no i hi).2.2,add_zero,add_zero]
  rfl

theorem duo_ne {i j : b.Wave} (ji : j ≠ i) : Ink.duo i ≠ Ink.duo j :=
  fun e => ji (Ink.mem_duo (i := (1,j)) |>.mp (by rw [e]; simp))

section
variable [GenericTheory]

theorem alloc_two (hi : b.side i = e) :
    allocation b e f g h (two b i) (Ink.duo i) = f i := by
  have k (j) : two b i ≠ ride b j ∧ two b i ≠ four b j :=
    ⟨mt (congrArg MI.size) (by simp),mt (congrArg MI.size) (by simp)⟩
  rw [allocation,tabInt_single i]
  · simp [share,hi,(k i).1,(k i).2,-waves_add]
  · intro j ji; simp [share,duo_ne ji,(k j).2,-waves_add]

theorem alloc_ride (hi : b.side i = e) :
    allocation b e f g h (ride b i) (Ink.duo i) = g i := by
  have k (j) : ride b i ≠ two b j ∧ ride b i ≠ four b j :=
    ⟨mt (congrArg MI.size) (by simp),mt (congrArg MI.size) (by simp)⟩
  rw [allocation,tabInt_single i]
  · simp [share,hi,(k i).1,(k i).2,-waves_add]
  · intro j ji; simp [share,duo_ne ji,(k j).2,-waves_add]

private theorem pair_int {i j : b.Wave} (ne : i ≠ j) (u : b.Wave → KC)
    (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    integralZ (tabZ b.Wave) u = u i + u j := by
  classical
  have : u = fun k => (if k = i then u i else 0) + if k = j then u j else 0 := by
    funext k
    by_cases h : k = i
    · subst k; simp [ne]
    by_cases g : k = j
    · subst k; simp [h]
    simp [hu k h g,h,g]
  conv => lhs; rw [this,integralZ_add]
  rw [tabInt_single i (fun k h => ite_eq_right h),
    tabInt_single j (fun k h => ite_eq_right h), ite_eq_left rfl, ite_eq_left rfl]

variable [Request] [Design] [Forecast] {s : Stage}
theorem alloc_quad (v : b.Valid s) (hi : b.side i = e) :
    allocation b e f g h (four b i) (quad b i) = h i + h (b.bond i) := by
  have k (j) : four b i ≠ two b j ∧ four b i ≠ ride b j :=
    ⟨mt (congrArg MI.size) (by simp),mt (congrArg MI.size) (by simp)⟩

  unfold allocation share
  simp only [(k _).1,(k _).2,false_and,↓reduceIte, add_zero,zero_add]
  rw [pair_int (v.bond_ne i).symm]
  · have side : b.side (b.bond i) = e := (congrArg Weight.side (v.weight_bond i)).trans hi
    have q : quad b i = quad b (b.bond i) := by rw [quad,quad,v.bond_bond,add_comm]
    rw [ite_eq_left hi,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left side,ite_eq_left ⟨congrArg (waves b) q,q⟩]
  · intro j ji jb
    have n : quad b i ≠ quad b j := by
      intro eq
      have : (1,j) ∈ quad b i := by rw [eq]; simp [quad]
      simp [quad,ji,jb] at this
    simp [n]
end

/-! ## Error accounting -/

theorem lot_two (hi : b.side i = e) : Lot b e (two b i) (Ink.duo i) :=
  ⟨absent _ _ _ (by simp),fun z => by
    have := congrArg Multiset.card z; simp at this,
    Ink.word_duo _,fun a ha => by rw [Ink.mem_duo.mp ha,hi]⟩

theorem lot_ride (hi : b.side i = e) : Lot b e (ride b i) (Ink.duo i) :=
  ⟨by simpa [ride, MI.basis] using (lot_two hi).shift,
    (lot_two hi).ne,(lot_two hi).bal,(lot_two hi).side⟩

variable [Request] [Design] [Forecast] {s : Stage}

theorem lot_quad (v : b.Valid s) (hi : b.side i = e) : Lot b e (four b i) (quad b i) := by
  have hb : b.side (b.bond i) = e := (congrArg Weight.side (v.weight_bond i)).trans hi
  exact ⟨absent _ _ _ (by simp), fun z => by have := congrArg Multiset.card z; simp at this,
    by simp [quad], fun a ha => (Multiset.mem_add.mp ha).elim
      ((lot_two hi).side a) ((lot_two hb).side a)⟩

abbrev Reading (b : Book) := Degree Empty → Ink b.Wave → Beat → KC

abbrev lotPrice (s : Stage) (p : ℝ) (j : ℕ) := p + j*s.volume

structure Accounts (b : Book) (s : Stage) (e : ℤˣ) (cap : ℕ) (x : Reading b)
    (p : ℝ) (f g h : b.Wave → KC) : Prop where
  cellwise : Cellwise b cap (fun d m => b.foil e d m * x d m (0 - b.cue m))
  lf : Lifts f
  lg : Lifts g
  lh : Lifts h
  pair (i : b.Wave) : b.side i = e →
    Price (lotPrice s p 2) (x (two b i) (Ink.duo i) 0 - f i)
  speed (i : b.Wave) : b.side i = e →
    Price (lotPrice s p 2) (x (ride b i) (Ink.duo i) 0 - g i)
  bond (i : b.Wave) : b.side i = e →
    Price (lotPrice s p 4) (x (four b i) (quad b i) 0 - (h i + h (b.bond i)))
  tail (d : Degree Empty) (m : Ink b.Wave) : d.size ≤ cap → Lot b e d m → Tail b d m →
    Price (lotPrice s p m.card) (x d m 0)

variable {f g h}
variable {p : ℝ} {x : Reading b} [GenericTheory]

theorem Accounts.price (hs : s.Valid) (v : b.Valid s) (hc : 4 ≤ cap)
    (a : Accounts b s e cap x p f g h) :
    Price p (settle b cap (fun d m => b.foil e d m * x d m (0 - b.cue m)) -
      ∫ᶻ i, if b.side i = e then f i + g i + h i else 0 ∂tabZ b.Wave) := by
  rw [← distribute v a.lf a.lg a.lh hc, ← settle_sub]
  refine price_settle v.toStructural
    (fun _ hd => (a.cellwise _ hd).sub ((lifts_allocation v a.lf a.lg a.lh).mono
      (Set.subset_univ _))) ?_
  intro d hd m _
  dsimp only
  by_cases z : b.foil e d m = 0
  · rw [alloc_zero,z,zero_mul,sub_zero]
    · exact .zero
    intro i hi
    refine ⟨?_,?_,?_⟩ <;> rintro ⟨rfl,rfl⟩
    · exact one_ne_zero ((lot_two hi).foil.symm.trans z)
    · exact one_ne_zero ((lot_ride hi).foil.symm.trans z)
    · exact one_ne_zero ((lot_quad v hi).foil.symm.trans z)
  have l := lot z
  rw [l.foil,one_mul,v.cue_of_word_zero hs l.bal,sub_zero]
  by_cases off : ∀ i, d = two b i → m ≠ Ink.duo i
  case neg =>
    push Not at off
    obtain ⟨i,rfl,rfl⟩ := off
    have hi : b.side i = e := l.side (1,i) (by simp)
    rw [alloc_two _ _ _ hi]
    exact a.pair i hi
  by_cases speed : ∀ i, d = ride b i → m ≠ Ink.duo i
  case neg =>
    push Not at speed
    obtain ⟨i,rfl,rfl⟩ := speed
    have hi : b.side i = e := l.side (1,i) (by simp)
    rw [alloc_ride _ _ _ hi]
    exact a.speed i hi
  by_cases bond : ∀ i, d = four b i → m ≠ quad b i
  case neg =>
    push Not at bond
    obtain ⟨i,rfl,rfl⟩ := bond
    have hi : b.side i = e := l.side (1,i) (by simp [quad])
    rw [alloc_quad _ _ _ v hi,card_quad]
    exact a.bond i hi
  rw [alloc_zero _ _ _ (fun i _ =>
    ⟨fun h => off i h.1 h.2,fun h => speed i h.1 h.2,fun h => bond i h.1 h.2⟩),sub_zero]
  exact a.tail d m hd l ⟨off,speed,bond⟩

theorem single_rate (hs : s.Valid) (v : b.Valid s) (hc : 4 ≤ cap) (x : Reading b)
    (cell : Cellwise b cap (fun d m => b.foil e d m * x d m (0 - b.cue m)))
    (lf : Lifts f) (pair : ∀ i, b.side i = e →
      Price (lotPrice s p 2) (x (two b i) (Ink.duo i) 0 - f i))
    (off : ∀ (d : Degree Empty) m, d.size ≤ cap → Lot b e d m → Off b d m →
      Price (lotPrice s p m.card) (x d m 0)) :
    Price p (settle b cap (fun d m => b.foil e d m * x d m (0 - b.cue m)) -
      ∫ᶻ i, if b.side i = e then f i else 0 ∂tabZ b.Wave) := by
  have a : Accounts b s e cap x p f 0 0 := by
    refine ⟨cell,lf,.const 0,.const 0,pair,fun i hi => ?_,fun i hi => ?_,
      fun d m hd l g => off d m hd l g.off⟩
    · rw [Pi.zero_apply,sub_zero]
      refine off _ _ (by rw [size_ride]; omega) (lot_ride hi) ?_
      intro j eq
      have := congrArg MI.size eq
      simp at this
    · rw [Pi.zero_apply,Pi.zero_apply,add_zero,sub_zero,← card_quad b i]
      refine off _ _ (by rwa [size_four]) (lot_quad v hi) ?_
      intro j eq
      have := congrArg MI.size eq
      rw [size_four,size_two] at this
      contradiction
  simpa only [Pi.zero_apply,add_zero] using a.price hs v hc

end

/-!
# Balanced onset

ADS jbelt. Proof of the economics on the preferred affine slice.
Here we handle the jumps, flux and payments. We use

* the cold angular law on a pair (after scaling);
* exact pair, bond and pair-speed scaling and primitive
  response formulas;
* comparisons with the actual bias by Taylor expansion at the
  tuned note;
* the raw price estimates (`Scrip`) away from predictions.
-/

section

open ZoomCalc Soft Pod Mint
open Det (Eligible TestSize)
open Anchor (Step)
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

variable [Request] [Design] [Forecast] {s : Stage} {e : ℤˣ}

variable {S : Seats} {G : Rest} {t : Step} {cap : ℕ}

namespace Desk

variable {r : Row S.toBook} (h : Desk S s G t e cap r)
include h

variable {i : S.Wave}

/-! ## Taylors -/

theorem play (i) : Mode.Playing s (s.keys G) (S.heard s G i) :=
  h.board.playing (h.stock.fresh i).toTuned

theorem sign (i) : (S.heard s G i).q / |(S.heard s G i).q| = 1 := by
  have q : 0 < (S.heard s G i).q := by
    have := congrArg Reed.q (h.rates.reed i)
    exact lt_of_lt_of_eq (h.book.q_pos i) this.symm
  rw [abs_of_pos q,div_self q.ne']

theorem bias (hi : S.side i = e) : Price (speed s e) (S.bias s G i) :=
  (h.stock.price_bias i).mono (by rw [hi]; stamp_price s.weight_pos)

theorem spread (hi : S.side i = e) :
    Price (2 * speed s e - s.pinLoss) ((s.keys G).d (S.heard s G i) - S.bias s G i) := by
  have p := (h.play i).taylor (h.bias hi)
  rwa [h.sign,one_mul] at p

theorem slope (hi : S.side i = e) :
    Price (speed s e - s.pinLoss) ((s.keys G).d' (S.heard s G i) - 1) := by
  have p := (h.play i).derivative (h.bias hi)
  rwa [h.sign] at p

omit h in
theorem speed_plus : s.reward e ≤ 2*speed s e - s.pinLoss := by
  unfold speed
  rw [port]
  stamp_calc s.weight_pos [base s e]

theorem price_d (hi : S.side i = e) : Price (speed s e) ((s.keys G).d (S.heard s G i)) := by
  rw [← sub_add_cancel ((s.keys G).d _) (S.bias s G i)]
  exact ((h.spread hi).mono ((show speed s e ≤ _ by
      unfold speed; rw [port]; stamp_price s.weight_pos).trans speed_plus)).add (h.bias hi)

/-! ## Scaling at the prediction cells -/

theorem two_le : 2 ≤ cap := le_trans (by decide) h.room

theorem three_le : 3 ≤ cap := le_trans (by decide) h.room

theorem duo_le (i) : (Ink.duo (i:S.Wave)).card ≤ s.shelves :=
  h.two_le.trans h.max

theorem quad_le (i) : (quad S.toBook i).card ≤ s.shelves := by
  rw [card_quad]; exact h.slot

theorem ride_le (i) : (ride S.toBook i).size ≤ s.shelves := by
  rw [size_ride]; exact h.three_le.trans h.max

theorem pair (i) : Prim.Pair (S.scene s G) i := h.responses.pair i

theorem quartet (i) : Prim.Quartet (S.scene s G) i :=
  h.responses.quartet h.stock.fresh h.scale h.stock.pairs i

abbrev rate (r : Row S.toBook) (i : S.Wave) := r.pace i 0

variable [ColdTheory]

theorem lifts_rate : Lifts (rate r) :=
  (LiftsOn.id.pair (.const 0)).post h.row.lifts_pace

theorem lifts_power : Lifts r.power :=
  ((((LiftsOn.const _).pair .id).pair (.const 0)).post h.row.lifts_strike).mul
    ((((LiftsOn.const _).pair .id).pair (.const 0)).post h.row.lifts_strike)

theorem duo_scale (i) :
    Proportional s ((S.scene s G).brew (sandbox S.toBook)) (scroll S s G r)
      (two S.toBook i) (Ink.duo i) 0 (r.power i) := by
  rw [← onset_duo]
  exact h.scene.pure_strikes h.row h.fund.dc.strike (h.duo_le i) _

theorem quad_scale (i) :
    Proportional s ((S.scene s G).brew (sandbox S.toBook)) (scroll S s G r)
      (four S.toBook i) (quad S.toBook i) 0 (r.power i * r.power (S.bond i)) := by
  rw [← onset_duo, ← onset_duo, ← onset_add]
  exact h.scene.pure_strikes h.row h.fund.dc.strike (h.quad_le i) _

theorem speed_scale (i) :
    Proportional s ((S.scene s G).brew (sandbox S.toBook (rate r))) (scroll S s G r)
      (ride S.toBook i) (Ink.duo i) 0 (r.power i) := by
  let k (f) : Scale S.toBook := ⟨f,1,0,0,0⟩
  let c := fun a => r.strike a 0
  have hc : Lifts c := (LiftsOn.id.pair (.const _)).post h.row.lifts_strike
  have hp := ((h.scene.sandbox_sound h.lifts_rate).natural _ (Ink.duo i) 0
    (h.ride_le i)).scale (k c) hc
  have hp' := (h.sound.natural _ (Ink.duo i) 0 (h.ride_le i)).scale (k 1) (.const _)
  have eq : (k c).act (sandbox S.toBook (rate r)) = (k 1).act r := by
    apply Row.ext
    · funext a j
      simp only [k, Scale.act, sandbox, Pi.smul_apply, smul_eq_mul,Pi.one_apply,one_mul,c]
      split
      · subst j; rw [mul_one]
      rw [mul_zero]
      exact (not_not.mp (mt (h.fund.dc.strike _ _) ‹_›)).symm
    · funext a j
      simp only [k, Scale.act, sandbox, Pi.one_apply, one_smul]
      split
      · subst j; rfl
      exact (not_not.mp (mt (h.fund.dc.pace _ _) ‹_›)).symm
    all_goals simp [k,Scale.act]
  have prod (f) : (k f).prod (ride S.toBook i) (Ink.duo i) =
      ((Ink.duo i).map f).prod := by
    rw [Scale.prod,Finset.prod_eq_one,mul_one]
    · intro a _
      rcases eq_or_ne ((k f).token a) 1 with e|e
      · rw [e,one_pow]
      rw [ride,two,Degree.grade_add,Pi.add_apply,absent _ _ _ (by rintro _ rfl;exact e rfl),
        Degree.grade_ofToken, MI.basis_ne (by rintro rfl; exact e rfl), zero_add, pow_zero]
  rw [eq,prod,show ((Ink.duo i).map c).prod = _ from onset_duo r i] at hp
  rw [prod,show ((Ink.duo i).map (1 : Atom S.toBook → KC)).prod = 1 by simp [Ink.duo,Multiset.insert_eq_cons]] at hp'
  exact hp.of_join hp'

/-! ## Jump prices -/

theorem duo_pad (i) :
    Pad (s.fy s.b') ((scroll S s G r).jump (two S.toBook i) (Ink.duo i) 0) := by
  have side (a) (ha : a ∈ Ink.duo i) : S.side a.2 = S.side i :=
    congrArg S.side (Ink.mem_duo.mp ha)
  rw [(h.duo_scale i).jump]
  refine Pad.smul (h.scene.standard.angle (sandbox_dc _ _) h.stock.reserveWF _
    (by stamp_price s.weight_pos) le_rfl (h.calm.thin_min h.stage)
    ⟨_, _, le_rfl, Awake.zero, (penF_zero _).symm⟩ _ _ _
    (by rw [waves_size]; exact h.duo_le i) (slim _ _)
    ⟨h.duo_le i,Ink.word_duo i,?_⟩) _
  rcases Int.units_eq_one_or (S.side i) with g|g
  · exact .inr ⟨fun a ha => (side a ha).trans g,Multiset.countP_le_card ..⟩
  · exact .inl ⟨fun a ha => (side a ha).trans g,
      (Multiset.countP_le_card ..).trans (by simp)⟩

theorem duo_high [Fourier] (i) {a} (ha : a ∉ LowMark s) :
    (scroll S s G r).jump (two S.toBook i) (Ink.duo i) 0 a = 0 := by
  obtain ⟨pos,k⟩ := Fourier.spool_spec h.stage
  have l : |(Soft.spool s).val| ≤ |a.key.val| := by
    rw [abs_of_pos pos, ← a.key.val_abs]
    exact le_of_not_ge ha
  by_contra n
  exact (((h.duo_pad i).freq a n).le (k.low.of_abs_le l)).not_gt (by stamp_price s.weight_pos)

section
variable [GenericTheory]

theorem jump [BookTheory] :
    Price (ask s e) ((S.portion s G e cap r).jump 0) := by
  intro a
  refine h.ticket.price (foil_cell h.book) 0 (p:=.jump a) trivial ?_
  intro d hd m ne _ _
  have l := lot ne
  rw [l.foil,one_mul,h.book.cue_of_word_zero h.stage l.bal,sub_zero]
  exact h.read hd l trivial

theorem high [Fourier] {a} (ha : a ∉ LowMark s) :
    Price (coarse s e) ((S.portion s G e cap r).jump 0 a) := by
  refine h.ticket.price (foil_cell h.book) 0 (p:=.jump a) trivial ?_
  intro d hd m ne _ _
  have l := lot ne
  rw [l.foil,one_mul,h.book.cue_of_word_zero h.stage l.bal,sub_zero]
  by_cases f : Off S.toBook d m
  · exact (h.off hd l f (.jump a) trivial).mono (add_le_add_left (by stamp_price s.weight_pos) _)
  unfold Off at f
  push Not at f
  obtain ⟨i,rfl,rfl⟩ := f
  change Price _ ((scroll S s G r).jump _ _ 0 a)
  rw [h.duo_high i ha]
  exact .zero

/-! ## Flux -/

theorem flux {l} (hl : Rot s S.toBook l) :
    Price (coarse s e) (S.fluxError s G e cap r l) := by
  let x d m j := (scroll S s G r).ww d m j l
  refine single_rate h.stage h.book h.room x
    (h.ticket.cellwise (foil_cell h.book) 0 hl)
    (h.lifts_power.mul hl.lifts.ofK) ?_ ?_
  · intro i hi
    dsimp only [x]
    rw [(h.duo_scale i).ww hl, two, (h.pair i).ww hl,← mul_sub, ← KC.ofK_sub,
      ← mul_sub_one]
    refine ((h.fund.power_all i).mul ((hl.price i).mul (h.slope hi)).ofK).mono ?_
    unfold speed
    rw [port]
    stamp_price s.weight_pos
  · intro d m hd lot f
    exact (h.off hd lot f (.ww l) hl).mono (add_le_add_left (by stamp_price s.weight_pos) _)

end

/-! ## Payments -/

variable {a : Atom S.toBook}

theorem duo_pay (i) (o) :
    (scroll S s G r).pay (two S.toBook i) (Ink.duo i) 0 (o,i) =
      r.power i * ((s.keys G).d (S.heard s G i) : KC) := by
  rw [(h.duo_scale i).pay]
  exact congrArg _ ((h.pair i).payment o)

theorem speed_pay (i) (o) :
    (scroll S s G r).pay (ride S.toBook i) (Ink.duo i) 0 (o,i) =
      r.power i * (r.pace i 0 * (s.keys G).d' (S.heard s G i)) := by
  rw [(h.speed_scale i).pay]
  exact congrArg _ (((h.pair i).speed _ h.lifts_rate).1 o)

theorem away {d : Degree Empty} {m} (hd : d.size ≤ cap) (absent : a ∉ m) :
    (scroll S s G r).pay d m 0 a = 0 :=
  not_not.mp (fun ne => absent ((h.ticket.harvest d hd).pay _ _ _ ne).1)

theorem pair_pay_price (hi : S.side i = e) :
    Price (gross s e) ((scroll S s G r).pay (two S.toBook i) (Ink.duo i) 0) := by
  rintro ⟨o,j⟩
  by_cases n : j = i
  · subst j
    rw [h.duo_pay]
    refine ((h.fund.power_all i).mul (h.price_d hi).ofK).mono ?_
    unfold speed
    rw [port]
    stamp_price s.weight_pos
  rw [h.away (by rw [size_two]; exact h.two_le) (mt Ink.mem_duo.mp n)]
  exact .zero

theorem pay_pair (hi : S.side a.2 = e) :
    Price (lotPrice s (fine s e) 2)
      ((scroll S s G r).pay (two S.toBook a.2) (Ink.duo a.2) 0 a -
        r.power a.2 * S.bias s G a.2) := by
  rw [h.duo_pay a.2 a.1,← mul_sub, ← KC.ofK_sub]
  exact ((h.fund.power_all a.2).mul ((h.spread hi).mono speed_plus).ofK).mono
    (by stamp_price s.weight_pos)

theorem pay_speed (hi : S.side a.2 = e) :
    Price (lotPrice s (fine s e) 2)
      ((scroll S s G r).pay (ride S.toBook a.2) (Ink.duo a.2) 0 a -
        r.power a.2 * r.pace a.2 0) := by
  rw [h.speed_pay a.2 a.1,← mul_sub, ← mul_sub_one, ← KC.ofK_one, ← KC.ofK_sub]
  exact ((h.fund.power_all a.2).mul
    ((h.fund.pace _ hi).mul (h.slope hi).ofK)).mono
    (by stamp_calc s.weight_pos [speed_plus (s:=s) (e:=e)])

theorem pay_quad (a) :
    Price (lotPrice s (fine s e) 4)
      ((scroll S s G r).pay (four S.toBook a.2) (quad S.toBook a.2) 0 a -
        r.power a.2 * (S.swapRate s G a.2 • r.power (S.bond a.2))) := by
  rw [(h.quad_scale a.2).pay, KC.smul_def, mul_comm (S.swapRate s G a.2 : KC),
    ← mul_assoc _ _ (S.swapRate s G a.2 : KC), ← mul_sub]
  exact (((h.fund.power_all _).mul (h.fund.power_all _)).mul
    ((h.quartet a.2).payment a (by simp))).mono (by stamp_price s.weight_pos)

theorem pay [BookTheory] [GenericTheory] (ha : S.side a.2 = e) :
    Price (fine s e) (remainder S s G e cap r a) := by
  classical
  let spike (z : KC) (i) := if a.2 = i then r.power a.2 * z else 0
  have lift z : Lifts (spike z) :=
    ((LiftsOn.const _).eq .id).if_then_else (.const _) (.const _)
  let x d m j := (scroll S s G r).pay d m j a
  have ac : Accounts S.toBook s e cap x (fine s e)
      (spike (S.bias s G a.2)) (spike (r.pace a.2 0))
      (spike (S.swapRate s G a.2 • r.power (S.bond a.2))) := by
    refine ⟨h.ticket.cellwise (foil_cell h.book) 0 (p:=.pay a) trivial, lift _,lift _,lift _,
      fun i _ => ?_,fun i _ => ?_,fun i _ => ?_, fun _ _ hd l g =>
        (h.tail hd l g (.pay a) trivial).mono (add_le_add_left (by stamp_price s.weight_pos) _)⟩
    · dsimp only [spike,x]
      split
      · subst i; exact h.pay_pair ha
      rw [h.away (by rw [size_two]; exact h.two_le) (mt Ink.mem_duo.mp ‹_›),sub_zero]
      exact .zero
    · dsimp only [spike,x]
      split
      · subst i; exact h.pay_speed ha
      rw [h.away (by rw [size_ride]; exact h.three_le) (mt Ink.mem_duo.mp ‹_›),sub_zero]
      exact .zero
    · dsimp only [spike,x]
      split
      · subst i
        rw [ite_eq_right (h.book.bond_ne _).symm,add_zero]
        exact h.pay_quad a
      rw [zero_add]
      split
      next e =>
        have q : quad S.toBook i = quad S.toBook a.2 := by
          rw [e,quad,quad,h.book.bond_bond,add_comm]
        rw [four,q]
        exact h.pay_quad a
      next n n' =>
        rw [h.away (by rw [size_four]; exact h.room) (by simp [quad,n,n']),sub_zero]
        exact .zero
  have p := ac.price h.stage h.book h.room
  rw [tabInt_single a.2 _] at p
  · simp only [spike, ite_eq_left ha, ↓reduceIte, ← mul_add] at p
    exact p
  · intro i hi; simp [spike,hi.symm]

end Desk
end

/-!
# Tested readings at balance

ADS jbelt. After the payments, take the tests on the balanced
earnings. With counterterms, the pair term is accurately predicted
by the frequency response. And on sized tests, even to fine
accuracy, the next correction needed is just the swap reaction
on bonds.

This finishes the price list via the polynomial argument.
-/

open ZoomCalc Soft Pod Mint
open Det (Eligible TestSize)
open Anchor (Step)
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

variable [Request] [Design] [Forecast] {s : Stage} {e : ℤˣ}

variable {S : Seats} {G : Rest} {t : Step} {cap : ℕ}

namespace Desk

variable {r : Row S.toBook} (h : Desk S s G t e cap r)
include h

variable {i : S.Wave} {v : Ribbon}

omit h in
abbrev testPay (s : Stage) := s.ny (-0.000005)

/-- Calibration of tested pair at unit amplitudes. -/
theorem response (hv : Eligible s 0 v) (pv : Price (testPay s) v)
    (hi : S.side i = e) :
    Price (s.reward e)
      ((S.scene s G).tested (Ink.duo i) v - S.response s G v i) := by
  have ti := Prim.testIn hv
  have f := h.rules.stationary h.calm ti
  have n := h.board.insertions.note f.reg f.flo.still (h.stock.fresh i).toTuned
  have p := n.taylor (h.bias hi) (fun X _ => (h.rules.tools.linear h.calm).price ti pv X)
  rw [show (s.keys G).reed (S.heard s G i) = _ from h.rates.reed i] at p
  rw [(h.pair i).tested ti]
  refine p.mono ?_
  unfold speed
  rw [port]
  stamp_calc s.weight_pos [base s e]

variable [ColdTheory]

theorem lifts_pay {d} (hd : (d : Degree Empty).size ≤ cap) (m) :
    Lifts ((scroll S s G r).pay d m 0) :=
  ((LiftsOn.const _).pair ((LiftsOn.const _).pair .id)).post
    (h.ticket.harvest d hd).lifts_pay

variable [RoundKit] [GenericTheory]

theorem two_test (hv : Eligible s 0 v) (pv : Price (testPay s) v)
    (hi : S.side i = e) :
    Price (lotPrice s (fine s e) 2)
      ((scroll S s G r).tested s G (two S.toBook i) (Ink.duo i) 0 v -
        r.power i * S.response s G v i) := by
  rw [(h.duo_scale i).tested G (h.scene.splash_pad (h.duo_le i)).padded hv.pad.padded,← mul_sub]
  exact ((h.fund.power_all i).mul (h.response hv pv hi)).mono (by stamp_price s.weight_pos)

/-- Without counterterm: still good to coarse price on ordinary tests. -/
theorem omega_two (hv : Eligible s 0 v) (pv : Price 0 v)
    (hi : S.side i = e) :
    Price (lotPrice s (coarse s e) 2)
      (omega ((scroll S s G r).jump (two S.toBook i) (Ink.duo i) 0) v -
        r.power i * S.response s G v i) := by
  have p := h.two_test hv (pv.mono (by stamp_price s.weight_pos)) hi
  rw [Pod.Tree.tested,Book.tested,tone,zero_add,
    h.book.cue_of_word_zero h.stage (Ink.word_duo _), Prod.fst_zero,ite_eq_left rfl,add_sub_right_comm] at p
  have c := h.rules.counter_price h.calm (Prim.testIn hv) pv
    (h.lifts_pay (by rw [size_two]; exact h.two_le) _) (h.pair_pay_price hi)
  simpa only [add_sub_cancel_right] using
    (p.mono (show lotPrice s (coarse s e) 2 ≤ _ by stamp_price s.weight_pos)).sub
      (c.mono (by stamp_price s.weight_pos))

theorem symplectic (hv : Eligible s 0 v) (pv : Price 0 v) :
    Price (coarse s e) (S.omegaError s G e cap r v) := by
  let x d m j := omega ((scroll S s G r).jump d m j) v
  have mask := foil_cell (e:=e) (cap:=cap) h.book
  have tally : omega ((S.portion s G e cap r).jump 0) v = _ :=
    h.ticket.omega_tally mask 0 hv.pad.padded
  rw [Seats.omegaError,tally]
  refine single_rate h.stage h.book h.room x
    (h.ticket.cellwise_omega mask 0 hv.pad.padded)
    (h.lifts_power.mul (h.stock.lifts_response v hv)) (fun _ => h.omega_two hv pv) ?_

  intro d m hd l off
  exact (omega_price ((h.ticket.harvest d hd).jump m 0) hv.pad.padded
    (by stamp_price s.weight_pos) (fun a => h.off hd l off (.jump a) trivial) pv).mono
      (by stamp_price s.weight_pos)

theorem ride_test (hv : Eligible s 0 v) (pv : Price (testPay s) v)
    (hi : S.side i = e) :
    Price (lotPrice s (fine s e) 2)
      ((scroll S s G r).tested s G (ride S.toBook i) (Ink.duo i) 0 v) := by
  have pad := (((h.scene.sandbox_sound h.lifts_rate).harvest
    (h.ride_le i)).jump (Ink.duo i) 0).padded
  have eq : ((S.scene s G).brew (sandbox S.toBook (rate r))).tested s G
      (ride S.toBook i) (Ink.duo i) 0 v = _ :=
    ((h.pair i).speed _ h.lifts_rate).2 v (Prim.testIn hv)
  rw [(h.speed_scale i).tested G pad hv.pad.padded,eq]
  refine ((h.fund.power_all i).mul ((h.fund.pace i hi).mul
    ((h.pair i).speed_price (Prim.testIn hv) pv (h.bias hi)))).mono ?_
  unfold speed
  rw [port]
  stamp_calc s.weight_pos [base s e]

abbrev share (S : Seats) (s : Stage) (G : Rest) (r : Row S.toBook) (v : Ribbon) (i) :=
  r.power i * (S.swapRate s G i • (r.power (S.bond i) * S.reaction s G v i / 2))

theorem quad_test (hv : Eligible s 0 v) (tv : TestSize s G 0 v) (i) :
    Price (lotPrice s (fine s e) 4)
      ((scroll S s G r).tested s G (four S.toBook i) (quad S.toBook i) 0 v -
        (share S s G r v i + share S s G r v (S.bond i))) := by
  have eq : share S s G r v i + share S s G r v (S.bond i) =
      r.power i * r.power (S.bond i) * (S.swapRate s G i • S.reaction s G v i) := by
    rw [share, share, h.book.bond_bond,h.bond_reaction,Book.swapRate,Book.swapRate,
      h.rates.swap_bond]
    simp only [KC.smul_def]
    ring
  rw [(h.quad_scale i).tested G (h.scene.splash_pad (h.quad_le i)).padded hv.pad.padded,
    eq,← mul_sub]
  exact (((h.fund.power_all i).mul (h.fund.power_all _)).mul ((h.quartet i).tested hv tv)).mono
    (by stamp_price s.weight_pos)

variable [BookTheory] [ModeTheory] [Test] [IntegrationTheory]

theorem tested (hv : Eligible s 0 v) (tv : TestSize s G 0 v) :
    Price (fine s e) (S.testError s G e cap r v) := by
  let x d m j := (scroll S s G r).tested s G d m j v
  have ti := Prim.testIn hv
  have mask := foil_cell (e:=e) (cap:=cap) h.book
  have a : Accounts S.toBook s e cap x (fine s e)
      (fun i => r.power i * S.response s G v i) 0 (share S s G r v) := by
    refine ⟨h.ticket.cellwise_tested mask h.calm 0 hv.pad.padded (fun _ => ti),
      h.lifts_power.mul (h.stock.lifts_response v hv),.const _,?_,
      fun _ => h.two_test hv tv.price,fun i hi => ?_,fun i _ => h.quad_test hv tv i,?_⟩
    · unfold share
      simp only [div_eq_mul_inv]
      exact h.lifts_power.mul (h.rates.lifts_swap.smul (((h.book.lifts_bond.post h.lifts_power).mul
        (h.lifts_reaction hv)).mul (.const _)))
    · rw [Pi.zero_apply,sub_zero]
      exact h.ride_test hv tv.price hi
    · intro d m hd l g
      exact (h.rules.tested_price h.calm ((h.ticket.harvest d hd).jump m 0).padded
        (h.lifts_pay hd m) ti.pad (fun _ => ti)
        (fun _ => h.tail hd l g (.jump _) trivial)
        (fun _ => h.tail hd l g (.pay _) trivial) tv.price).mono (by stamp_price s.weight_pos)
  rw [Seats.testError]
  have tally := h.ticket.tested_tally mask h.calm 0 hv.pad.padded (fun _ => ti)
  change S.tested s G 0 ((S.portion s G e cap r).jump 0) ((S.portion s G e cap r).pay 0) v = _
    at tally
  rw [tally]
  simpa only [x,share,Pi.zero_apply,add_zero,← mul_add] using a.price h.stage h.book h.room

variable [Fourier] [Det.Temper] [Det.TemperLaw]

theorem tags : Tags S s G e cap r :=
  ⟨h.jump,fun _ => h.high,fun _ => h.flux,fun _ => h.symplectic,
    fun _ => h.pay,fun _ hv tv => h.tested hv (Det.TemperLaw.size h.stage h.calm hv tv)⟩

end Desk

theorem Bank.priceList [ColdTheory] [RoundKit] [GenericTheory]
    [BookTheory] [ModeTheory] [Test] [IntegrationTheory] [Fourier] [Det.Temper] [Det.TemperLaw]
    (h : Bank S s G t) : S.PriceList s G :=
  Office.priceList fun _ _ lo hi => ⟨⟨h.scene,lo,hi⟩,fun hr => Desk.tags ⟨h,lo,hi,hr⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
