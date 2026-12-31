module
public import OAI.Geometry.Langlands.EF.Assembly.Manifest
public import OAI.Geometry.Langlands.EF.Assembly.Balance.Volume
public import OAI.Geometry.Langlands.EF.TCGrid.Transport

/-! Capacity and injection bounds for scheduling a manifest. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

lemma high_succ (s : Scale) : high s + 1 = classes s := by unfold high classes; omega

private lemma cap_eq (s : Scale) (j) : cap s j = cap s 0 * 2^j := by simp [cap]

lemma size_mono (s : Scale) : Monotone (size s) := by
  intro j k h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

lemma size_le_max (j : Fin (classes s)) : size s j ≤ maxSize s :=
  size_mono s (by have := high_succ s; omega)

lemma tier_exists (s : Scale) (n : ℕ) :
    ∃ j, n ≤ size s j ∨ j = high s :=
  ⟨high s, .inr rfl⟩

def tier (s : Scale) (n : ℕ) := Nat.find (tier_exists s n)

lemma tier_bound (s : Scale) (n : ℕ) : tier s n < classes s := by
  rw [← high_succ]
  exact Nat.lt_succ_of_le (Nat.find_min' (tier_exists s n) (.inr rfl))

lemma tier_size {n} (h : n ≤ maxSize s) : n ≤ size s (tier s n) :=
  (Nat.find_spec (tier_exists s n)).elim id (fun e => by rw [tier,e]; exact h)

private lemma tpos (s : Scale) : 0 < s.T := by rw [s.T_eq]; exact Nat.two_pow_pos _

namespace Weather

variable (w : Weather s B g)

def roster (w : Weather s B g) : Workers s ≃ Fin s.T :=
  (TCGrid.seq _).trans (finCongr w.workers)

include w

private lemma exact_size (j) : size s j * s.Q = cap s j :=
  Nat.div_mul_cancel (by rw [cap_eq]; exact dvd_mul_of_dvd_left w.cap_dvd _)

private lemma double (j) : size s (j+1) = 2 * size s j := by
  apply Nat.eq_of_mul_eq_mul_right w.q_pos
  rw [exact_size w, mul_assoc, exact_size w]
  simp only [cap, pow_succ]
  ac_rfl

private lemma tier_le {n} (h : size s 0 ≤ n) : size s (tier s n) ≤ 2*n := by
  cases he : tier s n with
  | zero => omega
  | succ j =>
    rw [w.double]
    have m := Nat.find_min (tier_exists s n) (show j < tier s n from he.symm ▸ Nat.lt_succ_self j)
    omega

private lemma fits_count (j) (q : ℕ)
    (h : q * size s j ≤ 2 * (B * slots s)) : q ≤ count s j := by
  have p : 0 < cap s j := by rw [cap_eq]; exact Nat.mul_pos w.cap_pos (Nat.two_pow_pos _)
  apply (Nat.le_div_iff_mul_le p).mpr
  rw [← w.exact_size j, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans w.room

end Weather

namespace Manifest
open TCGrid Finset

variable (u : Manifest s B)

def job : Balance (Ticket s) :=
  ⟨fun x => x.1.val, u.bin, s.T^5⟩

def station (v : Node s) : ℕ := u.job.assign (s.n^10) v

lemma station_lt (v : Node s) : u.station v < s.T := by
  rw [s.T_eq]
  exact u.job.assign_lt _ _

def kind (v : Node s) : ℕ := tier s (u.demand v)

def storeKey (v : Node s) : ℕ := Nat.pair (u.station v) (u.kind v)

def wireKey (x : Ticket s) : ℕ := Nat.pair (u.bin x) (u.station x.1)

private lemma batch_bound (r) : #{x | u.job.rank x = r} ≤ maxSize s := by
  have : #{x | u.job.rank x = r} ≤ #(univ : Finset (Fin (maxSize s))) :=
    card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      (fun _ hx _ hy => Prod.ext (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)))
  simpa using this

private lemma ticket_of_bin {x : Ticket s} {b} (hb : b < B) (hx : u.bin x = b) :
    ∃ c, u.ticket x = some (⟨b,hb⟩,c) ∧ u.col x = c.val := by
  rw [bin] at hx
  unfold col
  revert hx
  cases u.ticket x with
  | none => exact fun hx => False.elim (hb.ne hx.symm)
  | some c => exact fun hx => ⟨_, congrArg some (Prod.ext (Fin.ext hx) rfl), rfl⟩

namespace Valid

variable {u} (h : u.Valid)
include h

private lemma pop {b} (hb : b < B) : #{x | u.job.key x = b} ≤ src s := by
  rw [← card_range (src s)]
  refine card_le_card_of_injOn u.col ?_ ?_
  · intro x hx
    obtain ⟨c,_,e⟩ := u.ticket_of_bin hb (mem_filter.mp hx).2
    exact mem_range.mpr (e.symm ▸ c.isLt)
  · intro x hx y hy eq
    obtain ⟨c,t,e⟩ := u.ticket_of_bin hb (mem_filter.mp hx).2
    obtain ⟨d,t',e'⟩ := u.ticket_of_bin hb (mem_filter.mp hy).2
    rw [e,e'] at eq
    exact h.unique _ _ _ t ((Fin.ext eq).symm ▸ t')

variable (w : Weather s B g)
include w

private lemma load (b z : ℕ) (hb : b < B) :
    #{x | u.wireKey x = Nat.pair b z} ≤ slots s := by
  have c : Balance.cap (Ticket s) ≤ 2^g.w := (Nat.le_succ _).trans w.cap_fit.le
  have m : 0 < u.job.M := Nat.pow_pos (tpos s)
  have ht := u.job.balance_assign m w.batch c u.batch_bound b
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.pop hb)) _) w.error)
    (s.n^10) z
  rw [← s.T_eq] at ht
  apply Nat.le_of_mul_le_mul_left _ (tpos s)
  rw [slots, Nat.mul_add, ← pow_succ']
  simp only [wireKey, Nat.pair_eq_pair]
  exact ht.trans (Nat.add_le_add_right (h.pop hb) _)

lemma wire_bound {x : Ticket s} (hx : u.bin x < B) :
    seat u.wireKey x < slots s :=
  (seat_lt _ _).trans_le (h.load w _ _ hx)

omit w in
lemma enough (v : Node s) : u.demand v ≤ Slot.size s (u.kind v) :=
  tier_size (h.fits v).2

omit w in
lemma bin_lt (x : Ticket s) (k : x.2.val < u.demand x.1) : u.bin x < B := by
  obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((h.active x).trans (decide_eq_true k))
  rw [bin,e]
  exact c.1.isLt

lemma store_bound (v : Node s) : seat u.storeKey v < count s (u.kind v) := by
  set a := u.station v
  set j := u.kind v
  let C : Finset (Node s) := {x | u.storeKey x = Nat.pair a j}
  let k := (size s j + 1)/2
  have km (x) (hx : x ∈ C) : u.station x = a ∧ k ≤ u.demand x := by
    obtain ⟨ha,hj⟩ := Nat.pair_eq_pair.mp (mem_filter.mp hx).2
    refine ⟨ha,?_⟩
    unfold k
    rw [← hj]
    have : size s (u.kind x) ≤ 2 * u.demand x := w.tier_le (h.fits x).1
    omega
  have small : k ≤ maxSize s := (km v (mem_filter.mpr ⟨mem_univ _,rfl⟩)).2.trans (h.fits v).2
  let mk (p : Node s × Fin k) : Ticket s := (p.1, p.2.castLE small)
  have inj : #(C ×ˢ (univ : Finset (Fin k))) ≤ #(range B ×ˢ range (slots s)) := by
    refine card_le_card_of_injOn (fun p => (u.bin (mk p), seat u.wireKey (mk p))) ?_ ?_
    · intro p hp
      have hx := h.bin_lt (mk p)
        (lt_of_lt_of_le p.2.isLt (km _ (mem_product.mp hp).1).2)
      exact mem_product.mpr ⟨mem_range.mpr hx, mem_range.mpr (h.wire_bound w hx)⟩
    · intro p hp q hq e
      have d : u.wireKey (mk p) = u.wireKey (mk q) :=
        Nat.pair_eq_pair.mpr ⟨(Prod.mk.inj e).1, ((km _ (mem_product.mp hp).1).1.trans
          (km _ (mem_product.mp hq).1).1.symm)⟩
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj (seat_unique d (Prod.mk.inj e).2)
      exact Prod.ext e₁ (Fin.ext (congrArg (fun i : Fin (maxSize s) => i.val) e₂))
  simp only [card_product, card_univ, Fintype.card_fin, card_range] at inj
  refine (seat_lt u.storeKey v).trans_le (w.fits_count j C.card ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 inj)
  rw [mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by unfold k; omega)

end Valid

def storeMark (v : Node s) : ℕ := Nat.pair (u.storeKey v) (seat u.storeKey v)
def wireMark (x : Ticket s) : ℕ := Nat.pair (u.wireKey x) (seat u.wireKey x)
def rowMark (x : Ticket s) : ℕ := Nat.pair (u.bin x) (seat u.wireKey x)

lemma storeMark_inj : Function.Injective u.storeMark :=
  fun _ _ e => seat_unique (Nat.pair_eq_pair.mp e).1 (Nat.pair_eq_pair.mp e).2

lemma wireMark_inj : Function.Injective u.wireMark :=
  fun _ _ e => seat_unique (Nat.pair_eq_pair.mp e).1 (Nat.pair_eq_pair.mp e).2

end Manifest

namespace Weather
variable (w : Weather s B g)

def shelfTag (x : Shelf s) : ℕ :=
  Nat.pair (Nat.pair (w.roster x.1).val x.2.1.val) x.2.2.val

def dropTag (x : Drop s B) : ℕ :=
  Nat.pair (Nat.pair x.2.1.val (w.roster x.1).val) x.2.2.val

lemma shelfTag_inj : Function.Injective w.shelfTag := by
  rintro ⟨a,i,j⟩ ⟨b,k,r⟩ e
  simp only [shelfTag, Nat.pair_eq_pair] at e
  obtain rfl : a = b := w.roster.injective (Fin.ext e.1.1)
  obtain rfl : i = k := Fin.ext e.1.2
  obtain rfl : j = r := Fin.ext e.2
  rfl

end Weather

def rowTag (x : RowId s B) := Nat.pair x.1.val x.2.val

lemma rowTag_inj : Function.Injective (rowTag (s := s) (B := B)) :=
  fun _ _ e => Prod.ext (Fin.ext (Nat.pair_eq_pair.mp e).1) (Fin.ext (Nat.pair_eq_pair.mp e).2)

namespace Manifest.Valid

variable {u : Manifest s B} (h : u.Valid) (w : Weather s B g)

def atShelf (v : Node s) : Shelf s :=
  (w.roster.symm ⟨_, u.station_lt v⟩, ⟨⟨_,tier_bound s (u.demand v)⟩, ⟨_,h.store_bound w v⟩⟩)

lemma shelf_eq (v : Node s) : u.storeMark v = w.shelfTag (h.atShelf w v) := by
  simp only [Weather.shelfTag, atShelf, Equiv.apply_symm_apply]
  rfl

def place : Node s ↪ Shelf s :=
  ⟨h.atShelf w, fun _ _ e => u.storeMark_inj (by rw [h.shelf_eq w, h.shelf_eq w, e])⟩

lemma place_iff (v : Node s) (x : Shelf s) :
    u.storeMark v = w.shelfTag x ↔ h.place w v = x := by
  rw [h.shelf_eq w]
  exact w.shelfTag_inj.eq_iff

lemma drop_eq (x : Ticket s) (hx : u.bin x < B) :
    ∃ row, rowTag row = u.rowMark x ∧
      row.1.val = u.bin x ∧
      u.wireMark x = w.dropTag ((h.place w x.1).1,row) := by
  refine ⟨(⟨_,hx⟩,⟨_,h.wire_bound w hx⟩), rfl, rfl, ?_⟩
  change _ = Nat.pair (Nat.pair _ (w.roster (w.roster.symm _)).val) _
  rw [Equiv.apply_symm_apply]; rfl

end Manifest.Valid
end OAI.Geometry.Langlands.EF.Assembly
