module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Listing
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Guest
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Cashier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open DeskTheory Rect NumberField

namespace Scenery
variable (z : Scenery)

def depth := 2*z.bar*z.n

def sale (s : Stamp) (p : Nat.Primes) (m : ℕ) (save : ℝ) :=
  Sale.Discount z.theater.P z.kit s.toBand (s.m z.n) p
    (nilcol z.K z.L) z.depth m (save * z.rent)

end Scenery

namespace Flyer
variable {z : Scenery} (f : Flyer z)

def room (d : 𝓞 z.K) (t : ℝ) : Prop :=
  Room f.A d f.u f.v (z.n*t)

def cash (p : Nat.Primes) (save : ℝ) :=
  ∃ m, z.sale f.s p m save ∧ m * Real.log p.val ≤ z.n*f.y ∧
    ∀ j σ, Blurred (f.A j σ) (p.val ^ m)

/-- Letter entropy benchmark per block, divided by `rods`. -/
def entry :=
  (∑ j, f.u j) + f.v - Frost.bill f.s z.n z.N z.deg -
    z.deg * (2*Real.exp (-(z.N : ℝ)))

def due (t : ℝ) :=
  Frost.dutyB z.kit f.s z.n z.coeff z.N
    (curtain z.kit z.Pad (z.n*t) z.N)

/-- Guest cap per block, divided by `rods`. -/
def boxOffice :=
  utility z.n f.s f.s.t (fun j => z.n * f.x j) (z.n*f.y) z.kit.surcharge

variable [PrismAPI] [Grading z.theater.P]

theorem cube_back (a : f.A = 0) : f.Backed (z.rods * ∑ j, f.u j) 0 := by
  rcases f with ⟨x,y,s,A⟩
  change A = _ at a
  subst A
  let f : Flyer z := ⟨x,y,s,0⟩
  obtain ⟨B,l,h⟩ := cube_walk (P := z.theater.P) (L := z.L)
    z.kit z.n s f.u f.v
  exact f.parcel (B := B) coherent_zero l h

variable (pack : Sharp.Packets z.theater.P z.coeff)
  (m : 0 < f.s.m z.n) (g : 1 ≤ (z.N : ℝ))

include pack m g

theorem direct_back (a : f.A = 0) (v : 0 ≤ f.v) :
    f.Backed
      (z.rods * ((∑ j, f.u j) + (f.v - Frost.bill f.s z.n z.N 1)))
      (z.rods * Frost.duty f.s z.n z.coeff z.N f.v 0) := by
  rcases f with ⟨x,y,s,A⟩
  change A = _ at a
  subst A
  let f : Flyer z := ⟨x,y,s,0⟩
  obtain ⟨B,l,h⟩ := direct_walk (L := z.L) z.kit pack m v g f.u
  exact f.parcel (B := B) coherent_zero l h

theorem generic_back {d t} (hd : f.room d t) :
    f.Backed (z.rods * f.entry) (z.rods * f.due t) := by
  obtain ⟨r⟩ := spin_loom (k := z.kit) pack m g hd
  exact f.parcel hd.ok r.floor_low r.price

theorem rebate_back [Harvest z.theater.P] (hd : f.room 1 f.y)
    (x : ∀ j, 0 ≤ f.x j) (y : 0 ≤ f.y)
    (pos : 0 ≤ z.depth)
    {save : Nat.Primes → ℝ} (discount : ∀ p ∈ z.primes, f.cash p (save p)) :
    f.Backed (z.rods * f.entry)
      (z.rods * (f.due f.y + z.primes.card * (z.depth * (f.boxOffice - f.entry))) -
        (∑ p ∈ z.primes, save p)*z.rent) := by
  obtain ⟨r⟩ := spin_loom (k := z.kit) pack m g hd
  refine f.parcel hd.ok r.floor_low ?_
  have short t : z.raw t ≤ z.n * t := by
    unfold Scenery.raw
    gcongr
    apply sub_le_self; unfold Scenery.fold; positivity
  have le : z.rods*f.entry + r.gap ≤ z.rods*f.boxOffice :=
    r.floor_gap.trans <| guest_batch one_ne_zero
      (fun j => mul_nonneg (Nat.cast_nonneg _) (x j)) (mul_nonneg (Nat.cast_nonneg _) y)
      le_rfl (fun _ => short _) (short _) r.load
  rw [le_sub_iff_add_le, Finset.sum_mul]
  refine (r.remit pos discount).trans ?_
  change z.rods*f.due f.y + _ ≤ _
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_left_comm z.rods,mul_left_comm z.rods]
  gcongr; linarith only [le]

end Flyer
end OAI.NumberTheory.EllipticRank.Casting
