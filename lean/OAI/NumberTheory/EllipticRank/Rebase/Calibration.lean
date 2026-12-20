module
public import OAI.NumberTheory.EllipticRank.Rebase.Invoice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

theorem mod_load_neg (e) : z.d.Mod (z.load (-e)) ↔ z.d.Mod (z.load e) := by
  rw [show z.load (-e) = -(z.load e) by unfold load; standardize; simp [neg_div]]
  constructor <;> intro h <;> trop

theorem neg_fare (p e) : z.fare p (-e) = -(z.fare p e) := by
  unfold fare; standardize; simp [neg_div]

theorem safe_unwind (p) {q} (hq : z.Seat q) : z.Valid (z.unwind p q .canon) := by
  rw [unwind]; split
  · exact z.valid_canon.twist ((z.mod_load_neg _).mpr hq)
  · exact z.valid_canon

end Params

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem positive {m e} (hm : b.paper.Valid m) (he : b.paper.Seat e) :
    b.paper.cost s p m - b.paper.cost s p (m.twist e) =
      b.amount * z.G.res (z.fare p e * s.nu) := by
  have j := z.sub_twist s p m e
  rw [← b.invoice hs hp (hm.twist he) hm j,b.change_range hs hp (hm.twist he) hm j,
    ← z.range_powY hs hp (b.valid hm) (b.valid (hm.twist he))]
  exact ((b.fy hs hp m).cost _).trans (by
    rw [b.syncU.pow_cost hs hp (b.valid hm) (b.seat he),
      b.syncL.pow_cost hs hp (b.valid hm) (b.seat he), ← sub_mul]; rfl)

theorem negative {m e} (hm : b.paper.Valid m) (he : b.paper.Seat e) :
    b.paper.cost s p (m.twist (-(e:ℤˢ))) =
      b.paper.cost s p m + (show b.paper.G.R from b.amount * z.G.res (z.fare p e * s.nu)) := by
  have i := b.positive hs hp (hm.twist ((b.paper.mod_load_neg _).mpr he)) he
  rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero] at i
  linarith only [i]

theorem twist_rate {m e} (hm : b.paper.Valid m) (he : b.paper.d.Mod (b.paper.load e)) :
    b.paper.cost s p (m.twist e) =
      b.paper.cost s p m - (show b.paper.G.R from b.amount * z.G.res (z.fare p e * s.nu)) := by
  rcases le_total 0 e with l | l
  · obtain ⟨a,rfl⟩ : ∃ a : ℕˢ, e = a := by revert l; standardize; intro h; use Int.toNat e; omega
    linarith only [b.positive hs hp hm (show b.paper.Seat a from he)]
  · obtain ⟨a,rfl⟩ : ∃ a : ℕˢ, e = -(a:ℤˢ) := by revert l; standardize; intro h; use Int.toNat (-e); omega
    have t : b.paper.Seat a := (b.paper.mod_load_neg _).mp he
    rw [b.negative hs hp hm t,z.neg_fare,neg_mul,Scale.res_neg]
    · ring

variable {q} (hq : b.paper.Seat q)
include hq

theorem loose :
    b.paper.tray s p q (z.unwind p q .canon) = (b.paper.Y₂ s p).rollIm (show b.paper.G.R from (z.B / 2 : z.G.R)) := by
  refine (b.port hs hp hq (show b.paper.Valid (z.unwind p q .canon) from
    b.paper.safe_unwind p hq)).tray.symm.trans ?_
  rw [z.tray_unwind hs hp (b.seat hq)]
  exact (b.fy₂ hs hp).roll_down
    ((b.syncU.free_knot₂ hs hp).inf_rollIm (z.free_Y₂_mass hs hp) _)

theorem loose_dim :
    (b.paper.tray s p q (z.unwind p q .canon)).dim =
      (show b.paper.G.R from (3 * z.B / 2 * (b.amount * z.G.res s.mu) : z.G.R)) := by
  rw [b.loose hs hp hq]
  have bp := z.B_pos
  exact ((b.double_free hs hp).dim_rollIm _).trans (by
    rw [max_eq_left (show 0 ≤ z.B/2 by linarith),max_eq_left (by linarith)]; ring)

omit hq in
theorem cost_zero : b.paper.cost s p .canon = 0 := by
  have i := b.loose_dim hs hp b.paper.zero_seat
  rw [z.unwind_seat_zero] at i
  rw [b.ledger hs hp,i,sub_self]

open Classical in
theorem basin_dim {m} (hm : b.paper.Valid m) :
    (b.paper.tray s p q m).dim =
      (show b.paper.G.R from (3 * z.B / 2 * (b.amount * z.G.res s.mu) : z.G.R)) + b.paper.cost s p m -
        (if p = z.q then (show b.paper.G.R from b.amount * z.G.res (z.fare z.q q * s.nu)) else 0) := by
  have d := b.tray_diff hs hp hq
    (show b.paper.Valid (z.unwind p q .canon) from b.paper.safe_unwind p hq) hm
  rw [b.loose_dim hs hp hq,Params.unwind] at d
  by_cases e : p = z.q
  · subst p
    rw [ite_eq_left rfl,b.negative hs hp b.paper.valid_canon hq,b.cost_zero hs hp] at d
    rw [ite_eq_left rfl]
    linarith only [d]
  · rw [ite_eq_right e,b.cost_zero hs hp] at d
    rw [ite_eq_right e]
    linarith only [d]

end Span

end OAI.NumberTheory.RankCircuits.Square
