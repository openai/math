module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatDivision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.LeafReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReceiptSoft

/-!
# Ordinary T results at a seat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog] [VerticalSystem]
variable {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

namespace Seat

open ArithmeticGeometry.Langlands

open BX Digit
variable {stockN : Counts} [StackBook stockN]
variable {E : Finset Nat.Primes} (hp : p ∈ E) (s : Story.Schedule)

open Ordinary

variable {o : OrdFrame} (r : Seat T o.U p S)

abbrev window (E) (s) (t) := r.performance (album o T s E).tailor t

variable [S.Pure] [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [BoxBranchAPI]

include hp

theorem north (t) : Daylight (r.window E s t) o.labScale.rate t :=
  r.daylight hp Ordinary.ready t


set_option backward.isDefEq.respectTransparency.types false in
theorem shear (i : Pan o p) (hc : Boxable E i.c)
    {n} (inc : i.c.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (sec : r.v (T.K n) = v.1) (hi : branchEmb T inc v = i.ι)
    (t : PosReal) :
    let c := r.window E s t
    let x := c.shot ⟨i.c,hc⟩ i.height
    let bottom := c.play.tens x (c.anchor i.c.tape.lab 0)
    let top := c.play.tens x (digit c i.label i.lattice)
    c.play.push (EN.shear i.c.tape (.id _)) bottom = bottom ∧
      c.play.push i.gate top = top := by
  intro c x bottom top
  constructor
  · exact (r.north hp s t).test
      (Or.inr (.low ⟨i.c,hc⟩ i.height i.pos))
  · have k := r.toLook.region inc v sec
    rw [hi] at k
    have z : dist (c.play.push i.gate top) top ^2 = t.val * 0 :=
      i.checked (r.preview hp Ordinary.ready t) hp hc k
    simpa using z

omit [S.Pure] in
theorem northern_snow (t) (D : o.replica) [∀ i, PPower p (D.seq i)] {X Y}
    (x : (o.digit p D).valid X) (y : (o.digit p D).valid Y) :
    Snow (digit (r.window E s t) D X) (digit (r.window E s t) D Y) := by
  refine r.snow (r.plays_sample hp Ordinary.ready t ⟨D,X⟩)
    (r.plays_sample hp Ordinary.ready t ⟨D,Y⟩) (r.sky ?_)
  filter_upwards [displayOften (T := T) (sch := s) (E := E) t x,
    displayOften (T := T) (sch := s) (E := E) t y, sky_shines o.U p] with j m n k
  rw [m.2.2,n.2.2]
  exact k.scans.display_gauss _ _ m.2.1 n.2.1

omit [S.Pure] in
lemma sees_soft [Pricing] (t) (i) (hi : Boxable E i) (h : NNReal) :
    r.Sees (((drum o t).softShot i).glimpse p h.val) ((r.window E s t).shot ⟨i,hi⟩ h) := by
  let d := drum o t
  obtain ⟨y,hy⟩ := r.afford ((d.soft_illum i hi).sailed.affordable (d.soft_listed i) hp h.prop)
  have z : dist ((r.window E s t).shot ⟨i,hi⟩ h) y ^ 2 = 0 :=
    r.square (r.plays_shot hp Ordinary.ready t ⟨i,hi⟩ h) hy
      ((d.approximates i hi hp h.prop).mono_left r.sky)
  rw [dist_eq_zero.mp (sq_eq_zero_iff.mp z)]
  exact hy

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
