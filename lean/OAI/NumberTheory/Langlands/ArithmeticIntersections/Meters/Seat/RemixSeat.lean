module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.RemixCheck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatOrd

/-!
# The remix at a seat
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


open Ordinary _root_.NumberField
variable {o : OrdFrame} (r : Seat T o.U p S)
variable [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [Pricing] [BoxBranchAPI]
variable {K : Type} [Fintype K]

include hp

set_option backward.isDefEq.respectTransparency.types false in
theorem socket (i : Pan o p) (hc : Boxable E i.c) (b : Module.Basis K ℤ (𝓞 i.c.F))
    {n} (inc : i.c.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (sec : r.v (T.K n) = v.1) (hi : branchEmb T inc v = i.ι)
    (t : PosReal) :
    let c := r.window E s t
    let x := c.shot ⟨i.c,hc⟩ i.height
    let top := c.play.tens x (digit c i.label i.lattice)
    c.play.push (i.socket b) top = top := by
  intro c x top
  have k := r.toLook.region inc v sec
  rw [hi] at k
  have z : dist (c.play.push (i.socket b) top) top ^2 = t.val * 0 :=
    i.socket_checked b (r.preview hp Ordinary.ready t) hp hc k
  simpa using z

lemma sees_remix (t) (i) (hi : Boxable E i) (b : Module.Basis K ℤ (𝓞 i.F)) (soft) (h : NNReal) :
    r.Sees ((Remix.remix (drum o t) i b soft).glimpse p h.val)
      ((r.window E s t).shot ⟨i,hi⟩ h) := by
  let d := drum o t
  obtain ⟨y,hy⟩ := r.afford ((Remix.illum d i b soft hi).sailed.affordable
    (Remix.listed d i b soft) hp h.prop)
  have z : dist ((r.window E s t).shot ⟨i,hi⟩ h) y ^ 2 = 0 := by
    refine r.square ?_ hy ((Remix.hush d i b soft hi hp h.prop).mono_left r.sky)
    cases soft
    · exact r.plays_shot hp Ordinary.ready t ⟨i,hi⟩ h
    · exact r.sees_soft hp s t i hi h
  rw [dist_eq_zero.mp (sq_eq_zero_iff.mp z)]
  exact hy

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
