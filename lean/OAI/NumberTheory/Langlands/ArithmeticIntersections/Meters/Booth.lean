module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Playbill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.RealizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI

/-!
# The Q problem made from world budget
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

abbrev places (B : Base) (E : Finset Nat.Primes) (p : E) := B.prime p

structure Contract (d : Press B) (E : Finset Nat.Primes)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    (W : World (d.raw E) L) where
  e (p) : (Press.Generic B).Embedding ((W.M p).pull L.inclR)
  req : Requests L W.M
  ray (s) (x : (d.raw E).Path s) (c : ℝ) (p) : W.M p (L.sensorRow s)

structure Booth (d : Press B) (E : Finset Nat.Primes) where
  L : LabelCat B.R.Bs (d.raw E).stack
  [law : L.Law]
  W : World (d.raw E) L
  deal : Contract d E W

abbrev Contract.booth {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    {W : World (d.raw E) L} (c : Contract d E W) : Booth d E := ⟨_, _, c⟩

namespace Booth

attribute [instance] law

variable (b : Booth d E)

abbrev req := b.deal.req
abbrev ray := b.deal.ray

@[instance_reducible] def problem : QProblem b.L (places B E) where
  T := b.W.T
  M := b.W.M
  old := b.W.old
  e := b.deal.e
  sun := b.W.solar
  q := b.req

variable [VerticalSystem]

/-- A ready press with a valid menu. -/
structure _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Good (d : Press B)
    (E : Finset Nat.Primes) (S : Story.Schedule) : Prop where
  ready : d.Ready
  sound : (d.raw E).Sound
  nonempty : E.Nonempty
  menu : (d.menu S E).Valid


structure Valid (S : Story.Schedule) : Prop where
  press : d.Good E S
  world : b.W.Good
  problem : b.problem.Good
  offers {s x c} (h : (d.menu S E).cap s x c) :
    b.req.cap s (b.ray s x c) c
  spoke {s x c} (h : (d.menu S E).cap s x c) (p) (t : ℝ) (ht : 0 ≤ t) :
    b.W.solar p (dilate t (b.ray s x c p)) =
      b.W.take p s (fun j => x p j.n j.ω j.m t)

end Booth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
