module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Numeric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits Filter

namespace BSD.P4.Short
open P2 SharedCat QSlot

abbrev OrdTw (I : Type) := Twist I Pole Seam

/-- Compact seam between x and y. -/
structure Link (I : Type) where
  x : I
  y : I
  ne : x ≠ y
  s : Cut Seam
  compact : s.val.Compact

variable {I : Type}

namespace Link
variable (S : Link I)

def cut : Cut (OrdTw I) := seamCut S.x S.y S.s

abbrev ends : Set I := {S.x, S.y}

/-- Outside vertices paid out of an allowance on all seams; no width test on endpoints. -/
def Outside (b : I → ℝ) (D : OrdTw I) : Prop :=
  ∃ a, D.seam.Fits Set.univ a ∧ ∀ i ∉ S.ends, a i + b i ≤ D.width i

end Link

/-- Large unary cuts. -/
def large : Filter (Cut Pole) := comap (fun p => mass p.val) atTop

variable {T C : Type*}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable (ι : TMap (OrdTw I) T)

abbrev Link.slot (S : Link I) (X : T ⥤ C) := QSlot X [ι.cut S.cut]

variable {F G : T ⥤ C} {d : T}

/-- Hypothesis for f: invertible on arbitrarily large unary quotients at i. -/
def ReadsIso (f : Sat F G d) (i : I) : Prop :=
  ∃ᶠ p in large, (f.qslot [ι.cut (unaryCut i p)]).IsInvertible

/-- Numerical conditions for f to change lengths negligibly. -/
structure Spin (w ε : ℝ) (S : Link I) (A A' : Charge I) (e : OrdTw I) : Prop where
  flash : Flash S.s.val w ε
  small : ε ≤ 1
  transfer : Transfer S.x S.y A A'
  fee : Fee w ε S.x S.y e

def yaw (S : Link I) (A A' : Charge I) :=
  3*(20 + |A'.mean S.x - A.mean S.x|) + 2

def Charge.box (A : Charge I) (D : OrdTw I) (U : Set I) :=
  A.c * ∏ᶠ i ∈ Uᶜ, (2 * D.width i)

end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
