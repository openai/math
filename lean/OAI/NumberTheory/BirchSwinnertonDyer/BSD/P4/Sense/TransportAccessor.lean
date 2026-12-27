module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Issue
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport

/-! Accessors for sensor transactions. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

theorem grow_impl (e : I ↪ J) (h : S.B.Sub e B) (x) :
    S.grow e h x = (S.issue_grow e h x).choose := by
  rfl

theorem red_impl {n} (h : n ≤ S.n) (x) :
    S.red h x = (S.issue_red h x).choose := by
  rfl

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (g : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

theorem stack_impl (x y) :
    S.stack e f h g hd x y = (S.issue_stack e f h g hd x y).choose := by
  rfl

theorem square_impl :
    S.square e f h g hd = (S.issue_square e f h g hd).choose := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
