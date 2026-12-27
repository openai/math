module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseDye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor

/-!
# Comparing étale coordinates across blocks and coefficients

The core equations use `Txn.Rel` and an equation on points for stacks.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

section
variable (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I)

/-- Étale coordinates across growth. -/
theorem grow_eta (g) (hg : (S.basis x).Clears g) (a) :
    (S.grow e h x).Rel (S.grow e h 1) ((S.eta x).out g hg a)
      (((S.withB B).eta (x.reaxis e)).out _ (S.carry_basis B e hg) a) := by
  exact S.grow_eta_impl e h x g hg a

theorem grow_eta_pt (v : Pt (S.X x)) (g) (hg : (S.basis x).Clears g) (a) :
    (((S.withB B).eta (x.reaxis e)).out _ (S.carry_basis B e hg) a).pt
        ((S.grow e h x).pt v) =
      (S.grow e h 1).pt (((S.eta x).out g hg a).pt v) := by
  apply Pt.eq_of_le ((S.grow_eta e h x g hg a).pt v)
  rw [Sat.deg_pt, Txn.deg_pt, Txn.deg_pt, Sat.deg_pt, TMap.add, ← S.carry_cost]
  rfl

end

section
variable {n} (h : n ≤ S.n) (x : Wrd I)

/-- Étale coordinates across reduction. -/
theorem red_eta (g) (hg : (S.basis x).Clears g) (a) :
    (S.red h x).Rel (S.red h 1) ((S.eta x).out g hg a)
      (((S.withN n).eta x).out _ (S.red_basis h hg) a) := by
  exact S.red_eta_impl h x g hg a

theorem red_eta_pt (v : Pt (S.X x)) (g) (hg : (S.basis x).Clears g) (a) :
    (((S.withN n).eta x).out _ (S.red_basis h hg) a).pt ((S.red h x).pt v) =
      (S.red h 1).pt (((S.eta x).out g hg a).pt v) := by
  apply Pt.eq_of_le ((S.red_eta h x g hg a).pt v)
  rw [Sat.deg_pt, Txn.deg_pt, Txn.deg_pt, Sat.deg_pt, (S.withN n).cost_rectangle]
  rw [S.cost_rectangle]
  rfl

end

variable (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
  (hd : Disjoint S.B.s B.s)

/-- Étale coordinates across stacking. -/
theorem stack_eta_pt (x : Wrd I) (y : Wrd J)
    (v : Pt (S.X x)) (w : Pt ((S.withB B).X y))
    (i j) (hi : (S.basis x).Clears i) (hj : ((S.withB B).basis y).Clears j) (a b) :
    (((S.withB C).eta (x.reaxis e * y.reaxis f)).out _
        (S.join_basis B C e f hi hj) (a,b)).pt
        ((S.stack e f h k hd x y).pt v w) =
      (S.square e f h k hd).pt
        (((S.eta x).out i hi a).pt v) ((((S.withB B).eta y).out j hj b).pt w) := by
  exact S.stack_eta_impl e f h k hd x y v w i j hi hj a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
