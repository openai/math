module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.MovingCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Cost bounds from the depth estimate

For an isogeny with a capture depth we also capture the loss on
a transported cut and its quotient. This gives an upper bound
on degree increment: rank times depth.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}
variable (x : A.Rational X) (y : B.Rational Y)

/-- Every rational quotient of an object generically surjected upon by
a neutral object has nonnegative degree. -/
lemma quot_nonneg_of_epi (n : A.Neutral) (f : Mor A.obj B.obj)
    (ep : (A.map B f).Epic) :
    0 ≤ y.quotBundle.deg := by
  rw [y.deg_quot]
  refine le_trans ?_ ((y.pull A f).deg_quot_le y ep rfl)
  rw [n.deg]
  exact sub_nonneg.mpr (EReal.toReal_nonpos (n.nonpos _))

variable {v : R.Place} {d : ℝ} {f : Mor A.obj B.obj}
variable (iso : (R.η.map f).IsIso) (e : (A.map B f).pull Y = X)
variable (cap : v.CapturesLoss f d) (hd : 0 ≤ d)
include iso e cap hd

lemma sub_upper :
    y.subbundle.deg - x.subbundle.deg ≤ v.weight * d * x.subbundle.rank := by
  rw [Bundle.rank_eq_rk]
  exact ((x.tailLE_sub y v iso e).capturesLoss cap hd).loss_upper hd

lemma quot_upper :
    y.quotBundle.deg - x.quotBundle.deg ≤ v.weight * d * x.quotBundle.rank := by
  rw [Bundle.rank_eq_rk]
  exact ((x.tailLE_quot y v iso e).capturesLoss cap hd).loss_upper hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

lemma Box.upperDepth_nonneg (B : Box L) (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ B.upperDepth p s :=
  mul_nonneg (add_nonneg hs (mul_nonneg B.pos.le (logPrime_pos _).le)) B.band.upper_pos.le

namespace Tape.Valid

variable [LengthComplete R.G] [HaveTapeDepth]
variable {B : Box L} {p : Nat.Primes} {u w : ℝ}
variable {X : (t.S B u).Cut} {Y : (t.S B w).Cut}

lemma quot_upper (ht : t.Valid) (hp : p ∈ t.uses) (le : u ≤ w)
    (x : (t.S B u).Rational X) (y : (t.S B w).Rational Y)
    (e : (t.radSG p B u w).pull Y = X) :
    y.quotBundle.deg - x.quotBundle.deg ≤ B.upperDepth p (w-u) * x.quotBundle.rank := by
  have i := x.quot_upper y (ht.sharp B hp le).generic e (ht.depth.capture hp B le)
    (B.upperDepth_nonneg p (sub_nonneg.mpr le))
  rwa [ht.places.weight hp,one_mul] at i

lemma sub_upper (ht : t.Valid) (hp : p ∈ t.uses) (le : u ≤ w)
    (x : (t.S B u).Rational X) (y : (t.S B w).Rational Y)
    (e : (t.radSG p B u w).pull Y = X) :
    y.subbundle.deg - x.subbundle.deg ≤ B.upperDepth p (w-u) * x.subbundle.rank := by
  have i := x.sub_upper y (ht.sharp B hp le).generic e (ht.depth.capture hp B le)
    (B.upperDepth_nonneg p (sub_nonneg.mpr le))
  rwa [ht.places.weight hp,one_mul] at i

lemma quot_lower_of_epi (ht : t.Valid) (hp : p ∈ t.uses) (hw : 0 ≤ w) (le : u ≤ w)
    (ep : (t.evG B w).Epic)
    (x : (t.S B u).Rational X) :
    -(B.upperDepth p (w-u) * x.quotBundle.rank) ≤ x.quotBundle.deg := by
  let y := x.push (t.S B w) (t.radS p B u w)
  have i := ht.quot_upper hp le x y ((ht.radSG_iso hp B le).monic.pull_push X)
  linarith only [i, y.quot_nonneg_of_epi (ht.neutral hw) _ ep]

/-- Lower bound on every rational quotient, via any prime period. -/
lemma quot_lower (ht : t.Valid) (hp : p ∈ t.uses)
    (x : (t.S B u).Rational X) :
    -(B.upperDepth p (max (B.age * logPrime p - u) 0) * x.quotBundle.rank) ≤ x.quotBundle.deg := by
  have hw := le_max_left (B.age * logPrime p) u
  have i := ht.quot_lower_of_epi hp
    ((mul_pos B.pos (logPrime_pos _)).le.trans hw) (le_max_right ..)
    (ht.evG_epic hp hw) x
  rwa [← max_sub_sub_right,sub_self] at i

end Tape.Valid

lemma RunsAt.rate_upper {f : ℝ → ℝ} {k l : ℝ} (r : RunsAt f k) (C : ℝ)
    (h : ∀ x, 0 ≤ x → f x - f 0 ≤ x * l + C) : k ≤ l := by
  have s : RunsAt (fun x => -f x) (-k) := by
    intro x
    change - f x = _
    rw [r x]
    ring
  refine neg_le_neg_iff.mp (s.rate_lower C ?_)
  intro x hx
  linarith only [h x hx]

namespace Tape.Moving

private lemma upper (B : Box L) (p : Nat.Primes) (n : ℝ) {f : ℝ → ℝ} {k : ℝ}
    (r : RunsAt f k)
    (h : ∀ x, 0 ≤ x → f x - f 0 ≤ B.upperDepth p (x-0) * n) :
    k ≤ B.band.upper * n := by
  refine r.rate_upper (B.age * logPrime p * B.band.upper * n) fun x hx => ?_
  refine (h x hx).trans (le_of_eq ?_)
  rw [Box.upperDepth]
  ring

variable [LengthComplete R.G] [HaveTapeDepth]
variable {B : Box L} {X : (w : ℝ) → (t.S B w).Cut}
variable (m : t.Moving B X) (ht : t.Valid)

include ht

lemma rate_quot_upper : m.rate ≤ B.band.upper * (m.quot 0).rank := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  exact upper B p _ (m.runs_quot ht)
    (fun _ le => ht.quot_upper hp le (m.rat _) (m.rat _) (m.rad hp le))

lemma rate_sub_upper :
    t.mult * B.moment - m.rate ≤ B.band.upper * (m.sub 0).rank := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  exact upper B p _ (m.runs_sub ht)
    (fun _ le => ht.sub_upper hp le (m.rat _) (m.rat _) (m.rad hp le))

end Tape.Moving
end OAI.NumberTheory.Langlands.ArithmeticIntersections
