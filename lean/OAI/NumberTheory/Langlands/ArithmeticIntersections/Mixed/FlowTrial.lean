module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Level
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic

/-!
# Proxy for a single motion test.

A trial is a stream with certified contact and visibility in the marking
on matching evaluations to the stated scope. Trialhood makes no claim about
joint validity of the marking itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {B : Base} {T : PlaceTower} {F : GField} {p : Nat.Primes}

def Hub.target {R : Arith} (x : Hub R) (p : Nat.Primes) (r : Request F) :
    Target F x.X where
  mass := r.mean
  level k h s := x.slot F (r.level p k h s)

def Hub.taper {R : Arith} (x : Hub R) (p : Nat.Primes) (r : Request F)
    (u : Taper) : Target F x.X where
  mass := u.mass r (1/2)
  level := x.level u r p

variable [LMS.RevalueAPI.{0}]

structure Stream.Trial {X : B.R.Bundle} (Y : Stream p (B.prime p) X)
    (m : Marking B) (T : PlaceTower) (ι : F →+* Cp p) (r : Request F)
    (q : Target F X) (a : Scope) (ε : ℝ) : Prop where
  pos : 0 < X.rank
  meets {e} : B.Matches T e ι → Y.Meets e pos ι r q a ε
  visible {e} : B.Matches T e ι → Y.Visible e pos a (m p e)

def Offers (m : Marking B) (T : PlaceTower) (ι : F →+* Cp p) (r : Request F)
    {X : B.R.Bundle} (q : Target F X) (a : Scope) (ε : ℝ) : Prop :=
  ∃ Y : Stream p (B.prime p) X, Y.Trial m T ι r q a ε

omit [LMS.RevalueAPI.{0}] in
theorem Cue.Good.mono {c : Cue p} {S U} {a b : Scope} (hc : c.Good S U a)
    (hab : a ≤ b) : c.Good S U b where
  reg := hc.reg
  harm := hc.harm
  thick hz := (hc.thick hz).mono hab.1
  height hz := Scope.sub hab (hc.height hz)

variable {X : B.R.Bundle} {ι : F →+* Cp p} {r : Request F}
  {m m' : Marking B} {q : Target F X} {a b : Scope} {ε ε' : ℝ}

theorem Stream.Trial.mono {Y : Stream p (B.prime p) X} (h : Y.Trial m T ι r q b ε)
    (hab : a ≤ b) (he : ε ≤ ε') (hle : m ≤ m') : Y.Trial m' T ι r q a ε' where
  pos := h.pos
  meets hι := (h.meets hι).weaken hab he
  visible hι _ _ hU _ hc := hle _ _ _ _ _ (h.visible hι hU (hc.mono hab))

theorem Offers.mono (h : Offers m T ι r q b ε)
    (hab : a ≤ b) (he : ε ≤ ε') (hle : m ≤ m') : Offers m' T ι r q a ε' := by
  obtain ⟨Y,hY⟩ := h
  exact ⟨Y,hY.mono hab he hle⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
