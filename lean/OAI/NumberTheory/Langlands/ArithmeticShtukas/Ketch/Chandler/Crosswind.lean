module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sleigh.SleighRide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Twin.Lag

/-!
# Regular horizontal crossing
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (z : Skipper W S s)
variable {y : s.Packet} (r : Passage c.d.p y U V)

variable (t : Twin s U V)

/-- One-packet extension, both on the same-stage side. -/
abbrev relay := t.trip c.d.p

variable [W.Installed]

variable (s) in
/-- Credentials for both trials in the horizontal experiment. -/
structure Trades : Prop where
  bright {I J : Type} {U : UFrame I} {V : UFrame J} (t : Twin s U V) :
    t.Good → ∀ e, c.Bright h (c.relay t) e (c.whisk S (c.relay t) (t.line e).k)

variable {c h t}

lemma Trades.sidles (trade : c.Trades s h) (ht : t.Good) (e) :
    c.Sidles h (c.relay t) e (t.line e).k where
  base p := funext fun j => ht.horizontal g c.Q.scope p.colors j e
  bright := trade.bright t ht e

/-- Close horizontal paired comparison via regular ferry. -/
theorem Trades.pairs [RankQuotients.{0}] (trade : c.Trades s h)
    (quota : c.Quota h (coach W S s)) : (c.ride S s).Pairs := by
  intro I J U V t p i ht hp hi
  have w := trade.sidles ht false
  have e := trade.sidles ht true
  have b := quota.cross hp hi (ht.trip _) w e.checks
  rw [e.base] at b
  exact b

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
