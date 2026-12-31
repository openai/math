module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
An isogeny of bundles, whose realized displacement lies in one place
and is sandwiched between two uniform depths. Cf. also Tight gauges.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

structure RangeBeat (m : Map R S) (v : S.Place) (a b : ℝ)
    (A B : R.Bundle) (f : Mor A.obj B.obj) : Prop where
  iso : (A.map B f).IsIso
  killed : v.Killed b (m.c f.range.quot)
  lower : 0 < a → ((v.reduce (-a) 0).map (m.c.map f.range.proj)).IsIso
