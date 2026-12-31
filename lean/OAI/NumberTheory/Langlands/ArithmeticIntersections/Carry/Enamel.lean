module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear

/-! # Prerequisites for carrying over relays -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
open Arith

class Enamel : Prop extends GoodModelAPI, SampleAPI, LimitSpecAPI, EvalRank,
  HaveTiltTrick, HaveGroupingKit, HaveMinimize, LMS.JTheory.{0}

variable [Enamel] (B : Base) [B.Regular] [Full B.R]

lemma ambient_regular : Ambient B.R :=
  HaveTiltTrick.ambient (fun n => B.prime (Infinite.natEmbedding _ n))
    (fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e)))

lemma Enamel.clear [HaveSun] (v : B.R.Place) {A : Row B.R.B} (hn : A.bdl.Neutral)
    {x y : B.R.generic A} (hx : B.R.rowCost x = 0) (hy : B.R.rowCost y = 0) :
    dist (v.canSun x) (v.canSun y) = dist x y :=
  v.dist_sun_clear
    (HaveMinimize.strong (ambient_regular B) _
      (fun _ _ h => (h (Subsingleton.elim ..)).elim)).toGood
    hn hx hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
