module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ramps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Static
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-!
# API: moving and static ramps on chamber pads
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands

open Arith Mixed

variable {B : Base} {s : Spindle B.R}

/-- Availability of chamber ramps. Apply locally in the prime. -/
structure RampWorks [LMS.RevalueAPI.{0}] (d : Flow B s) (T : PlaceTower)
    (p : Nat.Primes) [IsAlgClosed (C p)] : Prop where
  admissible : (Study.line (C p)).Admissible
  has : HasRamps d T p
  sound : Marking.SoundAt (ramps d T) p
  reg {a : Params p} (D : Chamber a) (δ : ℝ) :
    (Study.line (C p)).WRegOn (D.pad δ) cpTeich
  allows {L : Belt p s} {a} {e : (B.prime p).Eval} : L.Fits a →
    e.Picks (B.place L.b.F (.finite L.b.v)) →
    ∃ ι, L.Allows T a e ι
  returns {L : Belt p s} {a e ι} : L.Allows T a e ι → ∀ (D : Chamber a) (hx),
    D.Returns (L.ramp d e ι hx) (L.static e hx)
  pos {L : Belt p s} {a} : L.Fits a → 0 < L.X.rank
  profile {L : Belt p s} {a k} : L.Fits a → a.Allowed k → (L.profile k).Good
  continuous {L : Belt p s} {a} (h : L.Fits a) (e : (B.prime p).Eval) (hx) :
    ∀ k, a.Allowed k → ContinuousOn (L.static e hx k) (Set.Ici 0)

/-- Motion package implies the chamber ramp laws. -/
class RampAPI : Prop where
  works [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
      {s : Spindle B.R} {d : Flow B s} {T : PlaceTower} {p : Nat.Primes} [IsAlgClosed (C p)] :
      s.Valid B.pal Set.univ 1 → d.Good T → (d.marking T).JointAt p → RampWorks d T p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
