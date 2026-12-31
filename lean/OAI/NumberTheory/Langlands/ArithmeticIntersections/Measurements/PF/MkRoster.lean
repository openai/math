module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Constructing a roster

There are no existence requirements beyond the ordinary realization, tower, frame
and system, once we have grouping and prime action theorems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped PrimeCentral

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

theorem exists_picked (T : PlaceTower) (p : Nat.Primes) (e : (B.prime p).Eval) :
    ∃ v : T.Path p, v.Picked e := by
  let v : T.Path p := {
    place n := ⟨B.sector p e _, B.p_sector ..⟩
    restrict h := B.restrict_sector p e (show (T.K _).toLField ≤ _ from T.mono h)
  }
  exact ⟨v, fun _ => B.picks_sector ..⟩

variable [Full B.R] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

@[instance_reducible] def mkRoster [OC.HavePrimeAct] {N : Type} {s : OC.Scale}
    (d : OC.Realization s B) (T : PlaceTower) (f : Oscillator.Frame s)
    (Q : System B.ground N) (law : Q.Law f.m) : Roster B N where
  s := s
  d := d
  T := T
  f := f
  Q := Q
  law := law
  path p e := (exists_picked T p e).choose
  picks p e := (exists_picked T p e).choose_spec
  I p := (OC.HavePrimeAct.exists_prime d T p).choose
  primeAct p := (OC.HavePrimeAct.exists_prime d T p).choose_spec
  μ p := (Mean.exists_extends (Q.world (post B p)).law).choose
  extendsLaw _ := (Mean.exists_extends _).choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
