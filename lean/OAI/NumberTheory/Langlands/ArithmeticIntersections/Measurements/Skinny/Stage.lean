module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Special
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Market
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source

/-!
# Skinny scenes for a Station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Arith PF PF.Skin
open scoped PrimeCentral
open Tensor (Format)

variable {B : Base} {N L : Type}
  [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [B.R.BsClosed]
  [Nontrivial N] [Literal.BridgeTheorem]
  {X : Roster B N} (T : Station X)

abbrev prime (B : Base) [∀ v : B.ground, v.val.Central] [B.R.BsClosed] (p : Nat.Primes) :=
  fiber (B.prime p)

abbrev data (p) (i : X.world p) : Input (T.fixed p i) (prime B p) where
  mem _ := .rfl
  I := (X.I p).inc
  compat := (T.calibration p i).compatible (X.primeAct p)
  bridge := T.bridge p i

/-- The restricted station scenes, with projection of trials back to
the original scenes. -/
abbrev stage : Net T.samples where
  fixed p i := (data T p i).fixed
  web p i := (data T p i).web

theorem sound : (stage T).Sound :=
  fun p i => (data T p i).sound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
