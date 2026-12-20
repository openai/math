module

public import OAI.NumberTheory.BSD.C02.Timbre.Spec
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
import OAI.NumberTheory.BSD.C02.Timbre.Compile

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Bell
open Compiler (performance compile)

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    {b : Bell p A} {x : Base}

private lemma live {y} (h : b.Live x y) : (sheet b x).Live y :=
  h.imp fun _ => center.mpr

private lemma valid {w : Term scene A} (h : w.All (b.Live x)) : w.All (sheet b x).Live :=
  h.mono fun _ => live

@[implicit_reducible]
public def proven [Bell.Charges] : Timbre where
  model b x := (performance b x).model
  val b x := (performance b x).val
  test := Compiler.test
  val_scalar b x := (performance b x).scalar
  val_add hy hz := (performance _ _).add (live hy) (live hz)
  val_mul hy hz := (performance _ _).mul (live hy) (live hz)
  test_leaf _ _ _ _ _ y r := Compiler.test_leaf y r
  test_pos p _ _ _ x w := (compile p w).ping_pos x
  send_test := Compiler.send_test
  slide_test p _ _ _ d x w := (compile p w).ping_shift d x
  mix_test p _ _ _ w _ hs x y _ _ _ hr := (compile p w).ping_mix hs x y hr
  test_sound hw _ h := Compiler.test_sound (valid hw) h
  test_of_lt hw _ h := Compiler.test_of_lt (valid hw) h
  test_twice hw := Compiler.test_twice (valid hw)
  test_cost hw := Compiler.test_cost (valid hw)
  transport hw hw' := Compiler.transport (valid hw) (valid hw')
  wall hy _ _ hU _ _ hz _ hr := Compiler.wall (live hy) hU hz hr
  mask_sound hy _ _ hU _ _ _ _ gap h _ hr := Compiler.mask_sound (live hy) hU gap h hr
  mask_cost F v w _ _ gap _ hy := Compiler.mask_cost F v w gap hy
  tap_of_split h := tap_split h

end OAI.NumberTheory.BSD.C02.Timbre
