module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CloudMist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox

/-!
# Uniform repeated readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Conservatory

variable {c : Conservatory B} {p : Nat.Primes}

open Epoch Cuts
namespace Mist

variable (c p)

abbrev room (s) (u : c.space p s) :=
  ((c.S s).fixed p u).toLocalScene

def ash (X : ℕ → Type) [∀ s, Finite (X s)] (x : ℝ) : c.Mist p X where
  pose s u := fire (room c p s u) c.ap x

theorem ash_clip (X : ℕ → Type) [∀ s, Finite (X s)] (x) (i) :
    (ash c p X x).clip i = (c.harp i).r.heat x := rfl

variable {c p}
variable (X : Lab finiteKit) (P : Spool) (m : c.Mist p (fun _ => X))

def roll : c.Mist p (P.roll X).flat where
  pose s u :=
    (crowd (fun _ : Unit => crowd (fun _ : P.index s => m.pose s u))).pull
      ((P.single.plot X).see s)

theorem roll_clip (i) :
    (m.roll X P).clip i = P.reel X (m.clip i) := rfl

theorem wet_roll (hm : m.Wet (fun _ => 1)) : (m.roll X P).Wet norming :=
  fun i => P.tame_reel X (hm i)

end Mist
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
