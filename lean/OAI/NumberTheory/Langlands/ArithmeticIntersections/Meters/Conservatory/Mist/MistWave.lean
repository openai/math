module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Mist.MistDraft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeTone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirCast

/-!
# Uniform vertical atom prescriptions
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

open Epoch

namespace Mist

variable [VerticalSystem]
variable {X : Type} [Finite X]

section
variable (x : ∀ s, c.space p s → Measurements.Reading p X)
variable (a b : ℝ) (σ : Rise) (m h : ℝ)

def page : c.Mist p (fun _ => X) where
  pose s u := putRead (room c p s u) c.ap (x s u) σ a b 0 m h

theorem page_clip (i) :
    (page x a b σ m h).clip i =
      Amplitude.one (c.harp i).r (fun s => x s (i.rep s)) a b σ m h := rfl

end

open Air Digit

variable [AddCommGroup X] {Z : Type} {r : Air.Range}
variable (xs : List (Note p X Z r)) (z : ∀ s, c.space p s → Z)

def puff : c.Mist p (fun _ => X) where
  pose s u := (room c p s u).packet c.ap 0 (Air.packet xs (z s u))

theorem puff_clip (i) :
    (puff xs z).clip i = Air.draft xs (c.harp i).r (fun s => z s (i.rep s)) := rfl

end Mist
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
