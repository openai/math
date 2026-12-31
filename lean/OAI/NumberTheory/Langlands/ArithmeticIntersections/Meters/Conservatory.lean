module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Harmonious
public import OAI.NumberTheory.Langlands.UFrame.Germ
public import OAI.NumberTheory.Langlands.UFrame.Measure

/-!
# A sequence of stations and its space of raw samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

structure Conservatory (B : Base) [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] where
  N : Type
  ap : Apt N
  three : Nonempty (Fin 3 ↪ N)
  X : ℕ → PF.Roster B N
  S : ∀ s, PF.Station (X s)
  tuned (s) : ((X s).f.m : ℝ) = scale s

namespace Conservatory

variable (c : Conservatory B)

instance : Nontrivial c.N := ⟨c.ap.neg,c.ap.pos,c.ap.ne⟩

abbrev space (p : Nat.Primes) (s : ℕ) : Type := (c.X s).world p
abbrev means (p : Nat.Primes) (s) : Mean (c.space p s) := (c.X s).μ p

abbrev Sky (p : Nat.Primes) := haze.Germ (c.space p)
abbrev law (p : Nat.Primes) := haze.loeb (c.means p)

def mean (p : Nat.Primes) : Mean (c.Sky p) := (Mean.exists_extends (c.law p)).choose

lemma extends_law (p : Nat.Primes) : (c.mean p).Extends (c.law p) :=
  (Mean.exists_extends (c.law p)).choose_spec


@[instance_reducible] def harp (i : c.Sky p) : Harp B p c.N where
  X := c.X
  S := c.S
  tuned := c.tuned
  i := i.rep
  ap := c.ap

variable [Full B.R]

structure Calibrated : Prop where
  prices (s) : (c.X s).Q.Calibration (scale s)

variable {c}

lemma Calibrated.harmonious (h : c.Calibrated) (i : c.Sky p) : (c.harp i).Harmonious :=
  ⟨h.prices⟩

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
