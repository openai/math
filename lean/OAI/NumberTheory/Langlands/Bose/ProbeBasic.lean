module

public import OAI.NumberTheory.Langlands.Bose.Basic
public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import Mathlib.Algebra.Algebra.Pi

/-! # Arbitrary backgrounds and probes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {E K A : Type}

/-- The tap sheet on `y`, with entries powers of `y` and scores proportional
to the powers. The positive parameter `b` (depth) fixes our coordinates for
momentum profiles: we pull momentum tests back by a dilation before
measuring fees. Thus actual scores use fees divided by `b`. -/
def tap [Monoid A] (b : ℝ) (e : AffineEnd E) (y : A) : Sheet E A :=
  Sheet.mk (.single e.1 (fun n : ℕ => n * (e.2 / b))) (fun n => y ^ n)

variable [Field K] [CommRing A] [Algebra K A]

/-- A test on probes in algebra `A`. It may itself carry arbitrarily
many passive experiments and may make arbitrary linear observations. -/
abbrev Back (E K A : Type) [Field K] [CommRing A] [Algebra K A] :=
  Sheet E (A →ₗ[K] K)

def Back.applyTo (s : Back E K A) (x : Sheet E A) : Sheet E K :=
  s.zipWith x fun g a => g a

/-- Form a new test by incorporating a probe. -/
def Back.adjoin (s : Back E K A) (x : Sheet E A) : Back E K A :=
  s.zipWith x fun g a => g.comp (LinearMap.mul K A a)

end OAI.NumberTheory.Langlands.Bose
