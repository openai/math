module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Hall
public import OAI.NumberTheory.Langlands.BlochKato.SW.Cut
public import OAI.NumberTheory.Langlands.BlochKato.Test.Data

/-!
# Numerical input for energy tests

Zero-weight spectral data. Detuning uses the positive Hermitian
operator measuring how far a unitary is from 1. A projection field can
take any real polynomial in the detuning of geometric Frobenius, even
a different polynomial in each phase.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def detune (F : Matrix ι ι ℂ) := (1-F)ᴴ * (1-F)
def crowd (F : Matrix ι ι ℂ) := (1+F)ᴴ * (1+F)

/-- Real polynomial in a matrix. -/
inductive Blend (A : Matrix ι ι ℂ) : Matrix ι ι ℂ → Prop
| self : Blend A A
| const (s : ℝ) : Blend A (s • 1)
| add {X Y} : Blend A X → Blend A Y → Blend A (X+Y)
| mul {X Y} : Blend A X → Blend A Y → Blend A (X*Y)

/-- A projection at spectral value t. -/
structure TunedTo (F P : Matrix ι ι ℂ) (t : ℝ) : Prop where
  proj : IsProj P
  tuned : detune F * P = t • P
  blend : Blend (detune F) P

end

abbrev Cub (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

def wheel (B : Movie K n 1) (p : B.C.split) (x : B.C.base.G) :=
  B.τ.T ((x * B.C.phiBase p * x⁻¹)⁻¹)

def demand (B : Movie K n 1) (p : B.C.split) :=
  ∫ x, tr (crowd (wheel B p x)) / n ∂haarProb B.C.base.G

structure Angles (B : Movie K n 1) (p : B.C.split) (P : B.C.base.G → Cub n)
    (η β : ℝ) : Prop where
  continuous : Continuous P
  mean : (∫ x, P x ∂haarProb B.C.base.G) = β • 1
  tuned (x) : ∃ t ≥ 4 - η^2, TunedTo (wheel B p x) (P x) t

def stretch (B : Movie K n 1) (x : ℝ) :=
  Real.exp ((1+2*B.d) * |x|)

structure Knobs (_B : Movie K n 1) where
  C : ℝ
  kernel : ℝ → ℝ → ℝ

namespace Knobs
variable (d : Knobs B)

def input : Input B.C.split where
  w := -(B.τ.w : ℝ)
  rank := bulk n / block n
  J := B.C.mask.d
  len p := logPrime p
  d := demand B
  projects p η β := ∃ P, Angles B p P η β
  C := d.C
  stretch := stretch B
  kernel := d.kernel

lemma weight_eq : d.input.w = 0 ↔ B.τ.w = 0 := by simp [input]

lemma weight_pos : 0 < d.input.w ↔ B.τ.w < 0 := by simp [input]

end Knobs

end OAI.NumberTheory.Langlands.BlochKato.SW
