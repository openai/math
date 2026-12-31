module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.Langlands.Bose.Measure
public import OAI.NumberTheory.Langlands.Bose.Mask
public import OAI.NumberTheory.Langlands.Bose.ProbeBasic
public import Mathlib.Algebra.Polynomial.Basic

/-! # Mask sheet realization -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor Polynomial _root_.MeasureTheory


/-- Incremental normalizer in adding a clipping clause, at each momentum. -/
def maskKernel (m : Mask Space) (c : Clause Space) (z : Space) : ℝ :=
  max (c.profile z) (m.profile z) - aff c.o z

/-- Mask experiment in a probe algebra. To clip a mask read, read the mask
on the *sum* of the actual value with a fresh indeterminate; tap and
extract coefficients in the indeterminate as prescribed by the clipping
clause. Includes the (negative) normalizer in the scores. -/
def Mask.sheet (m : Mask Space) {A : Type} [CommRing A] (b : ℝ) (y : A) : Sheet Space A :=
  match m with
  | base c => (c.endpoints.map fun e => tap b e y).prod
  | clip m c =>
      let s : Sheet Space (Polynomial A) := m.sheet b (C y + X)
      let u : Sheet Space (Polynomial A) :=
        (c.more.map fun e => tap b e X).prod
      let root : Sheet Space ℕ :=
        Sheet.mk (.single c.o.1 (fun n : ℕ => -(n * (c.o.2 / b)))) id
      ((s * u).zipWith root fun f n => f.coeff n).shift
        (-(∫ z, maskKernel m c z ∂(beta b)))

def Lens.sheet (l : Lens Space) {A : Type} [CommRing A] (b : ℝ) (y : A) : Sheet Space A :=
  (l.masks.map fun m => m.sheet b y).prod

end OAI.NumberTheory.Langlands.Bose
