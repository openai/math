module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment

/-!
# Repeated gate motion

A register made of B copies of alphabet α (typically B=n²). Its flag
is allowed to be a tensor of different charges on sub-registers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {I : Type} {c : Clock I} {b : I → ℕ}

namespace Spool

/-- Register layout. -/
abbrev Layout (b : I → ℕ) (α : Type) (X : PureWire c) :=
  ∀ i, X.idx i ≃ (Fin (b i) → α)

variable {α β : Type} {X Y : PureWire c}

def zip (e : Layout b α X) (d : Layout b β Y) :
    Layout b (α × β) (X.tensor Y) :=
  fun i => ((e i).prodCongr (d i)).trans (Equiv.arrowProdEquivProdArrow ..).symm

def code (e : Layout b α X) (p : α ≃ β) : Layout b β X :=
  fun i => (e i).trans (.arrowCongr (.refl _) p)

/-- Matrix repeated along a layout. -/
def power (e : Layout b α X) (T : Matrix α α ℚ) : X.Mat X :=
  fun i => Matrix.of fun u v => ∏ j, T (e i u j) (e i v j)

end Spool
open Spool

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]

/-- A flag of product form on a register layout. -/
inductive Spool (F : Frame c K) (b : I → ℕ) :
    (α : Type) → (X : PureWire c) → Layout b α X → F.Flag X → Prop where
  | single {α} [Finite α] [Nonempty α] {X} (e : Layout b α X)
      (energy : ∀ᶠ i in c.U.f, X.energy i = b i * Real.log (Nat.card α))
      {x : Assignment F} {v} (hx : x.Gaussian v) :
      Spool F b α X e (x.flag X)
  | tensor {α X e f β Y d g} (hf : Spool F b α X e f) (hg : Spool F b β Y d g) :
      Spool F b (α × β) (X.tensor Y) (zip e d) (F.pack X Y f g)
  | recode {α X e f β} (hf : Spool F b α X e f) (p : α ≃ β) :
      Spool F b β X (code e p) f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
