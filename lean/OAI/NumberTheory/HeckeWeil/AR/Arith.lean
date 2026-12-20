module

public import OAI.NumberTheory.HeckeWeil.AR.Flags
public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.Register

/-!
# Bundled AR register with arithmetic geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

/-- Specialization of an object to a local window of length parameter t. -/
def specialize {X : Type*} [Flags X] {Y : Type*}
    (R : X → Y) (U : Obj X) (t : ℝ) : Y :=
  R (dil t (ind U))

universe u v

/-- Arithmetic data with flag presentation of generic. See `ArithReg`
for passage to `Register`. -/
structure Arith {ι : Type v} (ν : ι → ℝ) where
  X : Type u
  Y : ι → Type u
  [flags : Flags X]
  [localBT : ∀ i, WBT (Y i)]
  R : ∀ i, X → Y i
  h : X → WithTop ℝ
  arith : Arithmetic ν R h
attribute [instance] Arith.flags Arith.localBT

variable {ι : Type*} {ν : ι → ℝ}

abbrev Arith.L (a : Arith ν) := Obj a.X
abbrev Arith.ht (a : Arith ν) (U : a.L) := a.h (ind U)
abbrev Arith.spec (a : Arith ν) (i : ι) : a.L → ℝ → a.Y i := specialize (a.R i)

end OAI.NumberTheory.HeckeWeil.AR
