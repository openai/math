module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Multi
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Quaternion
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD.C11

abbrev Roster (a : ℕ) := Fin (4*a) → Multi a
abbrev Photo (a : ℕ) := Roster a × Roster a × Rot a

variable {a : ℕ}

def Roster.eval (z : ℍ) (t : Fin (4*a) → ℤ) (y : Roster a) : Multi a :=
  (∑ i, t i • y i) ⬝ᵣ z

def Photo.eval (z z' : ℍ) (t t' : Fin (4*a) → ℤ) (p : Photo a) : Multi a :=
  Roster.eval z t p.1 + p.2.2 (Roster.eval z' t' p.2.1)

variable {C : Stage} [C.Full] [C.Tensor]

/-- Unary coordinates and pair observations. Does not itself assert the cocycle. -/
structure RotFrame (a : ℕ) (X : C.Obj) where
  Y : Label X.Cut (Roster a)
  obs : Label (X ⊗ₒ X).Cut (Photo a)
  compact : IsCompact Y.mass.support
  indep {y} : y ∈ Y.mass.support → LinearIndependent ℝ y
  fst : obs.map Prod.fst = Y.left X
  snd : obs.map (fun p => p.2.1) = Y.right X

def RotFrame.R {X : C.Obj} (f : RotFrame a X) : Label (X ⊗ₒ X).Cut (Rot a) :=
  f.obs.map (fun p => p.2.2)

end OAI.NumberTheory.BSD.C11
