module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SheetFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Stack flags and charge widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

/-- Diagonal sign given by bits (1 = negate). -/
def diagSign (a : ι → ZMod 2) : C.Arr :=
  s.diag s fun i => if a i = 0 then (s.part i).id else -(s.part i).id

/-- Diagonal projector onto a subset of summands. -/
def diagInd (U : Set ι) : C.Arr :=
  s.diag s fun i => if i ∈ U then (s.part i).id else (s.part i).zero (s.part i)

variable [C.Length] [C.Complete]

/-- Direct sum of flags. -/
def boxFlag (x : ∀ i, (s.part i).Flag) : s.total.Flag :=
  s.total.ofCuts fun t => s.box fun i => (x i).atCut t

/-- Split charge given by real labels of summands. -/
def chargeFlag (c : ι → ℝ) : s.total.Flag :=
  s.boxFlag fun i => anchor (c i)

/-- Width against the charge (unnormalized). -/
def width (x : s.total.Flag) (c : ι → ℝ) : ℝ :=
  -pair x (s.chargeFlag c) - pair x (s.chargeFlag (-c))

/-- Sign displacement (unnormalized). -/
def dispSign (x : s.total.Flag) (a : ι → ZMod 2) : ℝ :=
  dist x ((s.diagSign a).pushFlag s.total x)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
