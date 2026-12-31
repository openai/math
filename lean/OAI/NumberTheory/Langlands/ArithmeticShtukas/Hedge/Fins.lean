module

public import OAI.NumberTheory.Langlands.MotionPoint

/-!
# The finite point census

Witnesses both prolongation compatibility and placement compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

structure FinPrint (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] where
  abv : AbsoluteValue (AlgClosure ℚ) ℝ
  D : ClosedSubgroup (TimeGroup K)

variable [Stabilizers K]

def FinPrint.read (x : PlacePt K) : FinPrint K := ⟨x.abv, x.D⟩

variable (K)

def fins : Set (FinPrint K) :=
  {y | ∃ (x : PlacePt K) (p : FinPlace ℚ), x.rational = p ∧ FinPrint.read x = y}

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
