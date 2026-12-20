module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Shear
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Tests

/-!
# Target numeric profiles

These are the facts the trace calculations have to supply.
All lengths measure prime-part cardinals on finite groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx Sel

structure Profile (ℓ : ℕ) (C : Cx) : Prop where
  fin (i : ℤ) : Finite (C.H i)
  low : Subsingleton (C.H 0)
  high : Subsingleton (C.H 4)
  euler : len ℓ (C.H 2) = len ℓ (C.H 1) + len ℓ (C.H 3)

def net (ℓ : ℕ) (C : Cx) : ℤ := len ℓ (C.H 1) - len ℓ (C.H 3)

abbrev runCx (F : Frame) (ℓ m k : ℕ) := (Wt F (probe ℓ m)).mf (ℓ^k)

/-- Intended w = v(L(1+ℓ^m)) + len Q − v(ν). -/
structure Score (F : Frame) (ℓ m : ℕ) (w : ℤ) : Prop where
  profile (k) (pos : 0 < k) (le : k ≤ m^2) : Profile ℓ (runCx F ℓ m k)
  value : net ℓ (runCx F ℓ m (m^2)) = w

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
