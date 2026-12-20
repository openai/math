module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
# Euler characteristic of a sheaf of modules

Use with coherent modules on schemes proper over k.
The total definitions use `finrank` (junk value in infinite dimension)
and `finsum` (junk value for infinite support).
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {k : Type} [Field k]

/-- Dimension of H^i(X,M). -/
def h (M : X.Mod) (f : X ⟶ Sp k) (i : ℤ) : ℕ :=
  letI := M.scalar f.spSections
  Module.finrank k (M.H i)

/-- Euler characteristic. -/
def euler (M : X.Mod) (f : X ⟶ Sp k) : ℤ :=
  ∑ᶠ i : ℕ, (-1)^i * (M.h f i : ℤ)

end OAI.NumberTheory.Transcendence.ModSh
