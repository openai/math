module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Plane
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Cover

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Plane BFlag

/--
Surface over the plane, with separated corner values of an extra linear form.
Introduced on an adjusted starting surface; the other sheets
are spectral (projected and Hermitian endpoints).
-/
structure Sheet (k : Type) [Field k] (d : ℕ) where
  X : Scheme.{0}
  p : X ⟶ Plane (Sp k)
  cover : IsCover d p
  two : 2 ≤ d
  integral : IsIntegral X
  integral_D : IsIntegral ((flag p).D 1)
  u : X.Raw
  reg : (flag p).H.Reg u
  a : Side → Fin d → k
  inj (b) : Function.Injective (a b)
  roots (b i) : ∃ σ, σ ≫ p = corner (Sp k) b ∧ σ.rawMap u = Sp.raw (a b i)

variable {k : Type} [Field k] {d : ℕ}

namespace Sheet

attribute [instance] integral integral_D

variable (U : Sheet k d)

abbrev s : U.X ⟶ Sp k := U.p ≫ π _

abbrev F := flag U.p

abbrev D := U.F.D 1

abbrev i : U.D ⟶ U.X := U.F.ι 1

include U in
theorem pos : 0 < d := Nat.lt_of_lt_of_le (by decide) U.two

end Sheet
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
