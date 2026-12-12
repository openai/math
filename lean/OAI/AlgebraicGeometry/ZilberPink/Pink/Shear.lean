module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms

/-!
# Shear test for geometric reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexOrder

/-- Input for a Jacobi domain point, via unipotent shear coordinates. -/
structure Shear where
  V : Type
  [finite : Fintype V]
  [dec : DecidableEq V]
  nonempty : Nonempty V
  ψ : Matrix V V ℂ
  rat : IsRationalPoint ℚ ψ
  skew : ψᵀ = -ψ
  h : Hodge (QGrp.gl V)
  real : h.Real
  types (s) :
    (h.rep s).val =
      (((s.1 : ℂ) + s.2) / 2) • 1 +
      (((s.1 : ℂ) - s.2) / (2 * Complex.I)) • (h.rep iDel).val
  sim (s) :
    (h.rep s).valᵀ * ψ * (h.rep s).val = ((s.1 : ℂ) * s.2) • ψ
  positive : Matrix.PosDef (-(ψ * (h.rep iDel).val))
  v : V → ℂ
  vr : IsRationalPoint ℝ v
  c : ℂ

attribute [instance] Shear.finite Shear.dec

namespace Shear

variable (S : Shear)

abbrev frames := Unit ⊕ S.V ⊕ Unit

def lifts (x : ℂ) (w : S.V → ℂ) (y : ℂ) : S.frames → ℂ :=
  Sum.elim (fun _ => x) (Sum.elim (x • S.v + w)
    (fun _ => S.c * x + S.v ⬝ᵥ (S.ψ *ᵥ w) + y))

/-- This seat realizes the requested shear. -/
def Realized (m : PointedDomain) : Prop :=
  ∃ (z : m.dom) (ρ : m.P.Rep S.frames), ∀ s x w y,
    (ρ.rep (m.h z s)).val *ᵥ S.lifts x w y =
      S.lifts x ((S.h.rep s).val *ᵥ w) ((s.1 : ℂ) * s.2 * y)

end Shear
