module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Ports — Betti predicates

See `Pantry.Moorings` in Moorings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

open AlgebraicGeometry in
/-- Representable by a smooth geometrically connected scheme of finite type. -/
def GroupModel (X : Points ℚ) : Prop :=
  ∃ m : X.Model, Smooth m.obj.hom ∧ QuasiCompact m.obj.hom ∧
    GeometricallyConnected m.obj.hom

/-- One-parameter subgroup of period one. The velocity condition provides differentiability
at 0 (see `Velocity`). -/
def Period (X : Points ℚ) (c : ℝ →+ X.pts ℂ) : Prop :=
  c 1 = 0 ∧ ∃ v, (X.over ℂ).Tangent v ∧ Velocity ℂ (X.over ℂ) c v

def toComplex (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (X : Points ℚ) :
    X.geom →+ X.pts ℂ :=
  X.map j.toRingHom j.comp_algebraMap

def conjugate (X : Points ℚ) : X.pts ℂ →+ X.pts ℂ :=
  X.map (starRingEnd ℂ) (Subsingleton.elim _ _)

open scoped Matrix

/-- A basis of Betti homology realizing the given profile.

Model homology by closed one-parameter subgroups (equivalently, periods in the Lie
algebra): `path` maps lattice coordinates to these. Compatibility with the ℓ-adic
action is given explicitly at every prime-power level: evaluate each loop at
`1/ℓ^n` to obtain a torsion point, viewed via `j`.
-/
structure Betti (V : Profile) (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (X : Points ℚ) where
  model : GroupModel X
  path : (V.ι → ℤ) →+ (ℝ →+ X.pts ℂ)
  injective : Function.Injective path
  range (c) : Period X c ↔ ∃ v, path v = c
  conj (v) (t : ℝ) : path (V.conj *ᵥ v) t = conjugate X (path v t)
  torsion (p : Nat.Primes) (n : ℕ) (v) :
    ∃ x : X.geom, path v ((p.val : ℝ)^n)⁻¹ = toComplex j X x ∧
      ∀ (g : Galois ℚ) (w : V.ι → ℤ),
        (∀ i, PadicInt.toZModPow n ((V.act p g *ᵥ fun k => (v k : ℤ_[p])) i) = w i) →
        path w ((p.val : ℝ)^n)⁻¹ = toComplex j X (X.act g x)

def PinsBetti (V : Profile) (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (X : Points ℚ) : Prop :=
  Nonempty (Betti V j X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
