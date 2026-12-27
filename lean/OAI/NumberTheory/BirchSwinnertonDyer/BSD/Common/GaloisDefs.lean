module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge

/-!
# Galois action on path modules, concrete definition

We work over an algebraically closed field K, with varying embeddings `e : K →+* ℂ`.
Equality of transport along two paths in distinct fibers is tested on finite étale covers.
`IsGal` is the finite test characterization of the ℓ-adic realization on a truncated path
module. Thus comparison statements in the literature which identify the action on profinite
paths descend directly to this specification: ordinary paths are dense for finite tests,
which can include a cover detecting a whole truncated path image at a finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common
open scoped Analytic

variable {K L : Type} [Field K] [Field L]

namespace Sch

variable (X : Sch K)

abbrev geometric (e : K →+* L) (x : X.pts K) : X.pt e := X.map e rfl x

class IsAffineCurve : Prop where
  affine : IsAffineHom X.scheme.hom
  smoothDim : SmoothOfRelativeDimension 1 X.scheme.hom
  connected : GeometricallyConnected X.scheme.hom

attribute [instance low] IsAffineCurve.affine IsAffineCurve.smoothDim IsAffineCurve.connected

instance (priority := low) [X.IsAffineCurve] : Smooth X.scheme.hom :=
  SmoothOfRelativeDimension.smooth 1 _

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

instance [X.IsAffineCurve] (e : K →+* L) : (X.bc e).IsAffineCurve where
  affine := MorphismProperty.of_isPullback (X.isPullback_bc e) (IsAffineCurve.affine (X:=X))
  smoothDim :=
    MorphismProperty.of_isPullback (X.isPullback_bc e) (IsAffineCurve.smoothDim (X:=X))
  connected :=
    MorphismProperty.of_isPullback (X.isPullback_bc e) (IsAffineCurve.connected (X:=X))

end Sch

namespace TruncPath

structure Cover (X : Sch K) where
  Y : Sch K
  f : Y ⟶ X
  etale : Etale f.scheme.left
  fin : IsFinite f.scheme.left

variable {X : Sch K} {d : ℕ} {a b : X.pts K} {ℓ : ℕ} {e e' : K →+* ℂ}

/-- Fiber over a rational point. -/
abbrev Cover.fiber (D : Cover X) (a : X.pts K) := {y : D.Y.pts K // D.f.app _ y = a}

def Cover.arch (D : Cover X) (e : K →+* ℂ) : C(D.Y.pt e, X.pt e) :=
  ⟨D.f.app e, D.f.continuous_app e⟩

theorem Cover.arch_fiber (D : Cover X) (e : K →+* ℂ) (y : D.fiber a) :
    D.arch e (D.Y.geometric e y.1) = X.geometric e a :=
  (D.f.naturality e rfl y.1).trans (congrArg (X.geometric e) y.2)

/-- Transport in the fiber via path lifting. -/
def Cover.Reaches (D : Cover X) (p : Arc (X.geometric e a) (X.geometric e b))
    (y : D.fiber a) (z : D.fiber b) : Prop :=
  ∃ q : Arc (D.Y.geometric e y.1) (D.Y.geometric e z.1),
    q.map (D.arch e) = p.cast (D.arch_fiber e y) (D.arch_fiber e z)

abbrev SectArc (X : Sch K) (a b : X.pts K) (e : K →+* ℂ) :=
  Arc (X.geometric e a) (X.geometric e b)

abbrev SectP (X : Sch K) (R : Type*) [CommRing R] (d : ℕ) (a b : X.pts K)
    (e : K →+* ℂ) :=
  P R d (X.geometric e a) (X.geometric e b)

def Matches (tests : List (Cover X)) (p : SectArc X a b e) (q : SectArc X a b e') : Prop :=
  ∀ D ∈ tests, D.Reaches p = D.Reaches q


/-- Galois characterization at finite level. -/
def IsGalFinite {m : ℕ} (u : SectP X (ZMod m) d a b e →ₗ[ZMod m] SectP X (ZMod m) d a b e') :
    Prop :=
  ∀ (p : SectArc X a b e) (tests : List (Cover X)), ∃ q : SectArc X a b e',
    Matches tests p q ∧ u (cls _ d p) = cls _ d q

variable [Fact ℓ.Prime]

def padicReduce (n : ℕ) : SectP X ℤ_[ℓ] d a b e →+ SectP X (ZMod (ℓ ^ n)) d a b e :=
  letI := (PadicInt.toZModPow (p:=ℓ) n).toAlgebra
  (extend (ZMod (ℓ ^ n))).toAddMonoidHom

def IsGalIntegral (u : SectP X ℤ_[ℓ] d a b e →ₗ[ℤ_[ℓ]] SectP X ℤ_[ℓ] d a b e') : Prop :=
  ∀ n, ∃ v, IsGalFinite v ∧ ∀ x, padicReduce n (u x) = v (padicReduce n x)

/-- Galois characterization over the ℓ-adic field. -/
def IsGal (u : SectP X ℚ_[ℓ] d a b e →ₗ[ℚ_[ℓ]] SectP X ℚ_[ℓ] d a b e') : Prop :=
  ∃ v, IsGalIntegral (ℓ:=ℓ) v ∧ ∀ x, u (extend ℚ_[ℓ] x) = extend ℚ_[ℓ] (v x)

section
variable (X) (d) (a b) (ℓ) (e e')

/-- The map characterized by Galois transport (when it exists uniquely). -/
def gal : SectP X ℚ_[ℓ] d a b e →ₗ[ℚ_[ℓ]] SectP X ℚ_[ℓ] d a b e' :=
  Classical.epsilon IsGal

end

end TruncPath

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
