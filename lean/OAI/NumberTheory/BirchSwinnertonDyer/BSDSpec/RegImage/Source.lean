module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Operations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The regulator source

For motivic cohomology in positive K-degree, use the rational K/Adams
definition. Our regulator result applies to an elliptic curve; for that
use an affine replacement.

Here the affine replacement of E is Sym²(E ∖ {0}) with the sum map.
Take primitives in stable GL homology in degree 2n, then the
2^(n+1) eigenspace of the second Adams operation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Slat

variable (G : Type) [Group G]

/-- Homogeneous bar chains of degree d, modulo right translation
(representatives with head 1; degeneracies retained). -/
def Graded (d : ℕ) : Submodule ℚ (Chain G) :=
  Finsupp.supported ℚ ℚ {s : Slat G | s.len = d ∧ s.head = 1}

variable {G}

def bd : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ (fun s => s.delta.mapRange Int.cast (Int.cast_zero ..))

def push {H : Type} [Group H] (f : G →* H) : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.lmapDomain ℚ ℚ (map f)

variable (G)

def Cycle (d : ℕ) : Submodule ℚ (Chain G) :=
  Graded G d ⊓ LinearMap.ker bd

def Boundary (d : ℕ) : Submodule ℚ (Chain G) :=
  (Graded G (d + 1)).map bd

/-- Cycles with primitive homology class. -/
def Primitive (d : ℕ) : Submodule ℚ (Chain G) :=
  Cycle G d ⊓ (Boundary (G × G) d).comap (
    push ((MonoidHom.id G).prod (.id G)) -
    push (MonoidHom.inl G G) -
    push (MonoidHom.inr G G))

end Slat

open Slat

/-- The rational K-group (in degree d > 0), with Adams operation ψ².

This structure specifies it by generators and relations: take stable
primitive cycles modulo stable boundaries. Adams via tensor and exterior
squares. -/
structure RationalK (R : Type) [CommRing R] (d : ℕ) extends Operations R where
  K : Type
  [add : AddCommGroup K]
  [moduleQ : Module ℚ K]
  cls (r : ℕ) : Primitive (SquareGL R r) d →ₗ[ℚ] K
  cls_pad {r s : ℕ} (h : r ≤ s) (β : Primitive (SquareGL R r) d) :
    ∃ hβ, cls s ⟨push (pad h) β, hβ⟩ = cls r β
  kernel {r : ℕ} (β : Primitive (SquareGL R r) d) :
    cls r β = 0 ↔
      ∃ (s : ℕ) (h : r ≤ s), push (pad h) β ∈ Boundary (SquareGL R s) d
  cover (r : ℕ) (x : K) : ∃ s, r ≤ s ∧ ∃ β, cls s β = x
  ψ : K →ₗ[ℚ] K
  ψ_cls {r : ℕ} (β : Primitive (SquareGL R r) d) :
    ∃ h₁ h₂, ψ (cls r β) =
      cls _ ⟨push (tensor r) β, h₁⟩ - (2 : ℚ) • cls _ ⟨push (wedge r) β, h₂⟩

attribute [instance] RationalK.add RationalK.moduleQ

variable {R : Type} [CommRing R] {d : ℕ}

/-- Weight m part; this gives motivic cohomology of bidegree
(2m−d, m), for an affine smooth scheme with coordinate ring R
(or after affine replacement; as here we are over ℚ throughout
and d > 0). -/
def RationalK.motivic (M : RationalK R d) (m : ℕ) : Submodule ℚ M.K :=
  LinearMap.ker (M.ψ - ((2 : ℚ) ^ m) • LinearMap.id)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
