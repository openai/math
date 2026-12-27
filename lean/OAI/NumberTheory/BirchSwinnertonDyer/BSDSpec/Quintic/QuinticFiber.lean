module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticData

/-!
# Eighty classes from two traces

Specification of the Tate–Shafarevich classes on the trace kernel A,
in terms of explicit cocycles.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
open Three89 Abelian

/-! ## Identification of the varieties -/

abbrev W (K : Type) [Field K] [CharZero K] := Elliptic.Points F1 K

open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def forward (A : Points ℚ) (g : K →ₐ[ℚ] L) : A.pts K →+ A.pts L :=
  A.map g.toRingHom g.comp_algebraMap

open scoped Classical

/-- F is the elliptic curve in question. -/
structure Model (F : Points ℚ) where
  chart (K : Type) [Field K] [CharZero K] : F.pts K ≃+ W K
  natural {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (g : K →ₐ[ℚ] L) (x : F.pts K) :
    chart L (forward F g x) = Point.map g (chart K x)

variable {H : IntermediateField ℚ ℂ}

/-- A is the quintic trace kernel for F. -/
structure Kernel (d : FieldData H) (F A : Points ℚ) where
  chart {K : Type} [Field K] [CharZero K] (i : H →ₐ[ℚ] K) : A.pts K →+ (Five → F.pts K)
  injective {K : Type} [Field K] [CharZero K] (i : H →ₐ[ℚ] K) :
    Function.Injective (chart i)
  image {K : Type} [Field K] [CharZero K] (i : H →ₐ[ℚ] K) (x) :
    (∃ y, chart i y = x) ↔ ∑ k, x k = 0
  natural {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (i : H →ₐ[ℚ] K) (j : H →ₐ[ℚ] L) (g : K →ₐ[ℚ] L)
    (a : Five) (h : ∀ z, g (i z) = j (d.rot a z)) (x r) :
    chart j (forward A g x) r = forward F g (chart i x (r-a))

/-! ## Coding the classes -/

abbrev Ω := AlgebraicClosure ℚ
abbrev Code := ℤ × (Five → ℤ)

def Trivial (c : Code) : Prop :=
  5 ∣ c.1 ∧ ∀ r, 2 ∣ (c.2 r - c.2 0)

def Boundary (A : Points ℚ) (z : Galois ℚ → A.geom) : Prop :=
  ∃ x, ∀ g, z g = A.act g x - x

variable {d : FieldData H} {F A : Points ℚ}

/-- The point is in the affine chart, with coordinates (x,y). -/
def Coord (M : Model F) (p : F.pts K) (x y : K) : Prop :=
  ∃ hy, M.chart K p = .some x y hy

structure Coding (M : Model F) (N : Kernel d F A) where
  P : F.pts Ω
  i : H →ₐ[ℚ] Ω
  u : Ω
  S : Five → F.pts Ω
  P_eq : Coord M P 13 33
  sq : u^2 = 11
  S_eq (r) : ∃ y, let t := i (d.rot r d.b); Coord M (S r) (4*t*(t+2)) y
  rotates (g : Galois ℚ) (a : Five) (h : ∀ z, g (i z) = i (d.rot a z)) (r) :
    F.act g (S r) = if g u = u then S (r+a) else -(S (r+a))
  /-- First component: coefficient of the connecting class for P.
  Remaining components: coefficients of the quadratic classes
  (indexed by powers of the shift). -/
  z : Code →+ (Galois ℚ → A.geom)
  formula (g : Galois ℚ) (a : Five) (h : ∀ x, g (i x) = i (d.rot a x)) (c r) :
    N.chart i (z c g) r =
      c.1 • ((if r = a then P else 0) - (if r = 0 then P else 0)) +
      if g u = u then 0 else ∑ j, c.2 j • (S (r+j) - S (r+j+1))
  locally (C c) : LocallySplit A C (z c)
  boundary (c) : Boundary A (z c) ↔ Trivial c

/-- The given classes account for all of Sha. -/
def Coding.Exhaustive {M : Model F} {N : Kernel d F A} (X : Coding M N) : Prop :=
  ∀ C, Nat.card (Sha A C) = 80 ∧
  ∀ w, LocallySplit A C w → ∃ c, Boundary A (w - X.z c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
