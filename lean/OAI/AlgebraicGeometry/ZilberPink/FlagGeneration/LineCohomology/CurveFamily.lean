module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology


open Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
variable {B : BoundaryPair E ι}

/-- Fixed geometry: parameters (w,b), exists_legendre coordinate z,
relative vector fields. -/
structure Geometry (B : BoundaryPair E ι) extends Plain.Strip B.toPlain where
  /-- Relative degree = degree of puncture polynomial minus one. -/
  d : ℕ
  pos : 0 < d
  /-- Speed coordinate: varying u scales w to first order. -/
  u : ι
  /-- Correction to lift each relative derivation tangent to punctures. -/
  k : Option ι → Polynomial B.A

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem bedShrinks (B : BoundaryPair E ι) : B.open.Shrinks B.toPlain :=
  fun x h => ((B.good_open x).mp h).1

namespace Geometry
variable (G : Geometry B)

/-- Interior. -/
def «open» : Plain.Strip B.open :=
  G.shrink (bedShrinks B)

theorem interior : G.open.total.Shrinks G.total :=
  G.shrink_total (bedShrinks B)

abbrev H := G.total.H
abbrev U := G.open.total.H

def fac (B : BoundaryPair E ι) : Option ι → B.A
  | none => B.X none
  | some _ => 1

/-- vanishing w -/
def Edge (p : B.H.Pt) : Prop := p (B.X none) = 0

def Special (p : B.H.Pt) (c : ℂ) : Prop := Edge p ∧ c = 0

/-- At w=0 a z-vector-field coefficient, compatible with z-scaling
near the collision. -/
def Scaling (p : B.H.Pt) (k : ℂ[X]) : Prop :=
  ∃ t : ℂ[X], k * X = G.eval p * t ∧ t.coeff 0 = ((G.eval p).coeff 2)⁻¹

/-- Two points at the boundary varying only in u coordinate. -/
def Scales (p q : B.H.Pt) : Prop :=
  Edge p ∧ Edge q ∧ ∀ i, i ≠ G.u → B.coord p (some i) = B.coord q (some i)

structure Good : Prop where
  monic : G.poly.Monic
  degree : G.poly.natDegree = G.d+1
  zero : G.poly.coeff 0 = 0
  double (p) : Edge p →
    (G.eval p).coeff 1 = 0 ∧ (G.eval p).coeff 2 ≠ 0
  simple (p c) : (G.eval p).eval c = 0 → ¬ Special p c →
    (derivative (G.eval p)).eval c ≠ 0
  lift (a : Option ι) : ∃ dg : Polynomial B.A,
    (∀ j, dg.coeff j = fac B a * B.partialD a (G.poly.coeff j)) ∧
      G.poly ∣ dg + G.k a * derivative G.poly
  scaling (p) : Edge p → G.Scaling p ((G.k none).map p.toRingHom)
  speed (p) : Edge p → G.Scaling p
    (B.coord p (some G.u) • ((G.k (some G.u)).map p.toRingHom))
  static (p q) : G.Scales p q → G.eval p = G.eval q
  static' (p : B.H.Pt) (j) : Edge p → p (B.partialD (some G.u) (G.poly.coeff j)) = 0

/-- dR and Betti index, with labels k=0,...,d−1 for powers of z. -/
abbrev Index (n : Type) := Fin G.d × n

/-- Maps of markings chosen once. -/
structure Choice where
  openBase : Pass G.U B.U
  lift : Pass G.U G.H

variable {G}

def Choice.Fiber (M : G.Choice) (b : B.U.Mark) : Set G.U.Mark :=
  {x | M.openBase.lift x = b}

structure Choice.Good (M : G.Choice) : Prop where
  base : M.openBase.toHom = G.open.base
  incl : M.lift.toHom = G.interior.incl
  simple (b) : SimplyConnectedSpace (M.Fiber b)
