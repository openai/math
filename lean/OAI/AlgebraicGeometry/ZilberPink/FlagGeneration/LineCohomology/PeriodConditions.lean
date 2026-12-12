module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Coefficients
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Variation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Single output *without* uniformity conditions

See LineCohomology plans. We define the required predicate on reeds W constructed
as first periods. In particular we specify:
* comparison via primitives;
* at the boundary: residue and monodromy;
* speed;
* a width estimate.
-/

open Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

variable {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

open HodgeMetric

namespace Geometry

/-- The intuitive residue of the low forms. Factor `1/h(0)` when
`g=z² h`; only k=0 contributes. -/
def R (G : Geometry B) (n : Type) [DecidableEq n]
    (p : B.H.Pt) : Matrix n (G.Index n) ℂ :=
  ((G.eval p).coeff 2)⁻¹ • Matrix.of fun i j =>
    if j.1.val = 0 ∧ i = j.2 then 1 else 0

end Geometry

namespace Line
open Geometry
variable (T : Line G n) (M : G.Choice)

/-- For each W column k,i a differential in z: low polynomial form,
evaluated in Betti coordinates. -/
def differential (s : G.H.Mark) : Matrix n (G.Index n) ℂ := .of fun i j =>
  let p := G.H.loc s
  let z := p G.z
  z ^ j.1.val * (T.split.P s).val i j.2 / (G.eval (G.base.pt p)).eval z

open Filter _root_.Topology

variable (W : PeriodVariation B (G.Index n))

/-- Primitive matrix property:
the columns of (F;P) transform by the shift for L,
and d_z F = differential for our columns. -/
structure Primitive (F : G.U.Mark → Matrix n (G.Index n) ℂ) : Prop where
  shift (s t h) :
    (F t).fromRows (W.P (M.openBase.lift t)).val =
      ((T.L.shift s t h).val.map (algebraMap ℚ ℂ)) *
        (F s).fromRows (W.P (M.openBase.lift s)).val
  dz (b : B.U.Mark) (y : ℂ → G.U.Mark) (z : ℂ) : ContinuousAt y z →
    (∀ᶠ t in 𝓝 z, y t ∈ M.Fiber b ∧ G.U.loc (y t) G.open.z = t) →
    HasDerivAt (F ∘ y) (T.differential (M.lift.lift (y z))) z

/-- A high logarithmic form vanishing at z=0. -/
def High (p : B.H.Pt) (h : ℤ) : Prop :=
  (∀ i, h ≤ T.V.grade i ∧ T.V.grade i ≤ T.V.w-h) ∧
  ∃ a : n → ℂ[X], a ≠ 0 ∧
    (∀ i, (a i).coeff 0 = 0) ∧ (∀ i, LogLattice.Deg (a i) (G.d + T.K.δ i)) ∧
    ∀ i, T.V.grade i < T.V.w-h → ((T.rack p).S.val *ᵥ a) i = 0

structure Boundary (p : B.H.Pt) : Prop where
  onto : Function.Surjective (G.R n p).mulVec
  kernel : LinearMap.ker (G.R n p).mulVecLin =
    LinearMap.ker ((W.ω none).map p).mulVecLin
  commute : G.R n p * (W.ω none).map p = T.A p * G.R n p
  filt (j) :
    (W.Fd p j).map
      (((T.rack p).S.val.map (·.coeff 0)) * G.R n p).mulVecLin ≤
        OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration T.V.grade (j-1)
  speed : B.coord p (some G.u) • (W.ω (some G.u)).map p = (W.ω none).map p
  width (h) : T.High p h →
    W.Fd p h = ⊤ ∧
    W.Fd p (h+1) ⊔ LinearMap.range ((W.ω none).map p).mulVecLin ≠ ⊤

/-- Desired periodVariation-theoretic result. -/
structure SweepEstimates : Prop where
  rod : W.toArithmeticSystem = T.X
  good : W.Good
  weight : W.w = T.V.w + 1
  primitive : ∃ F, T.Primitive M W F
  boundary (p) : Edge p → T.Boundary W p
  scales (p q) : G.Scales p q →
    W.Fd p = W.Fd q ∧ (W.ω none).map p = (W.ω none).map q
