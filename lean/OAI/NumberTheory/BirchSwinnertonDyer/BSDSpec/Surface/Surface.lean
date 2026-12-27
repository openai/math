module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.CubicChart
public import Mathlib.NumberTheory.Height.NumberField


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Surface

open Abelian

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

/-! ## Fields -/

/-- ℚ(√2), b = √2 − 1. -/
def Quadratic (b : K) : Prop :=
  b^2 = 1 - 2*b ∧ Module.finrank ℚ K = 2

/-- Cubic extension with a root of f(x)=x(x−1)(x−b)−b⁴. -/
def Cut (b : K) (α : M) : Prop :=
  let t := algebraMap K M b
  α * (α - 1) * (α - t) = t^4 ∧ Module.finrank K M = 3

def realCount (i : K →+* ℝ) (M : Type) [Field M] [Algebra K M] :=
  Nat.card {j : M →+* ℝ // j.comp (algebraMap K M) = i}

structure Fields (b : K) (α : M) : Prop where
  generates : IntermediateField.adjoin K {α} = ⊤
  pos : ∃ i : K →+* ℝ, 0 < i b ∧ realCount i M = 3
  neg : ∃ i : K →+* ℝ, i b < 0 ∧ realCount i M = 1
  discr : |NumberField.discr M| = 8^3 * 367

/-! ## The example -/

/-- y²=x(x-u)(x-v) -/
def equation (u v : K) : WeierstrassCurve K :=
  ⟨0, -(u+v), 0, u*v, 0⟩

/-- The two elliptic curves over K and the point on E over M.
AV property included in the results. -/
structure Scene (b : K) (α : M) where
  E : Points K
  chart : E.CubicChart (equation 1 b)
  D : Points K
  chartD : D.CubicChart (equation b (b^2))
  P : E.pts M
  coord : ∃ h, chart.equiv M P = .some α ((algebraMap K M b)^2) h

/-- Endomorphism ring ℤ (for a positive-dimensional AV);
in particular this implies simplicity. -/
def Scalar (X : Points K) : Prop :=
  ∀ f : X.Hom X, ∃ n : ℤ, ∀ {S : Type} [CommRing S]
    (i : K →+* S) (x : X.pt i), f.app i x = n • x

/-- Dimension d, rank r, positive leading coefficient c. -/
structure Stamp (X : Points K) (d r : ℕ) (c : ℝ) : Prop where
  av : X.IsAV
  footing : Footing X
  dim : X.dim = d
  rank : X.rank = r
  pos : 0 < c
  leading : X.euler.HasLeading r c

/-- Torsion count, Sha an odd square (in order). -/
structure Parity (X : Points K) : Prop where
  torsion : torsionOrder X.rational = 4
  sha : ∃ n : ℕ, Odd n ∧ X.shaOrder = n^2

namespace Scene

variable {b : K} {α : M} (S : Scene b α)

abbrev EM := S.E.over M
abbrev A := S.E.res ℚ
abbrev Z := S.D.res ℚ
abbrev B := S.E.traceKernel M

def naive (Q : S.E.pts M) : ℝ :=
  match S.chart.equiv M Q with
  | .zero => 0
  | .some x _ _ => Height.logHeight₁ x

open Filter in
/-- Canonical height of P (twice the origin; sum over M). -/
def HasHeight (H : ℝ) : Prop :=
  Tendsto (fun n : ℕ => S.naive ((2^n : ℕ) • S.P) / 4^n) atTop (nhds H)

/-- Index modulo torsion. -/
def m : ℕ :=
  (AddSubgroup.zmultiples S.P ⊔ (Submodule.torsion ℤ (S.E.pts M)).toAddSubgroup).index

/-- Shape T=|τ| at the place b<0. -/
def Shape (T : ℝ) : Prop :=
  ∃ i : K →+* ℝ, i b < 0 ∧ Ratio.Rectangle (S.E.bc i) T

/-! ## Results -/

structure Geometry : Prop where
  twist : Ratio.Twist S.E S.D b
  nonCM : ¬ Ratio.CM S.E
  conjugate (σ : K →+* K) : σ ≠ .id _ → ¬ S.E.GeomIsogenous (S.E.bc σ)
  foreign (X : Points ℚ) : X.IsAV → ¬ S.E.GeomIsogenous (X.over K)
  simpleA : Scalar S.A
  simpleB : Scalar S.B
  unrelated : ¬ (S.A.over K).GeomIsogenous S.B

structure Numbers : Prop where
  e : Parity S.E
  em : Parity S.EM
  d : Parity S.D
  infinite : ¬ IsOfFinAddOrder S.P
  odd : Odd S.m

/-- Coefficients, ranks, ratio identities and transcendence. -/
structure Comparison (a z c H T : ℝ) : Prop where
  -- a,z central values, c derivative
  a_lead : Stamp S.A 2 0 a
  z_lead : Stamp S.Z 2 0 z
  c_lead : Stamp S.B 2 1 c
  e_lead : Stamp S.E 1 0 a
  d_lead : Stamp S.D 1 0 z
  em_lead : Stamp S.EM 1 1 (a*c)
  height : S.HasHeight H
  positive : 0 < H
  shape : S.Shape T
  comparison : (a*c) / a^3 = S.EM.B / S.E.B^3
  shape_trans : Transcendental ℚ T
  ratio : c / (H * a^2) = (32*T / Real.sqrt 367) *
    ((S.EM.shaOrder : ℝ) / ((S.m : ℝ)^2 * (S.E.shaOrder : ℝ)^3))
  ratio_trans : Transcendental ℚ (c / (H * a^2))
  twist_ratio : z / a = T * ((S.D.shaOrder : ℝ) / S.E.shaOrder)
  twist_trans : Transcendental ℚ (z / a)

/-- For the absolute independence result combine `absolute` with
`Abelian.Strong`. -/
structure Results : Prop where
  geometry : S.Geometry
  numbers : S.Numbers
  ratios : ∃ a z c H T, S.Comparison a z c H T
  absolute : AlgebraicIndependent Ratio.Qbar ![(S.A.B : ℂ), (S.Z.B : ℂ)]

end Scene

structure Theorem : Prop where
  base : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (b : F), Quadratic b
  cut {F : Type} [Field F] [NumberField F] (b : F) : Quadratic b →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : L), Cut b α
  example_case {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
      (b : F) (α : L) :
    Quadratic b → Cut b α → Fields b α ∧ ∃ S : Scene b α, S.Results

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Surface
