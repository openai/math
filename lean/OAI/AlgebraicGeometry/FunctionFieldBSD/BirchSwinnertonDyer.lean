module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Witness
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Reg
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalPoly
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter
open scoped Topology

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.BSD

/-- Evaluate at q^{1-s}. -/
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))

variable (B : Base)

/-- Evaluate L represented by a quotient (junk value if denominator zero). -/
def lValue (num den : Polynomial ℚ) (s : ℂ) : ℂ :=
  atShift B.q num s / atShift B.q den s

/-- Rational continuation of the Euler product. -/
def Continuation (P : B.V → Polynomial ℚ) (num den : Polynomial ℚ) : Prop :=
  den ≠ 0 ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (∀ v, atShift v.q (P v) s ≠ 0) ∧
    atShift B.q den s ≠ 0 ∧
    lValue B num den s ≠ 0 ∧
    HasProd (fun v => (atShift v.q (P v) s)⁻¹) (lValue B num den s)

/-- Order r and leading coefficient a at s=1 (meromorphic germ). -/
def Leading (L : ℂ → ℂ) (r : ℕ) (a : ℂ) : Prop :=
  a ≠ 0 ∧ Tendsto (fun s => L s / (s-1)^r) (𝓝[≠] 1) (𝓝 a)

/-- Cohomology finiteness, for Euler characteristics. -/
def FiniteCoh (M : B.X.Mod) : Prop :=
  (∀ i : ℕ,
    letI := M.scalar B.π.spSections
    Module.Finite B.k (M.H i)) ∧
  (∀ i : ℕ, 1 < i → Subsingleton (M.H i))

variable (A : AGp (Sp B.K))

def LocalPolynomials (P : B.V → Polynomial ℚ) : Prop :=
  ∀ v : B.V,
    letI := v.loc.toAlgebra
    IsLocalPoly A v.K v.q (P v)

def rank : ℕ := Module.finrank ℤ A.ratPt

variable (D : AGp (Sp B.K))

/-- Absolute regulator for logarithm-normalized height. The determinant
on a pair of bases modulo torsion. Includes rank 0 (empty determinant). -/
def Regulator (h : A.ratPt →+ D.ratPt →+ ℚ) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → A.ratPt) (y : Fin n → D.ratPt),
    BasisMod x ∧ BasisMod y ∧
    r = |(Matrix.of (fun i j => Real.log B.p * (h (x i) (y j) : ℝ))).det|

def formula (𝒜 : NeronModel B.η.hom A) (reg : ℝ) : ℝ :=
  (((Nat.card (B.Sha A) : ℝ) * reg) / ((torOrd A.ratPt : ℝ) * (torOrd D.ratPt : ℝ))) *
    (B.q : ℝ) ^ (B.lieEuler 𝒜.G) *
    ∏ᶠ v : B.V, (componentNumber 𝒜.G v.x : ℝ)

/-- MW height and regulator existence and uniqueness. -/
structure Heights (bie : A.Bi D) : Prop where
  sameRank : rank B A = rank B D
  witness : HeightWitness B A D bie
  height : ∃! h, IsHeight B A D bie h
  regulator : ∀ h, IsHeight B A D bie h → ∃! r, Regulator B A D h r

/-- Finiteness for the Lie Euler characteristic and the Tamagawa factors. -/
structure Finiteness (𝒜 : NeronModel B.η.hom A) : Prop where
  lie : FiniteCoh B 𝒜.G.lieBundle
  components (v : B.V) : componentNumber 𝒜.G v.x ≠ 0
  support : {v : B.V | componentNumber 𝒜.G v.x ≠ 1}.Finite

/-- Birch and Swinnerton-Dyer for A. -/
structure Claim : Prop where
  sha : Finite (B.Sha A)
  mw : Module.Finite ℤ A.ratPt
  torsion : torOrd A.ratPt ≠ 0
  dual : ∃ D bie, A.IsDual D bie
  heights : ∀ D bie, A.IsDual D bie → Heights B A D bie
  neron : Nonempty (NeronModel B.η.hom A)
  finiteness : ∀ 𝒜, Finiteness B A 𝒜
  polynomials : ∃! P, LocalPolynomials B A P
  rational : ∀ P, LocalPolynomials B A P →
    ∃ num den, Continuation B P num den
  leading :
    ∀ D bie, A.IsDual D bie →
    ∀ h, IsHeight B A D bie h →
    ∀ reg : ℝ, Regulator B A D h reg →
    ∀ P, LocalPolynomials B A P →
    ∀ num den, Continuation B P num den →
    ∀ 𝒜, Leading (lValue B num den) (rank B A) (formula B A D 𝒜 reg : ℂ)

/-- Scope audit: includes all proper geometrically integral group varieties. -/
def Covers : Prop :=
  ∀ (k : Type) [Field k] (X : Over (Sp k)) [grp : GrpObj X]
    [IsProper X.hom] [GeometricallyIntegral X.hom],
    ∃ G : AGp (Sp k), G.AbVar ∧ ∃ e : G.over = X, (e ▸ G.overGrp : GrpObj X) = grp

end OAI.AlgebraicGeometry.FunctionFieldBSD.BSD

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- The Birch and Swinnerton-Dyer theorem over global function fields. -/
class TheoremA : Prop where
  coverage : BSD.Covers
  /-- Finiteness for the definition of degree. -/
  lines (B : Base) (L : B.X.Line) : BSD.FiniteCoh B L.toMod
  bsd (B : Base) (A : AGp (Sp B.K)) (hA : A.AbVar) : BSD.Claim B A

end OAI.AlgebraicGeometry.FunctionFieldBSD
