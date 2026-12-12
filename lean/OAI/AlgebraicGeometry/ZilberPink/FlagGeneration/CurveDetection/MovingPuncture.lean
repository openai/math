module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine

/-!
# The moving-puncture setup
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter
open scoped _root_.Topology unitInterval Real

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

/-- One turn from a variable starting point. -/
def tateExpression (c x : ℂ) (i : I) : ℂ :=
  c + (x-c) * Complex.exp (2 * π * Complex.I * i)

namespace MovingPuncture
variable (s : P.Strip) (t : ι)

def Slice (p q : P.H.Pt) : Prop :=
  ∀ i, i ≠ t → P.coord p i = P.coord q i

def holes (p : P.H.Pt) : Set ℂ :=
  {z | z ≠ P.coord p t ∧ ¬ s.Good p z}

def time (x : s.total.H.Pt) : ℂ :=
  P.coord (s.base.pt x) t

def Variation {x y : s.total.H.Pt} (p : Path x y) : Prop :=
  (∀ i, Slice t (s.base.pt x) (s.base.pt (p i))) ∧ FixedBase (fun u => u s.z) p

/-- As time varies over a slice, the allowed configurations are two
distinct points outside a fixed finite set. Includes a distinguished hole. -/
structure ConfigSlices (spot : ℂ) : Prop where
  finite (p) : (holes s t p).Finite
  exists_pt (p) (c) (hc : c ∉ holes s t p) :
    ∃ q, Slice t p q ∧ P.coord q t = c
  same (p q) : Slice t p q → holes s t p = holes s t q
  diag (p) : ¬ s.Good p (P.coord p t)
  spot_hole (p) : spot ∈ holes s t p

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Local meridian matrix for time variation at fixed z in a slice. -/
def MeridianAction (V : ArithmeticSystem 2 s.total.H n) (p : P.H.Pt) (z c : ℂ) (M : Matrix n n ℂ) : Prop :=
  ∀ᶠ y in 𝓝[≠] c, ∀ x γ, Variation s t γ →
    Slice t p (s.base.pt (s.total.H.loc x)) → s.total.H.loc x s.z = z →
    (∀ i, time s t (γ i) = tateExpression c y i) → loopMatrix V x γ = M

/-- Sign and irreducibility properties needed in the
middle convolution argument. -/
structure SignConditions (spot : ℂ) (V : ArithmeticSystem 2 s.total.H n) : Prop where
  shines : FullVerticalSpan s.base V
  scalar (x γ) : Variation s t γ → ∃ c : ℂ, loopMatrix V x γ = c • 1
  fixed (p z) : z ∉ holes s t p → MeridianAction s t V p z spot 1
  diag (p z) : z ∉ holes s t p → MeridianAction s t V p z z (-1)
  local_neg (p) : ∀ᶠ y in 𝓝[≠] spot, ∀ x γ, FixedBase s.base.pt γ →
    s.base.pt (s.total.H.loc x) = p →
    (∀ i, γ i s.z = tateExpression spot y i) → loopMatrix V x γ = -1
