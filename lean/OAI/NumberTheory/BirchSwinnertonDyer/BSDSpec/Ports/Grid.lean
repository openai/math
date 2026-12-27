module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price
public import Mathlib.Data.ZMod.Basic

/-!
# Torsion on a paired complex

The formula below is intrinsic to a **single fiber**: it uses just
sectional and approximation criteria on this two-periodic complex, even
with singular pivots. On rapid acyclic paired complexes we can compute
relative dyadic torsion by continuity whenever there exists at least one
sequence of suitable regular-pivot approximations. Our specification also
requires such existence.

We test all presentations as a limit with:

* the same spaces;
* convergence in cost of the four blocks;
* uniform rapid approximation of deviations;
* uniform decay of sectional filling cost.

Along *any* such sequence with invertible pivots, take the limit of the
difference of two capacity log determinants.

This characterizes a single number, since the definition requires the
limit to exist for each such sequence and be the same number for all of
them. In particular this is not defining torsion via a value of the
potential in an analytic parameter, nor using any choices such as an
analytic extension of this fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped Topology ENNReal

namespace BSDSpec.Ports
open Laurent

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Plaza} {L : Alphabet P}

/-- Blocks of a two-periodic differential on spaces paired in consecutive
degrees. In degree i+1 the term is Rᵢ ⊕ Rᵢ₊₁. -/
structure Grid (B : Board L 𝕜) (R : ZMod 2 → B.C) where
  a : ∀ i, R i ⟶ R (i+1)
  b : ∀ i, R i ⟶ R (i+1+1)
  c : ∀ i, R i ⟶ R (i+1)
  /-- Pivot. -/
  p : ∀ i, R i ⟶ R i

  aa : ∀ i, a i ≫ a (i+1) + b i ≫ p (i+1+1) = 0
  ab : ∀ i, a i ≫ b (i+1) + b i ≫ c (i+1+1) = 0
  pa : ∀ i, p i ≫ a i + c i ≫ p (i+1) = 0
  pb : ∀ i, p i ≫ b i + c i ≫ c (i+1) = 0

variable {B : Board L 𝕜} {R : ZMod 2 → B.C}

namespace Grid

/-- Sections of the term in degree i+1. -/
abbrev Term (R : ZMod 2 → B.C) (i : ZMod 2) (U : L.S.T) :=
  (Sec L (B.draw.obj (R i)) U : Type) × (Sec L (B.draw.obj (R (i+1))) U : Type)

def pull {i : ZMod 2} {U V : L.S.T} (e : V ⟶ U) (x : Term R i U) : Term R i V :=
  (res L e x.1, res L e x.2)

/-- Product ball. -/
def bounded {i : ZMod 2} {U : L.S.T} (r : ℝ) (x : Term R i U) : Prop :=
  B.ball _ r x.1 ∧ B.ball _ r x.2

variable (g : Grid B R)

/-- Differential on sections. -/
def d (i : ZMod 2) {U : L.S.T} (x : Term R i U) : Term R (i+1) U :=
  (readout L (B.draw.map (g.a i)) x.1 + readout L (B.draw.map (g.p (i+1))) x.2,
   readout L (B.draw.map (g.b i)) x.1 + readout L (B.draw.map (g.c (i+1))) x.2)

/-- Exact as a complex of sheaves. -/
def Acyclic : Prop :=
  ∀ i U (y : Term R (i+1) U), g.d (i+1) y = 0 →
    ∃ s ∈ L.S.J U, ∀ V (e : V ⟶ U), s e → ∃ x, g.d i x = pull e y

/-- Sectional filling cost for the degree i+1 differential. For each unit
cycle, infimal restriction loss for making it a boundary with a lift of
norm at most exp t. Supremum over unit cycles over all tests. -/
def charge (i : ZMod 2) (t : ℝ) : ℝ≥0∞ :=
  ⨆ U, ⨆ y : Term R (i+1) U, ⨆ (_ : bounded 1 y ∧ g.d (i+1) y = 0),
    L.S.cost (fun e => ∃ x, bounded (Real.exp t) x ∧ g.d i x = pull e y)

/-- Uniformly rapid approximation. Costs decay uniformly at increasing
output radius. At decreasing radius exp(−t), one can approximate to
within bounded cost through spaces of polynomial rank in t. -/
def Rapid {X Y : B.C} (f : ℕ → (X ⟶ Y)) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ t : ℝ, ∀ n, B.cost (f n) t ≤ ε) ∧
  ∃ (m : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ n t, 1 ≤ t →
    ∃ (Z : B.C) (a : X ⟶ Z) (b : Z ⟶ Y),
      B.rank Z ≤ ENNReal.ofReal ((2+t)^m) ∧ B.cost (f n - a ≫ b) (-t) ≤ C

/-- Uniformly rapid approximation of the deviation from basic pairing. -/
def Swift (s : ℕ → Grid B R) : Prop :=
  ∀ i, Rapid (fun n => (s n).a i) ∧
       Rapid (fun n => (s n).b i) ∧
       Rapid (fun n => (s n).c i) ∧
       Rapid (fun n => (s n).p i - 𝟙 _)

/-- Regular-pivot approximation to the given complex. -/
def Approaches (s : ℕ → Grid B R) : Prop :=
  Swift s ∧
  (∀ i (ε : ℝ≥0∞), 0 < ε → ∃ t, ∀ n, (s n).charge i t ≤ ε) ∧
  (∀ n i, IsIso ((s n).p i)) ∧
  ∀ i, Tendsto (fun n => (s n).a i) atTop (𝓝 (g.a i)) ∧
       Tendsto (fun n => (s n).b i) atTop (𝓝 (g.b i)) ∧
       Tendsto (fun n => (s n).c i) atTop (𝓝 (g.c i)) ∧
       Tendsto (fun n => (s n).p i) atTop (𝓝 (g.p i))

def difference : ℝ :=
  (B.logDet (g.p 1)).toReal - (B.logDet (g.p 0)).toReal

end Grid

/-- Torsion relative to basic pairing, via regular-pivot approximation.

We spell out `Priceable` at approximants to make clear that all log
determinants here are genuine limits. -/
def HasTorsion (g : Grid B R) (τ : ℝ) : Prop :=
  Grid.Swift (fun _ => g) ∧
  g.Acyclic ∧
  (∃ s, g.Approaches s) ∧
  ∀ s, g.Approaches s →
    (∀ n i, B.Priceable ((s n).p i)) ∧
    Tendsto (fun n => (s n).difference) atTop (𝓝 τ)

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
