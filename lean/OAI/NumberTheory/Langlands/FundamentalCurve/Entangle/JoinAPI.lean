module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Block
public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Degree.CompatDefs

/-!
# Joining two charts

This is the assembly API used to put a pure-A chart (already satisfying
the charged energy axiom) together with integer directions in B.
The inputs required are the mixed and B-B compatibility inequalities,
the latter with scalar charges. We use Compat in units of the Euler form;
degrees, forms and energies use unnormalized rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open scoped NNReal

universe u
variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
  {ι : Type} [Fintype ι]

/-- Integer probe of the B block. -/
def probeB (x : ι → ℤ) := probe 1 (fun i => (x i : ℝ))

def mixedB (κ : Fin 2 → ℝ) (x y : ι → ℤ) :=
  Real.sqrt (κ 1) • mix 1 (fun i => (x i : ℝ)) (fun i => (y i : ℝ))

/-- Degree bonus from simultaneous charges. -/
def bonusDeg {K : Type} [Fintype K] (u : K → L) (s : K → ℝ≥0) :=
  ∑ i, s i • Degree.cut (u i)

/-- Hypotheses for the integer directions. The actual Degree D x can
have a larger domain than b.reg. -/
structure BlockB (b : Chart L ι) (D : (ι → ℤ) → Degree L)
    (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop where
  only : b.Only 1
  finite (x) : (D x).hn.L2
  on (x) (v) : b.reg v → D x v = b.deg v (probeB x)
  deck : ∃ n, ∃ q : Fin n → ι → ℤ, ∀ v, (∀ i, D (q i) v ≠ ⊥) → b.reg v
  compat (x y) {K : Type} [Fintype K] (u : K → L) (s t : K → ℝ≥0) (h : K → ℝ) :
    (∀ i, b.reg (u i)) → (∀ i, h i ^ 2 ≤ (s i : ℝ) * (t i : ℝ)) →
    (D x + bonusDeg u s).Compat (D y + bonusDeg u t)
      (e (probeB x) (probeB y) +
        sideCost u (b.d (probeB x)) (fun i => s i) (b.d (probeB y)) (fun i => t i) -
        tailCost u (b.d (mixedB κ x y)) h)

structure Pairing (a b : Chart L ι) (D : (ι → ℤ) → Degree L)
    (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop extends BlockB b D κ e where
  coeff : ∀ i, κ i ∈ Set.Ioc 0 1
  sym : ∀ X Y, e (sym X) Y = e X Y
  onlyA : a.Only 0
  closedA : a.Closed
  pureA : ∃ κ' e', AX a κ' e' ∧ κ 0 = κ' 0 ∧
    ∀ X ∈ tests ι, ∀ Y ∈ tests ι,
      e (focus 0 X) (focus 0 Y) ≤ e' (focus 0 X) (focus 0 Y)
  mixed : ∀ X ∈ interior (tests ι), ∀ A, Models a.reg (a.d X) A →
    ∀ y, A.Compat (D y) (e (focus 0 X) (probeB y))

structure Joined (a b : Chart L ι) (D : (ι → ℤ) → Degree L)
    (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop where
  closed : (a.plus b).Closed
  ax : AX (a.plus b) κ e
  cellA {X} (hX : X ∈ tests ι) {x y} (h : x ≤ y)
    (hx : (a.plus b).reg x) (hy : (a.plus b).reg y) :
    cellFuel (a.plus b).reg ((a.plus b).d (focus 0 X)) h = cellFuel a.reg (a.d X) h
  cellB {X} (hX : X ∈ tests ι) {x y} (h : x ≤ y)
    (hx : (a.plus b).reg x) (hy : (a.plus b).reg y) :
    cellFuel (a.plus b).reg ((a.plus b).d (focus 1 X)) h = cellFuel b.reg (b.d X) h
  cellD (z : ι → ℤ) {x y} (h : x ≤ y)
    (hx : (a.plus b).reg x) (hy : (a.plus b).reg y) :
    cellFuel (a.plus b).reg ((a.plus b).d (probeB z)) h =
      cellFuel (fun v => D z v ≠ ⊥) (fun v => (D z v).toReal) h

class JoinTheory : Prop where
  join {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    {ι : Type} [Fintype ι] {a b : Chart L ι}
    {D : (ι → ℤ) → Degree L} {κ : Fin 2 → ℝ} {e : Form (Test ι)} :
    Pairing a b D κ e → Joined a b D κ e
