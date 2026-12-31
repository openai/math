module

public import OAI.NumberTheory.Langlands.FuelDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Form
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Packet

/-!
# The rectangular energy axiom

This is our charged form of the real energy inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

def Chart.w (c : Chart L ι) (X : Test ι) : ℝ≥0∞ := fuel c.reg (c.d X)

def Chart.packet (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι))
    {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J) :
    Packet L (I × J) where
  m x := X.val Y κ (c.deg x)
  e := e X.test Y.test

def Packet.Rect {α : Type*} (P : Packet L α) (reg : L → Prop) : Prop :=
  ∀ t : ℝ, 0 < t →
    (fuel reg P.a).toReal + 2*t*P.e ≤ (fuel reg (P.a + t • P.b)).toReal

structure BaseAX (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop where
  coeff : ∀ b, κ b ∈ Set.Ioc 0 1
  sym : ∀ X Y, e (sym X) Y = e X Y
  finite : ∀ X ∈ tests ι, c.w X ≠ ∞

/-- Charged inequality for a pair of probe families. -/
def Chart.Rect (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι))
    {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J) : Prop :=
  ∀ {K : Type} [Fintype K] (u : K → L) (r : K → Lor (I × J)),
    (∀ i, c.reg (u i)) → (∀ i, X.Allowed Y (r i)) →
    ((c.packet κ e X Y).charge u r).Rect c.reg

structure AX (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop
    extends BaseAX c κ e where
  rect : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
    c.Rect κ e X Y
