module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Cross

/-! Energy on grades. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

namespace Chart

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]
variable (c : Chart L ι) {n : ℕ} (G : FlagChain L n)

def gW (X : Test ι) : ℝ≥0∞ := G.chainFuel c.reg (c.d X)

def IsGrade : Prop := ∀ i, c.reg (G.cut i)

structure Good : Prop where
  reg : c.IsGrade G
  finite : ∀ X ∈ tests ι, c.gW G X ≠ ∞

/-- Mean degree on a grade. -/
def θ (i : Fin n) : Test ι →ₗ[ℝ] ℝ :=
  (G.mass i)⁻¹ • (c.deg (G.hi i) - c.deg (G.lo i))

def g : Form (Test ι) :=
  ⟨fun X Y => ∑ i, G.mass i * (c.θ G i X * c.θ G i Y), {
    add := by simp [add_mul, mul_add, Finset.sum_add_distrib]
    smul := by
      intro a x y
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    sym := by intro x y; exact Finset.sum_congr rfl fun _ _ => by ring
  }⟩

lemma g_apply (X Y) : c.g G X Y = ∑ i, G.mass i * (c.θ G i X * c.θ G i Y) := rfl

open scoped Classical in
def state (κ : Fin 2 → ℝ) (e : Form (Test ι)) (G : FlagChain L n) : State (Test ι) :=
  .mk (fun X => if X ∈ tests ι then (c.gW G X).toReal else 0) e (c.g G) (cross κ (c.g G))

def states (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Set (State (Test ι)) :=
  {s | ∃ n, ∃ G : FlagChain L n, c.Good G ∧ s = c.state κ e G}

end Chart

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

/-- The chain criterion hypotheses. -/
structure WeakAX (c : Chart L ι) (κ : Fin 2 → ℝ) (e : Form (Test ι)) : Prop
    extends BaseAX c κ e where
  closed : c.Closed
  propagate {n} (G : FlagChain L n) : c.IsGrade G →
    ∀ X ∈ interior (tests ι), c.gW G X ≠ ∞ →
      ∀ Y ∈ interior (tests ι), c.gW G Y ≠ ∞
  bound : ∀ X ∈ interior (tests ι), ∀ Y ∈ interior (tests ι), ∃ C : ℝ,
    ∀ {n} (G : FlagChain L n), c.IsGrade G → c.gW G X ≠ ∞ →
      e X Y - c.g G X Y + cross κ (c.g G) X Y ≤
        C * ((c.gW G X).toReal - c.g G X X)
