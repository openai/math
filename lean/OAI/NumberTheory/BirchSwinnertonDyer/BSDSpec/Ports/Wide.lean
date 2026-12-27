module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grid


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped Topology ENNReal

namespace BSDSpec.Ports
open Laurent

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Plaza} {L : Alphabet P}

/-- Numerical rapid-approximation bounds, uniform in an index. -/
def Board.WideApprox (B : Board L 𝕜) {X Y : B.C} {I : Type*} (f : I → (X ⟶ Y)) : Prop :=
  ∃ rankBound : ℕ → ℝ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, rankBound n ≤ Real.exp (ε * 2^n)) ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ᶠ n in atTop, ∀ i, ∃ K, ∃ k : K ⟶ Y,
        B.rank K ≤ ENNReal.ofReal (rankBound n) ∧
        ∀ Z (q : Y ⟶ Z), k ≫ q = 0 → B.cost q 0 = 0 →
          B.cost (f i ≫ q) (-(2^n * (1 + Real.log (2^n))^2)) ≤ C

variable {B : Board L 𝕜} {R : ZMod 2 → B.C}

namespace Grid

/-- Numerical rapid-approximation bounds for the deviations. -/
def WideApprox {I : Type*} (s : I → Grid B R) : Prop :=
  ∀ i, B.WideApprox (fun j => (s j).a i) ∧
       B.WideApprox (fun j => (s j).b i) ∧
       B.WideApprox (fun j => (s j).c i) ∧
       B.WideApprox (fun j => (s j).p i - 𝟙 _)

/-- Like `Approaches`, but using the numerical rapid-approximation
condition instead of `Swift`, and making the nuclearity requirement
(to stay in the regime of the capacity determinant) explicit. -/
def ApproachesWide (g : Grid B R) (s : ℕ → Grid B R) : Prop :=
  WideApprox s ∧
  (∀ i (ε : ℝ≥0∞), 0 < ε → ∃ t, ∀ n, (s n).charge i t ≤ ε) ∧
  (∀ n i, IsIso ((s n).p i)) ∧
  (∀ n i, B.Nuclear ((s n).p i - 𝟙 _)) ∧
  ∀ i, Tendsto (fun n => (s n).a i) atTop (𝓝 (g.a i)) ∧
       Tendsto (fun n => (s n).b i) atTop (𝓝 (g.b i)) ∧
       Tendsto (fun n => (s n).c i) atTop (𝓝 (g.c i)) ∧
       Tendsto (fun n => (s n).p i) atTop (𝓝 (g.p i))

end Grid

/-- Like `HasTorsion` in the wide regime. -/
def HasTorsionWide (g : Grid B R) (τ : ℝ) : Prop :=
  Grid.WideApprox (fun _ : Unit => g) ∧
  g.Acyclic ∧
  (∃ s, g.ApproachesWide s) ∧
  ∀ s, g.ApproachesWide s →
    (∀ n i, B.Priceable ((s n).p i)) ∧
    Tendsto (fun n => (s n).difference) atTop (𝓝 τ)

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
