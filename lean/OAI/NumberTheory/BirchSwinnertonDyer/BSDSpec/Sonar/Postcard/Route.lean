module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Stamp


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Trace Real Filter

variable {K : Type} [Field K] [NumberField K] (F : Frame K)

/-- Full sample from a given interval. Degree-one places. -/
def Sample (a b : ℝ) (T : Finset F.V) : Prop :=
  ∀ v, v ∈ T ↔ F.q v = (F.p v).val ∧ a < F.q v ∧ (F.q v : ℝ) ≤ b

/-- Full square-root interval sample (constant 1). -/
def Full (X : ℝ) : Finset F.V → Prop :=
  Sample F X (X + √X * (log X)^2)

/-- Full sample in cell i of the division of (X, 2X] into k equal
half-open intervals, numbered from zero. -/
def InCell (X : ℝ) {k : ℕ} (i : Fin k) : Finset F.V → Prop :=
  Sample F (X + i.val * (X / k)) (X + (i.val+1 : ℝ) * (X / k))

/-- What to use as S if the bad places are unknown. -/
def Prefix (X : ℝ) (S : Finset F.V) : Prop :=
  ∀ v, v ∈ S ↔ ((F.p v).val : ℝ) ≤ max 2 (log X)

structure RouteResult : Prop where
  sample_exists (a b) : ∃ T, Sample F a b T
  full_exists (X) : ∃ T, Full F X T
  prefix_exists (X) : ∃ S, Prefix F X S
  /-- Supply when S is a fixed input (e.g., includes all bad places). -/
  fixed (g θ) (hθ : RangeOK g θ) (S) :
    ∀ᶠ X in atTop, ∀ T, Full F X T → Cert F g S T θ
  /-- Thus with fixed S, for exact counts one can select a certifying
  sample of bounded size in every sufficiently late `Full` sample. -/
  sparse (g S) :
    ∃ N : ℕ, ∀ T, Cert F g S T 0 →
      ∃ T' : Finset F.V, T' ⊆ T ∧ T'.card ≤ N ∧ Cert F g S T' 0
  /-- Supply even with S growing as `Prefix`. -/
  unknown (g θ) (hθ : RangeOK g θ) :
    ∀ᶠ X in atTop, ∀ S, Prefix F X S → ∀ T, Full F X T → Cert F g S T θ
  /-- Supply in all but a δ fraction of cells of length ≥ X^ε. -/
  shorter (g θ) (hθ : RangeOK g θ) (S) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X^(1-ε) →
      ({i : Fin k | ∃ T, InCell F X i T ∧ ¬ Cert F g S T θ}.ncard : ℝ) ≤ δ * k
  /-- For other finite searches for representatives of classes. -/
  hits (S L) (h : Clear F S L) (σ) : ∃ v ∉ S, IsConj (geo F L v) σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
