module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Mass

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι]

/-- Marker for states with the correction relation. -/
structure Correct (κ : Fin 2 → ℝ) (s : State (Test ι)) : Prop where
  h_eq : s.h = cross κ s.g
  sees_e : SeesSym s.e
  sees_g : SeesSym s.g

/-- Global parameters. -/
structure Params (κ : Fin 2 → ℝ) (δ : ℝ) : Prop where
  pos a : 0 < κ a
  one : κ 1 = 1
  gap : 0 < δ

/-- Linear anomaly test (with penalty for energy surplus and imperfect centering). -/
def anomaly (L : ℝ) (s : State (Test ι)) (P N : Test ι) : ℝ :=
  s.g (P+N) (P+N) + L * (s.r P + s.r N + s.w P + s.w N - 2)

/-- Calibration and anomaly at one stage. -/
structure Seed (κ : Fin 2 → ℝ) (δ L ε : ℝ) (s : SS ι) : Prop extends Correct κ s where
  e_bound {X Y} : X ∈ tests (Signed ι) → Y ∈ tests (Signed ι) →
    |s.e X Y - templateE κ ι X Y| ≤ ε * mass X * mass Y
  calibration {X} : X ∈ tests (Signed ι) →
    template ι X X - ε * mass X ^ 2 ≤ s.w X
  gap x : x ⬝ᵥ x = 1 →
    δ ≤ anomaly L s (probe 1 (atSign 0 x)) (probe 1 (atSign 1 x))

/-- Desired pattern on the final probes. -/
structure Entangled (s : SS ι) (α : ℝ) : Prop where
  flatA x : s.r (probe 0 (atSign 0 x)) = 0
  flatB x : s.r (probe 1 (diagVec x)) = 0
  bAA x y : s.b (probe 0 (atSign 0 x)) (probe 0 (atSign 0 y)) = 0
  bBB x y : s.b (probe 1 (diagVec x)) (probe 1 (diagVec y)) = 0
  gAA x y : s.g (probe 0 (atSign 0 x)) (probe 0 (atSign 0 y)) = (x ⬝ᵥ y)^2
  gAB x y : s.g (probe 0 (atSign 0 x)) (probe 1 (diagVec y)) = α * (x ⬝ᵥ y)^2
  bAB x y : s.b (probe 0 (atSign 0 x)) (probe 1 (diagVec y)) = -(α * (x ⬝ᵥ y)^2)

/-- States sampled by projection to frames. -/
def samples (S : Set (SS ι)) (j : Type) [Fintype j] : Set (SS j) :=
  {t | ∃ C : Matrix ι j ℝ, Frame C ∧ ∃ s ∈ S, project C s = t}

/-- Set-liminf. -/
def attained {A : Type*} [TopologicalSpace A] {I : Type*} (l : Filter I)
    (S : I → Set A) : Set A :=
  {t | ∀ V ∈ 𝓝 t, ∀ᶠ i in l, ∃ s ∈ S i, s ∈ V}

/-- A stage good to accuracy `ε`. -/
structure Ready (κ : Fin 2 → ℝ) (δ L ε : ℝ) {n : ℕ} (S : Set (SS (Fin n))) : Prop where
  graded : Graded (tests _) S
  seed {s} : s ∈ S → Seed κ δ L ε s
  small : ∃ s ∈ S, s.w ((n:ℝ)⁻¹ • 1) ≤ ε

/-- Entanglement theorem API. -/
class ExtractionAPI : Prop where
  /-- If we have seeds of unbounded dimension and arbitrarily small errors,
  we can attain the entangled pattern in convex mixtures of samples. -/
  extract {κ : Fin 2 → ℝ} {δ L : ℝ} (hp : Params κ δ)
      {I : Type} (u : Ultrafilter I) {n : I → ℕ}
      (hn : Tendsto n ↑u atTop)
      {S : ∀ i, Set (SS (Fin (n i)))}
      (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (↑u : Filter I), Ready κ δ L ε (S i))
      (m : ℕ) :
      ∃ s : SS (Fin m),
        s ∈ attained ↑u (fun i => convexHull ℝ (samples (S i) (Fin m))) ∧
        Legal (tests _) s ∧ Seed κ δ L 0 s ∧
        ∃ α : ℝ, δ/2 ≤ α ∧ Entangled s α

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
