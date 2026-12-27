module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center

/-! ## Separated clusters -/

def massOn (ρ : ℂ → ℂ) (U : Set ℂ) : ℂ :=
  ∑' z, U.indicator ρ z

def Rectangle (U : Set ℂ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧ U = {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}

/-- One good cluster in W: support and both detections
at threshold τ. -/
structure Cluster (W : Set ℂ) (ρ : ℂ → ℂ) (diam lip τ : ℝ)
    (U : Set ℂ) : Prop where
  rect : Rectangle U
  sub : U ⊆ W
  small (z) : z ∈ U → ∀ w ∈ U, dist z w ≤ diam
  test : ∃ f : ℂ → ℂ, Test U 1 lip f ∧ τ ≤ ‖∑' z, ρ z * f z‖
  sharp : ∃ V, Rectangle V ∧ V ⊆ U ∧ τ ≤ ‖massOn ρ V‖

def Clusters : Prop :=
  ∀ (I : Type) [Fintype I] (X : I → Voice),
  ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
  ∃ B D₁ C c : ℝ, 0 < B ∧ 0 < D₁ ∧ 0 < C ∧ 0 < c ∧
  ∀ᶠ T in atTop,
    let L := θ * Real.log T / 120
    ∀ D ∈ Icc D₁ L,
    ∃ E : Set ℝ, MeasurableSet E ∧ (ordinates T (T^θ)).real E ≤ ε ∧
      ∀ y ∈ Icc T (T+T^θ) \ E, ∀ a : I → ℂ, 0 < h X a →
        ∃ S : Finset (Set ℂ), c*D ≤ S.card ∧
          (S : Set (Set ℂ)).Pairwise
            (fun U V => ∀ z ∈ U, ∀ w ∈ V, 1/L ≤ |z.im - w.im|) ∧
          ∀ U ∈ S, Cluster (box (B/L) (D/L) y) (mix X a)
            (δ/L) (C*L) (c*h X a) U

/-! ## Finite resolution -/

/-- Pixels indexed by their representative points (`nodes`).
`label` assigns each point of W to such a node. -/
structure Screen (W : Set ℂ) (mesh size : ℝ) where
  nodes : Finset ℂ
  label : ℂ → ℂ
  subset : (nodes : Set ℂ) ⊆ W
  card : (nodes.card : ℝ) ≤ size
  assigned (z) (hz : z ∈ W) : label z ∈ nodes
  close (z) (hz : z ∈ W) : dist z (label z) ≤ 2 * mesh

def Rounded (A : Finset ℂ) (z x : ℂ) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, dist z x ≤ dist z y

namespace Screen

variable {W : Set ℂ} {mesh size : ℝ} (g : Screen W mesh size)

def mass (ρ : ℂ → ℂ) (w : ℂ) :=
  massOn ρ (W ∩ {z | g.label z = w})

/-- Round with at most r arbitrary errors, producing p. -/
def Reads (ρ : ℂ → ℂ) (A : Finset ℂ) (r : ℝ) (p : ℂ → ℂ) : Prop :=
  ∃ E : Finset ℂ, (E.card : ℝ) ≤ r ∧
    ∀ w ∈ g.nodes, w ∉ E → Rounded A (g.mass ρ w) (p w)

def observation (p : ℂ → ℂ) : Report :=
  fun f => ∑ w ∈ g.nodes, p w * f w

end Screen

abbrev FieldOfView (B R Y c C : ℝ) :=
  Screen (window B R Y) (c / m R Y) (C * (R * m R Y))

/-- Resolution guarantees at a single center. -/
structure Resolves {I : Type} [Fintype I] (X : I → Voice) (H B R Y δ c C : ℝ)
    (A : Finset ℂ) (τ : ℝ) : Prop where
  screen : Nonempty (FieldOfView B R Y c C)
  valid (a : I → ℂ) (g : FieldOfView B R Y c C) (p : ℂ → ℂ) :
    h X a ≤ H →
    g.Reads (mix X a) A (τ * (R * m R Y)) p →
    Valid B R Y δ (mix X a) (g.observation p)
  visible (a : I → ℂ) (g : FieldOfView B R Y c C) :
    h X a = 1 →
    τ * (R * m R Y) ≤ (g.nodes.filter fun w => τ ≤ ‖g.mass (mix X a) w‖).card
  split (a : I → ℂ) :
    h X a = 1 →
    ∃ S : Finset ℂ, τ * (R * m R Y) ≤ S.card ∧
      (↑S : Set ℂ) ⊆ window B R Y ∩ Function.support (mix X a) ∧
      (↑S : Set ℂ).Pairwise (fun z w => c / m R Y ≤ |z.im - w.im|)

/-- Finite resolution. Use with B and δ from `Every`, so the
no-empty-observation premise holds for eligible centers and large
R, and `valid` gives recovery from the rounded readings. The
screen can in particular be a square grid of mesh c/m. -/
def Resolution : Prop :=
  ∀ (I : Type) [Fintype I] (X : I → Voice),
  ∀ θ H B δ : ℝ, 0 < θ → 1 ≤ H → 1 ≤ B → 0 < δ →
  ∃ c : ℝ, 0 < c ∧
  ∀ᶠ C in atTop, ∃ (A : Finset ℂ) (τ : ℝ), A.Nonempty ∧ 0 < τ ∧
    ∀ᶠ R in atTop, ∀ Y, θ * m R Y ≤ Real.log R →
      Eligible R Y ∧
      ((∀ a, h X a = 1 → ¬ Valid B R Y δ (mix X a) 0) →
        Resolves X H B R Y δ c C A τ)

/-! ## Distance to kth nearest distinct pole -/

/-- Radii enclosing at least k distinct poles. -/
def radii (ρ : ℂ → ℂ) (k : ℕ) (y : ℝ) : Set ℝ :=
  {r | k ≤ spots (Metric.closedBall (Complex.I*y) r) ρ}

def gap (ρ : ℂ → ℂ) (k : ℕ) (y : ℝ) : ℝ :=
  sInf (radii ρ k y)

def Distances : Prop :=
  ∀ (I : Type) [Fintype I] (X : I → Voice) (a : I → ℂ), 0 < h X a →
  ∀ k : ℕ, k ≠ 0 →
    (∀ y, IsLeast (radii (mix X a) k y) (gap (mix X a) k y)) ∧
    ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ, 0 < p →
      ∃ C : ℝ, ∀ᶠ T in atTop,
        let f := fun y => (Real.log T * gap (mix X a) k y) ^ p
        let μ := ordinates T (T^θ)
        Integrable f μ ∧ (∫ y, f y ∂μ) ≤ C

structure Results : Prop where
  clusters : Clusters
  resolution : Resolution
  distances : Distances

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
