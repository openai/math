module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Room

/-!
# Pinching conditions

Interfaces used to compress global sections, Paper 2 fc:fm:global.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}

/-- Step action on sections. -/
def stepAct (d : Deco R) : Step R →ₐ[ℂ] Module.End ℂ d.O :=
  d.act.comp (Steps (Spectrum R)).subtype.toAlgHom

namespace Room

variable {d : Deco R} (X : Room d)

/-- One full open with bounded-size presentation. -/
structure Cell (ι : Type) (n : ℕ) where
  f : R
  full : X.Full f
  x : ι → X.DL f full
  y : ι → Fin n → X.DL f full
  b : ι → Fin n → Complexes (Sites.away R f)
  bound (i j) : ‖b i j‖ ≤ 1

variable {X} {ι : Type} {n : ℕ}

def Cell.Shows (p : X.Cell ι n) (γ : Col ι d.O) : Prop :=
  ∀ i, d.ores p.f (γ i) = X.rawL p.f p.full (p.x i) +
    ∑ j, (Patch d p.f).act (p.b i j) (X.rawL p.f p.full (p.y i j))

variable [Fintype ι] [DecidableEq ι]

/-- Bounded-size cover presentation up to orthogonal change of basis. -/
structure Scene (X : Room d) (γ : Col ι d.O) (n : ℕ) where
  u : Gauge ι (Step R)
  pieces : ℕ
  pos : 0 < pieces
  le : pieces ≤ n
  cell : Fin pieces → X.Cell ι n
  shows (i) : (cell i).Shows (mv₂ (stepAct d) u.val γ)
  cover : Ideal.span (Set.range fun i => (cell i).f) = ⊤

namespace Scene
variable {γ : Col ι d.O}

def Fine (p : X.Scene γ n) (ε : ℝ) : Prop :=
  ∀ k i j, ‖((p.cell k).y i j : X.P)‖ ≤ ε

/-- Total cost (parameterize to allow observations). -/
def cost (p : X.Scene γ n) (q : X.P → ℝ) : ℝ :=
  ∑ k, ∑ i, (q ((p.cell k).x i) + ∑ j, q ((p.cell k).y i j))

def price (p : X.Scene γ n) : ℝ := p.cost (fun x => ‖x‖^2)

def priceObs (p : X.Scene γ n) (m : X.Observer) : ℝ :=
  p.cost (fun x => ‖m.μ x‖^2)

end Scene

variable {M : Type} (ρ : M → X.Move)

/-- Orbit invariant section (up to unitary step gauges). -/
def Orbit (γ : Col ι d.O) : Prop :=
  ∀ i, ∃ u : Gauge ι (Step R), cols (ρ i).good.omap γ = mv₂ (stepAct d) u.val γ

variable (ι)

/-- Pinching for orbits and an observer. -/
structure Pinches (m : X.Observer) : Prop where
  /-- Fine presentations. -/
  fine {γ : Col ι d.O} :
    Orbit ρ γ → ∃ n, ∀ ε : ℝ, 0 < ε → ∃ p : X.Scene γ n, p.Fine ε
  /-- Make physical price small when observed price small. -/
  squeeze {γ : Col ι d.O} {n} :
    Orbit ρ γ → ∀ p : X.Scene γ n, ∀ r, p.priceObs m < r → ∃ p' : X.Scene γ n, p'.price < r
  /-- Continuity implication (uses only raw presentations). -/
  dry {γ : Col ι d.O} :
    Orbit ρ γ → ∀ n, (∀ ε : ℝ, 0 < ε → ∃ p : X.Scene γ n, p.price < ε) → γ = 0

/-- Support control on raw, going via a merger.
In use with coefficients, merge outside the support of the reference row,
choosing copies fixing this row in the last condition. -/
def Merges (s : Set M) : Prop :=
  ∀ x : ℕ → X.P, (∀ n, x n ∈ X.D.topologicalClosure) → Tendsto x atTop (𝓝 0) →
  ∃ (m : X.Move) (y : ℕ → X.D), (∀ n, m.travel (x n) = y n) ∧
    d.Small (fun n => X.raw (y n)) ∧
    ∃ p ∈ s, ∃ q ∈ s, ∀ z, m.travel ((ρ p).travel z) = (ρ q).travel z

/-- Observer sees norms of fixed vectors (scalar case). -/
def Fresh (m : X.Observer) : Prop :=
  ∀ x : X.P, (∀ p, (ρ p).travel x = x) → ‖m.μ x‖ = ‖x‖

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Global
