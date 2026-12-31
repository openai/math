module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Pinch

/-!
# Recovery criterion

Statements for the comparison between global harmonic sections and Hilbert
space: Paper 2 fc:fm:global and fc:standard:comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {M ι : Type} [Fintype ι] [DecidableEq ι]

variable (ρ : M → X.Move) (u : M → Gauge ι (Step R))

/-- Twisted movements. -/
def twist (m : M) : Col ι X.P →ₗᵢ[ℂ] Col ι X.P where
  toLinearMap := (mv₂ (alg X.act) (u m).val).comp
    (isoCols ⟨(ρ m).travel.toLinearMap, (ρ m).norm⟩).toLinearMap
  norm_map' x := (norm_mv₂ X.act (u m) _).trans (LinearIsometry.norm_map _ x)

/-- Tuple of raw representatives for a section. -/
def Represents (X : Room d) (x : Col ι X.P) (γ : Col ι d.O) : Prop :=
  ∀ i, ∃ h, X.raw ⟨x i,h⟩ = γ i

def Invariant (γ : Col ι d.O) : Prop :=
  ∀ m, mv₂ (stepAct d) (u m).val (cols (ρ m).good.omap γ) = γ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (θ : Col ι X.P →L[ℂ] H)

structure Criterion : Prop where
  regular (m i j) : X.Regular ((u m).val i j)
  natural (m x) : θ (twist ρ u m x) = θ x
  dense : Dense (θ '' {x | ∀ i, x i ∈ X.D})
  independent : ∃ c : ℕ → M, ∀ i j, i ≠ j → ∀ x y,
    ⟪twist ρ u (c i) x, twist ρ u (c j) y⟫_ℂ = ⟪θ x, θ y⟫_ℂ
  merge : Room.Merges ρ {m | u m = 1}
  pinch : ∃ m, Room.Pinches ι ρ m
  see : (∀ b, θ (θ.adjoint b) = b) → ∃ o : X.Observer, ∀ b, ‖cols o.μ.toLinearMap (θ.adjoint b)‖ = ‖b‖

structure Recovers : Prop where
  inverse (b) : θ (θ.adjoint b) = b
  log (b) : ∃ γ, Represents X (θ.adjoint b) γ
  saves {b γ} : Represents X (θ.adjoint b) γ → Invariant ρ u γ
  lift {γ} : Invariant ρ u γ → ∃! b, Represents X (θ.adjoint b) γ
  small {b : ℕ → H} {γ : ℕ → Col ι d.O} :
    (∀ n, Represents X (θ.adjoint (b n)) (γ n)) →
    (Tendsto b atTop (𝓝 0) ↔ ∀ i, d.Small (fun n => γ n i))

variable (v : X.P →L[ℂ] H)

/-- Trivial coefficients. -/
structure ScalarCriterion : Prop where
  natural (m x) : v ((ρ m).travel x) = v x
  dense : Dense (v '' (X.D : Set X.P))
  independent : ∃ c : ℕ → M, ∀ i j, i ≠ j → ∀ x y,
    ⟪(ρ (c i)).travel x, (ρ (c j)).travel y⟫_ℂ = ⟪v x, v y⟫_ℂ
  merge : Room.Merges ρ Set.univ
  pinch : ∃ m, Room.Pinches Unit ρ m ∧ Room.Fresh ρ m

structure ScalarRecovers : Prop where
  inverse (b) : v (v.adjoint b) = b
  mem (b) : v.adjoint b ∈ X.D
  saves (b m) : (ρ m).good.omap (X.raw ⟨_,mem b⟩) = X.raw ⟨_,mem b⟩
  lift (γ) : (∀ m, (ρ m).good.omap γ = γ) → ∃! b, X.raw ⟨_,mem b⟩ = γ
  small (b : ℕ → H) : Tendsto b atTop (𝓝 0) ↔ d.Small (fun n => X.raw ⟨_,mem (b n)⟩)

class Recovery : Prop where
  general
    {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
    {d : Deco R} {X : Room d}
    {M ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : M → X.Move} {u : M → Gauge ι (Step R)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {θ : Col ι X.P →L[ℂ] H} :
    Criterion ρ u θ → Recovers ρ u θ
  scalar
    {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
    {d : Deco R} {X : Room d}
    {M : Type} {ρ : M → X.Move}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {v : X.P →L[ℂ] H} :
    ScalarCriterion ρ v → ScalarRecovers ρ v

end OAI.NumberTheory.Langlands.FundamentalCurve.Global
