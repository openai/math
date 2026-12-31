module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Hist

/-!
# A finite room, orbit geometry
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)

variable {E : Type}

def profileOf {I : Type} [Fintype I] (y : I → E) (σ τ : Perm I) : Profile E :=
  hist (fun i => (y (σ i), y (τ i)))

theorem profileOf_mul {I : Type} [Fintype I] (y : I → E) (σ τ ρ : Perm I) :
    profileOf y (σ * ρ) (τ * ρ) = profileOf y σ τ :=
  hist_equiv ρ (fun i => (y (σ i), y (τ i)))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → ℝ
  nn : ∀ v, 0 ≤ f v
  scale : ∀ (t : ℝ) (x : E), 0 < t → f (t • x) = t^2 * f x
  C : ℝ
  cnn : 0 ≤ C

structure Room (b : Bar E) where
  I : Type
  [fin : Fintype I]
  y : I → E
  e : ℝ
  X : Type
  [metric : MetricSpace X]
  [cat : CAT0 X]
  pt : Perm I → X
  invari (σ τ ρ) : dist (pt (σ * ρ)) (pt (τ * ρ)) = dist (pt σ) (pt τ)
  bound (σ τ) : dist (pt σ) (pt τ) ≤ b.C * √(energy (profileOf y σ τ)) + e
  swaps (a c : E) (n : ℕ) :
    (4^n:ℕ) • (({a} : Multiset E) + {c}) ≤ hist y →
    ∃ (σ τ : Perm I) (t : Profile E), energy t = 0 ∧
      profileOf y σ τ = (4^n:ℕ) • exchange a c + t ∧
      |dist (pt σ) (pt τ) - √(4^n * (2 * b.f (c-a)))| ≤ e

attribute [instance] Room.fin Room.metric Room.cat

namespace Room

variable {b : Bar E} (R : Room b)

def pal : Multiset E := hist R.y
def d (σ τ : Perm R.I) : ℝ := dist (R.pt σ) (R.pt τ)

def Shows (m : Profile E) (σ τ : Perm R.I) (δ : ℝ) : Prop :=
  ∃ t : Profile E, energy t ≤ δ ∧ profileOf R.y σ τ = m + t

end Room
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
