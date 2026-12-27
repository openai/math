module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Moves
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Marker movement keys

`Marker` makes an elliptic table family available as moving targets
by supplying holomorphic matrices.
`Slides` asks for the `Moves` joint suppression test against **any** markers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Proxy.Slide
open Masks BSD.P2 Filter

def radius (N : ℕ) : ℝ := 1 / (N : ℝ)
def rate (N : ℕ) : ℝ := (N : ℝ)^12
def extra (N : ℕ) : ℝ := ((N : ℝ)^6)⁻¹
def precision (N : ℕ) : ℝ := (N : ℝ)^24

/-- One side of a moving test: a holomorphic matrix on the radius-ρ disk
with controlled norm (both ways), giving small jets through enlargement 1+η
at nearby marked points. Entire continuation (cost not controlled outside)
for convenience. -/
structure Beam {α J : Type} {Q : Pencil} {b : ℚ}
    (τ : AlgebraicClosure ℚ →+* ℂ) (k : ℕ) (ρ η q L : ℝ)
    (z : α → ℂ) (U : α → Table Q b J) (s : α → Set J) where
  I : Type
  [finite : Fintype I]
  mat : ℂ → (I → ℂ) →ₗ[ℂ] (Col Q b k → ℂ)
  hol (a i x) : AnalyticAt ℂ (fun y => mat y a i) x
  upper (x : ℂ) (hx : ‖x‖ ≤ ρ) (a) : ‖mat x a‖ ≤ Real.exp k * ‖a‖
  lower (x : ℂ) (hx : ‖x‖ ≤ ρ) (a) : ‖a‖ ≤ Real.exp k * ‖mat x a‖
  tiny (x : ℂ) (hx : ‖x‖ ≤ ρ) (a) (i) (hi : ‖x - z i‖ ≤ Real.exp (-q)) (j) (hj : j ∈ s i) :
    ∃ v, ‖v‖ ≤ Real.exp (k * (-(100 * L))) * ‖a‖ ∧
      JetZero Q b τ k ((U i).pt j) ((U i).dep j * (1+η)) (mat x a - v)

attribute [instance] Beam.finite

def Markable {α J : Type} {Q : Pencil} {b : ℚ}
    (τ : AlgebraicClosure ℚ →+* ℂ) (ρ η q L : ℝ)
    (z : α → ℂ) (U : α → Table Q b J) (s : α → Set J) : Prop :=
  0 < b ∧
  ∀ᶠ m in atTop,
    let k := Nat.factorial m
    ∃ (A : Beam τ k ρ η q L z U s) (B : Beam τ k ρ η q L z U sᶜ),
      (1 - 8*η) * Fintype.card (Col Q b k) ≤
        (Fintype.card A.I : ℝ) + (Fintype.card B.I : ℝ)

/-- An adequate pair of matrices (testing bits and complementary bits)
is available at scale N. -/
def Marker {α J : Type} {Q : Pencil} {b : ℚ}
    (τ : AlgebraicClosure ℚ →+* ℂ) (N : ℕ)
    (z : α → ℂ) (U : α → Table Q b J) (s : α → Set J) : Prop :=
  Markable τ (radius N) (extra N) (precision N) (rate N) z U s

end BSD.P4.Proxy.Slide
namespace BSD.P4.Masks
open Proxy.Slide BSD.P2 Filter

def Table.Slides {P : Pencil} {a : ℚ} {I I' : Type}
    (A : Table P a I) (B : Table P a I')
    (σ : AlgebraicClosure ℚ →+* ℂ)
    (u : I → ℂ) (v : I' → ℂ) (N : ℕ) (d loss : ℝ) : Prop :=
  ∀ {Q : Pencil} {b : ℚ} {J α : Type} {z : α → ℂ}
    {U : α → Table Q b J} {s : α → Set J}
    {τ : AlgebraicClosure ℚ →+* ℂ}, Marker τ N z U s →
    ∀ (h : I → α) (h' : I' → α), (∀ i, z (h i) = u i) → (∀ i, z (h' i) = v i) →
      A.Moves B atTop σ τ (U ∘ h) (U ∘ h') (s ∘ h) (s ∘ h') d loss

end BSD.P4.Masks

end OAI.NumberTheory.BirchSwinnertonDyer
