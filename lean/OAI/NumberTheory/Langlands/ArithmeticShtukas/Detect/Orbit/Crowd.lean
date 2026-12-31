module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Blurring

/-!
# Exchangeable crowds instead of uniform splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit

open Equiv Filter Topology

variable {E O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entourage of exchangeable separated readings, enough to extract cubes. -/
def Screen.Crowd (S : Screen E O) (W : Set E) : Prop :=
  ∃ B : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J],
    ∃ r : J → Reading E O,
      (∀ i, r i ∈ S.span) ∧
      (∀ w ∈ W, ∀ i j, i ≠ j → S.size ((r i - r j) w) ∈ Set.Icc 1 B) ∧
      ∀ σ : Perm J, ∃ τ, ∀ i w X, r (σ i) w (S.perm τ X) = r i w X

def CrowdLaw : Prop :=
  ∀ {E O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Screen E O),
    ∀ w, ¬Blurs S.m (fun σ => S.pin σ w) →
    ∃ U ∈ 𝓝 w, ∀ W ⊆ U, S.Crowd W

def CrowdCube : Prop :=
  ∀ {E O G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Screen E O) {T : G → E → E} {l : G → ℝ} {W : Set E},
    S.Isometric T → S.Crowd W →
    Nonempty (Extract.Reservoir T l W) →
    ∀ D n₀ : ℕ, ∃ n ≥ n₀, Nonempty (S.Cube T l W D n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
