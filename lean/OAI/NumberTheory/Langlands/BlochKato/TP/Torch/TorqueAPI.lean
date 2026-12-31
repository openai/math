module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stage

/-!
# Scene to twist stages (P9 TP)

This is the interface used when constructing twist stages from markers on compact
tapes. The abstract comparison assumes Scene statistics (Tells, TellsAt) produced
via Kindle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch


open Filter Twist Join

variable {I : Type}

def high (μ : Type) (n : ℕ) : μ → ℝ := fun _ => span n

/-- Hypotheses on a sequence of cartridges and chosen wire, with prescribed
stage sizes N, and root pins m. -/
structure Strokes (U : Filter I) (N : I → ℕ) (m : I → Pin)
    {μ : Type} (A : Anch)
    {L : I → Type} [∀ i, CompleteLattice (L i)]
    [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    (w : ∀ i, WPin A → L i)
    (u : I → Ultrafilter ℕ) (C : ∀ i, Cartridge μ (L i)) (K : ∀ i, A → L i) : Prop where
  marker : Tendsto N U atTop
  pin : Tendsto m U atTop
  free : ∀ᶠ i in U, (u i : Filter ℕ) ≤ atTop
  tells : ∀ᶠ i in U,
    (C i).Tells (u i) (Pin.width (m i)) (high μ (N i)) (bandVol (total μ (N i)))⁻¹
  tellsAt (a : A) : ∀ᶠ i in U,
    (C i).TellsAt (u i) (Pin.width (m i)) (high μ (N i)) (bandVol (total μ (N i)))⁻¹
      (K i a) (-A.width a)
  top : ∀ᶠ i in U, K i ⊤ = ⊤
  meet (a b : A) : ∀ᶠ i in U, K i (a ⊓ b) = K i a ⊓ K i b
  wire (p : WPin A) : ∀ᶠ i in U, w i p = ((C i).pin (m i - p.1)).ge 1 ⊓ K i p.2

/-- Main torque transfer, yielding stages as required for Actor assembly. -/
class TorqueAPI : Prop where
  stage {I : Type} {U : Filter I} {N : I → ℕ} {m : I → Pin}
    {μ : Type} [Finite μ] [Nonempty μ] {A : Anch}
    {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {w : ∀ i, WPin A → L i} {u : I → Ultrafilter ℕ} {C : ∀ i, Cartridge μ (L i)}
    {K : ∀ i, A → L i} :
    Strokes U N m A w u C K → StageLooks U N μ A (fun _ => rk) w

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
