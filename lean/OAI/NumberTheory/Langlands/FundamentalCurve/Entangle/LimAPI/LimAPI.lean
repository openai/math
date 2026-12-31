module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX

/-!
Interface: relaxation of real charts.
-/

public section

universe u v w

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise

class LimAPI : Prop where
  bdd {I : Type u} {U : UFrame I} [U.CI]
    {L : I → Type v} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {M : Type w} [CompleteLattice M] [Ranked M] [CutOK M]
    {ι : Type} [Fintype ι]
    {s : I → ℝ} {κ : Fin 2 → ℝ} {c : ∀ i, Chart (L i) ι} {e : I → Form (Test ι)}
    (q : RankLimit U L s M)
    (hs : ∀ i, 0 < s i)
    (hc : ∀ i, AX (c i) κ (e i))
    (he : ∀ X ∈ tests ι, ∀ Y ∈ tests ι, ∃ b : ℝ, ∀ᶠ i in U.f, b ≤ s i * e i X Y)
    (hw : ∀ X ∈ tests ι, ∃ C, ∀ᶠ i in U.f, s i * ((c i).w X).toReal ≤ C) :
    ∃ d, LimAll q c d
  small {I : Type u} {U : UFrame I} [U.CI]
    {L : I → Type v} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {M : Type w} [CompleteLattice M] [Ranked M] [CutOK M]
    {ι : Type} [Fintype ι]
    {s : I → ℝ} {κ : Fin 2 → ℝ} {c : ∀ i, Chart (L i) ι} {e : I → Form (Test ι)}
    (q : RankLimit U L s M)
    (hs : ∀ i, 0 < s i)
    (hc : ∀ i, AX (c i) κ (e i))
    (g : Form (Test ι))
    (he : ∀ X Y, Tendsto (fun i => s i * e i X Y) U.f (𝓝 (g X Y)))
    (hw : ∀ X ∈ tests ι, Tendsto (fun i => s i * ((c i).w X).toReal) U.f (𝓝 0)) :
    ∃ d, LimAll q c d ∧ AX d κ g ∧ ∀ X ∈ tests ι, d.w X = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
