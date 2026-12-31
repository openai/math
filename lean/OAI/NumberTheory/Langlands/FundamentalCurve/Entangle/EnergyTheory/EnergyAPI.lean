module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps

/-! Real chart energy theory interface. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

universe u

class EnergyTheory : Prop where
  criterion {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)} :
    WeakAX c κ e → AX c κ e
  ofPD {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : BaseAX c κ e)
      (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
        X.test ∈ interior (tests ι) → Y.test ∈ interior (tests ι) → c.Rect κ e X Y) :
    AX c κ e
  good {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : AX c κ e) {n} {G : FlagChain L n} {X : Test ι}
      (hG : c.IsGrade G) (hx : X ∈ interior (tests ι)) (hf : c.gW G X ≠ ∞) :
    c.Good G
  grade {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : AX c κ e) {n} {G : FlagChain L n} (hG : c.Good G) :
    AX (c.grade G hG.reg) κ e
  centerGrade {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : AX c κ e) {n} {G : FlagChain L n} (hG : c.Good G) :
    AX (c.centerGrade G hG.reg) κ (e - c.g G + cross κ (c.g G))
  legal {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : AX c κ e) {n} {G : FlagChain L n} (hG : c.Good G) :
    Legal (tests ι) (c.state κ e G)
  /-- Refine an actual grade, preserving the energy exactly. In particular,
  the refinement argument works also on all grades refining a fixed base grade. -/
  refine {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      (h : AX c κ e) (hc : c.Closed) {n} {G : FlagChain L n} (hG : c.Good G)
      {X : Test ι} (hX : X ∈ interior (tests ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∃ F : FlagChain L m, c.Good F ∧ Set.range G.cut ⊆ Set.range F.cut ∧
      Refines (tests ι) (c.state κ e G) (c.state κ e F) ∧
      (c.state κ e F).w X = (c.state κ e G).w X ∧ (c.state κ e F).r X ≤ ε

theorem EnergyTheory.graded [EnergyTheory.{u}]
    {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    (h : AX c κ e) (hc : c.Closed) : Graded (tests ι) (c.states κ e) where
  legal := by
    rintro _ ⟨_,_,hG,rfl⟩
    exact EnergyTheory.legal h hG
  refine := by
    rintro _ X ε ⟨_,_,hG,rfl⟩ hX hε
    obtain ⟨m,F,hF,_,hR,hW,hr⟩ := EnergyTheory.refine h hc hG hX hε
    exact ⟨_, ⟨m,F,hF,rfl⟩, hR, hW.le.trans (le_add_of_nonneg_right hε.le), hr⟩
