module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Graded
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Match.Efficient

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open scoped Matrix.Norms.Elementwise
open FundamentalCurve.Entangle

namespace FundamentalCurve.Entangle.Chart

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]

/-- Regularity and additivity along sector faces. -/
structure Sectors (c : Chart (Sb (bipro X)) ι) (slope : S → Test ι →ₗ[ℝ] ℝ) : Prop where
  reg : ∀ A, c.reg (Sb.face X A)
  value : ∀ A t, c.deg (Sb.face X A) t =
    ∑ s, (Set.indicator A fun i => slope i t * len C (X i)) s

/-- Semistability on each sector. -/
def Semi (c : Chart (Sb (bipro X)) ι) (slope : S → Test ι →ₗ[ℝ] ℝ) : Prop :=
  ∀ s x, x ≤ Sb.face X {s} → c.reg x → ∀ t ∈ tests ι, c.deg x t ≤ slope s t * rk x

end FundamentalCurve.Entangle.Chart

namespace FundamentalCurve.Gap

open scoped BigOperators

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Output anomaly at a fixed scale α, for charged tests `P N`
and any good refinements. -/
def Anomaly (M : Match I S) (c : Chart (Sb (bipro X)) ι)
    (slope : S → Test ι →ₗ[ℝ] ℝ) (κ : Fin 2 → ℝ) (e : Form (Test ι))
    {m : Sample I n → ℕ}
    (G : ∀ ω, FlagChain (Sb (bipro X)) (m ω)) (α : ℝ) : Prop :=
  ∀ {m' : Sample I n → ℕ} (H : ∀ ω, FlagChain (Sb (bipro X)) (m' ω)), (∀ ω, c.Good (H ω)) →
    (∀ ω, Set.range (G ω).cut ⊆ Set.range (H ω).cut) →
    ∀ q : Fin n → ℝ, q ⬝ᵥ q = 1 → ∀ P N : Sample I n → Test ι,
      (∀ ω, P ω ∈ tests ι) → (∀ ω, N ω ∈ tests ι) →
      (∀ ω s, 0 < len C (X s) → slope s (P ω) = M.charge ω q s) →
      (∀ ω s, 0 < len C (X s) → slope s (N ω) = -M.charge ω q s) →
      α * len C (bipro X) ≤ 𝔼 ω,
        let t := c.state κ e (H ω)
        t.g (P ω + N ω) (P ω + N ω) +
          2 * (t.r (P ω) + t.r (N ω) + t.w (P ω) + t.w (N ω) - 2 * len C (bipro X))

/-- Statement at fixed tolerances. -/
def GapLaw (K α η δ : ℝ) : Prop :=
  ∀ {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      {X : S → C} {ι : Type} [Fintype ι]
      {c : Chart (Sb (bipro X)) ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
      {slope : S → Test ι →ₗ[ℝ] ℝ},
    c.Closed → AX c κ e → c.Sectors slope → 0 < len C (bipro X) →
    ∀ {I : Type} [Fintype I] [DecidableEq I] {M : Match I S}
      {n : ℕ} {F : Score (Sb (bipro X))}, M.Efficient F n K →
    ∀ (T : Sample I n → Test ι), (∀ ω, T ω ∈ tests ι) →
      (∀ (p : SignedPerm n) ω, T (p.move ω) = T ω) →
      (𝔼 ω, (c.w (T ω)).toReal) ≤ δ * len C (bipro X) →
    ∀ {d : ℕ} (D : FlagChain (Sb (bipro X)) d) {s : Fin d → ℝ}, Antitone s →
      D.score s = F → (∀ i, c.reg (D.cut i)) →
      -δ * len C (bipro X) ≤ D.readout (c.d (𝔼 ω, T ω)) s →
      ∃ m : Sample I n → ℕ, ∃ G : ∀ ω, FlagChain (Sb (bipro X)) (m ω),
        (∀ ω, c.Good (G ω)) ∧
        (𝔼 ω, (c.state κ e (G ω)).w (T ω)) ≤ η * len C (bipro X) ∧
        Anomaly M c slope κ e G α

/-- Gap theory (proof obligation in the terminal closure). -/
class GapTheory : Prop where
  gap : ∀ K : ℝ, 1 ≤ K → ∃ α > 0, ∀ η > 0, ∃ δ > 0, GapLaw K α η δ
  calibration {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      {X : S → C} {ι : Type} [Fintype ι]
      {κ : Fin 2 → ℝ} {e : Form (Test ι)} {t : Test ι}
      {c : Chart (Sb (bipro X)) ι}
      {slope : S → Test ι →ₗ[ℝ] ℝ}
      (ha : AX c κ e) (hs : c.Sectors slope) {m} {G : FlagChain (Sb (bipro X)) m}
      (hg : c.Good G) (ht : t ∈ tests ι) :
      (∑ s, slope s t ^ 2 * len C (X s)) ≤ (c.state κ e G).w t
  semistable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      {X : S → C} {ι : Type} [Fintype ι]
      {κ : Fin 2 → ℝ} {e : Form (Test ι)} {t : Test ι}
      {c : Chart (Sb (bipro X)) ι}
      {slope : S → Test ι →ₗ[ℝ] ℝ}
      (ha : AX c κ e) (hs : c.Sectors slope) (hm : c.Semi slope)
      (ht : t ∈ tests ι) :
      (c.w t).toReal = ∑ s, slope s t ^ 2 * len C (X s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
