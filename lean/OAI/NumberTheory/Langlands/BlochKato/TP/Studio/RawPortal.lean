module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable {I : ℕ → Type}

namespace Bar

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  (t : Bar (HP I K) (HS I K) (HB I)) (X : HD I K → Submodule R M)

/-- An effective null pad of cost at most ε on L, zero elsewhere. -/
structure SmallPad (L : Finset ℕ) (ε : HB I) (v : HD I K) : Prop where
  nonneg : 0 ≤ v
  null : t.Null v
  le (j : ℕ) : t.bed.shift v j ≤ if j ∈ L then ε else 0

/-- Stability at high twists for sufficiently cheap pads. -/
def Calm : Prop :=
  ∀ d, t.High d → ∀ L, ∀ᶠ ε in HB.tiny I, ∀ v, t.SmallPad L ε v →
    X (d+v) = X d ∧ (t.High (d-v) → X (d-v) = X d)

/-- Can sandwich by short twists while keeping any finite list of sections unchanged. -/
def Sandwich : Prop :=
  ∀ (d : HD I K) (s : Finset (HD I K)),
    ∃ v c, t.SmallPad d.axes 1 v ∧ c.AllShort ∧ d-v ≤ c ∧ c ≤ d+v ∧
      ∀ e ∈ s, X (e-v) = X e ∧ X (e+v) = X e

end Bar

/-- The raw portal theorem (input for applying `Bar.Portal`). -/
class RawPortal : Prop where
  law
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {P : Packets K} {I : ℕ → Type} {b : ℕ → ℝ}
    {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer E uf.ultra s κ} {U : Raw P b T} :
    U.OK → QBatch I → (P.hbar I b).Calm U.w ∧
      (U.Air I → (P.hbar I b).Fueled U.w (P.wind I b))
  stasis
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {P : Packets K} {I : ℕ → Type} {b : ℕ → ℝ}
    {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {X : HD I K → Submodule R M} :
    (P.hbar I b).Seed X → (P.hbar I b).Calm X →
      (P.hbar I b).Sandwich ((P.hbar I b).sat X)

variable [RawPortal] {U : Raw P b T}

theorem Raw.OK.calm (h : U.OK) (hI : QBatch I) : (P.hbar I b).Calm U.w :=
  (RawPortal.law h hI).1

theorem Raw.OK.fueled (h : U.OK) (a : U.Air I) (hI : QBatch I) :
    (P.hbar I b).Fueled U.w (P.wind I b) :=
  (RawPortal.law h hI).2 a

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
