module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.SpanAPI

/-!
# Verified combs
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {I : ℕ → Type}

structure Heard (r : Radar K J) (D : Dial K I) : Prop where
  qp : RowQP (D.span r)
  reads : ∀ᶠ n in uf.f, ∀ i, r.Reads (D.p n) (D.e n i) (r.comb (D.p n) (D.e n i))

/-- With qualified inputs, the chosen combs work eventually. -/
def HeardAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {J : Type} [Fintype J] {r : Radar K J} {l : LieQuotient K},
    Rated r l →
    ∀ {I : ℕ → Type} {D : Dial K I}, D.OK → Heard r D

lemma HeardAPI.span (h : HeardAPI) : SpanAPI := fun rate _ _ ok => (h rate ok).qp

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
