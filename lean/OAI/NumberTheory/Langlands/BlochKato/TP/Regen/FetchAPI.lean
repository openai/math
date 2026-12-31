module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanData

/-!
# Critical fetching has small economic cost
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale

def FetchAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] : Prop :=
  ∀ {R : Rates K} {A : Aura K} (h : A.Shines R)
    {I : ℕ → Type} (q : QBatch I) {s u t : HD I K} {s' u'}
    (ds : A.Tableau s s') (du : A.Tableau u u')
    {x p}, (A.hbed I).Drape x p s t →
    POL (uf.cls fun n => ∑ᶠ i, Raw.vol A.P A.b (reps s n i)) →
    ∀ ut : u ≤ t, Loan (h.table q du) (h.table q ds)
      ((A.dust I).X.fetch s t (mark x p) ∘ₗ (A.dust I).X.Wup ut) (N.log ^ 4).exp

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
