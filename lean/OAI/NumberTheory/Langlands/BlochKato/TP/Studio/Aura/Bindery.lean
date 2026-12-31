module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Braces
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Feedback
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Mallet.Valid.Mallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Ember

/-!
# The dock of all batches attached to Aura

Bindery collects the bridge (and both forgetful maps) at every batch
with the transport properties needed for Crown. It also outputs, over
the original paint, a pair projection comparison (Mallet) with
fixed prime-power coefficients.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Local notation for Aura's panel. -/
abbrev quay (A : Aura K) : Panel K := ⟨A.P, A.b⟩

structure Bindery (A : Aura K) : Prop extends A.Braces where
  nation (p : ℕ) [Fact p.Prime] (I : Batch) :
    CX.Nation A.quay (toBraces.dock p I)
  returns {p : ℕ} [Fact p.Prime] {x} (u : A.Feedback p x) :
    u.OK → u.Returns
  mallet : ∃ F, ∀ (p : ℕ) [Fact p.Prime],
    ∃ m : D1.Mallet A.T F (fun n => A.paint (digit p (height p n))), m.Valid A.P A.b

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
