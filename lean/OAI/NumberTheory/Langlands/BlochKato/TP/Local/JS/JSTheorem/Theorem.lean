module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Wrap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.FrameVibrato
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime

/-!
# Statement: JS and JO
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio

def JSTheorem : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (S : Stage K), S.Ready →
    ∀ {G : ℕ → Globe} {C : Carillon S.spools (tack K) G} (L : Chimes C)
    (p : ℕ) [Fact p.Prime] (M : Coef) (kill : ∀ a : M, p • a = 0),
    (S.F M).Vibrato →
    Report S.bed.Wrap (L.clock p M (primary_of_kill kill))

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
