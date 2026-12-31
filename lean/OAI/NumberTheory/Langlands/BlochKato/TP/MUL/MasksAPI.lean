module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Gear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Feedback
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Copper
public import OAI.NumberTheory.Langlands.BlochKato.TP.WalletData

/-!
# Mask seam at Aura
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Scale

def MasksAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    {R : Rates K} {A : Aura K}
    (h : A.Shines R) (a : A.Alloy) (I : Batch) (q : QBatch I),
    ∃ m : Mask (A.dust I).X,
      m.OK ∧ m.Bottom ∧ m.Pays (a.coef I) ∧ m.Stirs (a.sky I).spin ∧
      (∀ {p : ℕ} [Fact p.Prime] {x} (u : A.Feedback p x) (w : u.Returns), m.Inter (w.XOp I)) ∧
      m.Copper A.panel (h.wallet q) (a.coef I)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
