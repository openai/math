module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rigging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Scale Pixel

/-- From Bottom to the manifest and lease, with frame and pixel
tools and the rectangular Face laws. The lease applies to
any guided deterministic fleet for the mask. -/
def LowerAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K]
    {R : Rates K} {A : Aura K} {I : ℕ → Type}
    (h : A.StageLights R) (q : QBatch I),
    Rigging → Kit R → A.dye.Face R →
    A.ink.Clear I → A.ink.Air I →
    ∀ {panel : Panel K}, (A.ink.dust I A.veil).Boarded panel.Use →
    ∀ {m : Mask (A.ink.dust I A.veil).X}, m.Bottom →
    m.Manifest R ∧ ∀ {l S M}, m.Guides l S M → m.Deterministic l S → YLease h q l S M

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
