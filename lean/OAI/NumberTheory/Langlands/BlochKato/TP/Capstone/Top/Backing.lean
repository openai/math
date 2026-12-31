module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
# A common premise for related results at a site

We can always get these additional hypotheses on a site. This is
only positive; we needn't ask what the hypotheses mean for an
interpretation of other results at that site (or indeed, of consequences
of these hypotheses that don't mention them).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

namespace Top
open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Backing (R : Rates K) {D : Cadre K} (dye : D.Pigment) : Prop :=
  ∃ (_ : StabProjection K) (_ : ArtinContact K) (_ : ContactMarginal K)
    (_ : PrimeDistribution K) (_ : R.Valid)
    (W : D.Swivel dye), W.L.Fixture R ∧ dye.OK ∧ dye.Face R

end Top
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
