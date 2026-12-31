module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Balanced

/-!
# Launch payload

A seam in the TP proof between two sorts of data:

* below: scalar budgets, entropy lengths, positive wires, marker cuts;
* above: cohomology, fees and feedback.

In particular it contains **no choice of ED package**.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Local

variable {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K] [Fintype d]

structure Lights (R : Rates K) (χ : Chime K d) (A : Aura K) : Prop where
  stage : A.StageLights R
  fuse : Y.Fuse A.D A.dye χ R
  face : A.dye.Face R

def Orbiter (R : Rates K) (χ : Chime K d) : Prop :=
  ∃ A : Aura K, Lights R χ A ∧
    ∃ (G : ℕ → Globe) (g : A.D.Gnomon G), (∀ i, (G i).Works) ∧ g.Balanced A.dye

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
