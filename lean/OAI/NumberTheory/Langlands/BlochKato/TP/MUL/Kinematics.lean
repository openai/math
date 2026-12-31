module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Works
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest

/-!
# Kinematics

Assembly interface for MUL upper.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Scale Studio

/-- Given the manifest and payments (MUL lower) plus taxes, there is
a whole fleet of movements, unique at each eligible letter/fee,
calm against every op commuting with the mask, working across
representation changes, and supporting pass, twists, and wind.

The QBatch hypothesis of Lower is automatic here (`Batch.alloySize`). -/
def Kinematics : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid]
    {A : Aura K} (_ : A.Shines R) (a : A.Alloy) (I : Batch)
    (m : Mask (A.salt I).X),
    m.Manifest R → m.OK → m.Pays (a.coef I) → m.Stirs (a.sky I).spin →
    ∀ l S, Pixel.Taxed l S →
      m.Deterministic l S ∧
      ∃ f : Fleet (A.salt I).X, m.Guides l S f ∧
        f.Works S l (a.coef I) (a.sky I).spin ∧
        ∀ {d} (op : (A.salt I).X.Op (A.salt I).X ∅ d), m.Inter op → f.Calm S l op

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
