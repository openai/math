module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Neon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Works
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Text

/-!
# Horizontal assembly: marker theorem

TP. Supplies the large family of readable solutions, given horizontal
Y laws and lease, a choir of known marker heights and multiplicity,
and the setup of the scaled aura and movement framework.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Aura Scale CX MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Uses active axes of width one, away from a spare width-one axis.
Conclusion: rack of length the Choir rank, sent into the baseline REC volume;
reading at any active axis sees that length (in the limit of standard depth). -/
def ArchAPI (R : Rates K) : Prop :=
  ∀ {A : Aura K} (s : A.Shines R) (a : A.Alloy)
    {I : Batch} (q : QBatch I)
    {d : Type} [Fintype d] {χ : Chime K d},
    Y.Fuse A.D A.dye χ R →
    ∀ {S : Finset (Place ℚ)} {l : LieQuotient K},
    Arc.archPin ∈ S → (∃ v ∈ S, v ≠ Arc.archPin) → Pixel.Taxed l S →
    ∀ {f : Fleet (A.dust I).X},
    f.Works S l (a.coef I) (a.sky I).spin →
    YLease s.toStageLights q l S f →
    ∀ {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
      {M : Rotor K p J} {C : Choir K d J},
    M.Sound → M.Lesser l → M.rate = 1/2 → C.Sound χ M.U →
    ∀ {z : ℕ} {active : Set ℕ},
    A.b z = 1 → (∀ x ∈ active, x ≠ z ∧ A.b x = 1) →
    ∀ η : ℝ, ∃ L : A.Lamp, ∃ g : L.Rack C →ₗ[A.Z.R]
      REC.Volume S η active (f.roll M) (a.sky I).spin 0,
      ∀ x ∈ active, ∀ ε : ℝ, 0 < ε → ∃ δ, 0 ≤ δ ∧
        (C.rank : ENNReal) ≤ A.Z.length (LinearMap.range (REC.view x δ ∘ₗ g)) +
          ENNReal.ofReal ε

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
