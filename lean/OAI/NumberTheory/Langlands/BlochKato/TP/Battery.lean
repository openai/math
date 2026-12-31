module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Works
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face

/-!
# Powering a batch

Context for running arch tests at a Zoom, using arbitrary row counts (within
our growth bound). Recovery will use batch amplification as entropy pressure.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

open MUL

/-- A vehicle like the Crown orb, without the block and size requirements. -/
structure Battery (A : Aura K) (R : Rates K)
    (l : LieQuotient K) (S : Finset (Place ℚ)) (I : Batch) where
  a : A.Sound R
  taxed : Pixel.Taxed l S
  fleet : Fleet (A.salt I).X
  works : fleet.Works S l (a.coef I) (a.sky I).spin
  lease : YLease a.toStageLights I.alloySize l S fleet

abbrev Battery.spin {A : Aura K} {l S I} (b : Battery A R l S I) :=
  (b.a.sky I).spin

def BatteryAPI (R : Rates K) : Prop :=
  ∀ {A : Aura K} {l S}, A.StageLights R → A.dye.Face R → Pixel.Taxed l S →
    ∀ I, Nonempty (Battery A R l S I)

end OAI.NumberTheory.Langlands.BlochKato.TP
