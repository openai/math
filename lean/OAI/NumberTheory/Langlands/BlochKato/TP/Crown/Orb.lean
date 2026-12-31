module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.WalletData
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Copper
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.LowerAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kinematics
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# Crown: movement choices on the X side

Given the Masks, Lower and Kinematics laws (and a handful of shared
ambient inputs), we may always make these choices.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio Scale MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {A : Aura K}

structure Polished (h : A.Sound R) {I : Batch} (m : Mask (A.salt I).X) : Prop where
  ok : m.OK
  bottom : m.Bottom
  pays : m.Pays (h.coef I)
  stirs : m.Stirs (h.sky I).spin
  inter {p : ℕ} [Fact p.Prime] {x} (u : A.Feedback p x) (w : u.Returns) :
    m.Inter (w.XOp I)
  copper : m.Copper A.panel (h.wallet I.alloySize) (h.coef I)

/-- Pre-trial movement choices: batch, mask and fleet exhibiting the
properties from Masks + Lower + Kinematics. -/
structure Orb (h : A.Sound R) (l : LieQuotient K) (S : Finset (Place ℚ)) where
  I : Batch
  π : I.Blocks
  long : LongBlocks π
  many : ManyBlocks π
  m : Mask (A.salt I).X
  polished : Polished h m
  manifest : m.Manifest R
  deterministic : m.Deterministic l S
  fleet : Fleet (A.salt I).X
  guides : m.Guides l S fleet
  works : fleet.Works S l (h.coef I) (h.sky I).spin
  calm : ∀ {d} (op : (A.salt I).X.Op (A.salt I).X ∅ d),
    m.Inter op → fleet.Calm S l op
  lease : YLease h.toStageLights I.alloySize l S fleet

structure Summit (R : Rates K) : Prop where
  polish : ∀ {A : Aura K} (h : A.Sound R) (I : Batch),
    ∃ m : Mask (A.salt I).X, Polished h m
  lower : LowerAPI
  kinematics : Kinematics

variable [ContactMarginal K] [PrimeDistribution K] [R.Valid]
  {l : LieQuotient K} {S : Finset (Place ℚ)}

theorem Summit.ascend (g : Summit R) (pixel : Pixel.Kit R) (h : A.Sound R)
    (face : A.dye.Face R) (taxed : Pixel.Taxed l S) :
    Nonempty (Orb h l S) := by
  obtain ⟨I, π, long, many⟩ : ∃ (I : Batch) (π : I.Blocks), LongBlocks π ∧ ManyBlocks π :=
    ⟨_, _, LongBlocks.rowsOf_well _, ManyBlocks.well_rowsOf _⟩
  obtain ⟨m, pol⟩ := g.polish h I
  have q := I.alloySize
  obtain ⟨man, license⟩ := g.lower h.toStageLights q h.rig pixel face (h.clear q)
    (h.air q _) (h.boarded q) pol.bottom
  obtain ⟨det, f, guide, works, calm⟩ :=
    g.kinematics h.toShines h.toAlloy I m man pol.ok pol.pays pol.stirs l S taxed
  exact ⟨⟨I, π, long, many, m, pol, man, det, f, guide, works, calm, license guide det⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
