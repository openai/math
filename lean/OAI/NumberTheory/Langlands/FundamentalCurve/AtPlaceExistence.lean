module

public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.MotionWeil
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.SinglesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.WaveSumProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.FiniteExistence
import OAI.NumberTheory.Langlands.Ram.ExtensionClosure

/-!
# Full archimedean and nonarchimedean local existence theorem
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

open AtPlace GlobalLanglandsGroup

theorem local_existence (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ArtinContact K] [LocalLaws K] [Wave K] [FieldWaveContact K]
    [HasPicard K] [PicardLaws K] [PicardLoc K] [PicardFinite K] [PicardWave K]
    [HasWeilMap K] [GlobalWeilLaws] [WeilLocalization]
    (B : ∀ F : Type, ∀ [Field F] [NumberField F], BorelSpace (IdeleClass F)) :
    ∃ L : FullLocal K,
      letI := L
      FullLocalLaws K ∧ FullLocalPicard K ∧ FullFiniteContact K ∧ FullArchContact K := by
  have : WaveSum K := waveSum B
  have : SmallSingles K := smallSingles B
  have : Singles K := singles K
  have : SingledKernel K := singledKernel B
  have := Ram.extensionLaws
  obtain ⟨D⟩ := finite_exists K
  exact pair D


end OAI.NumberTheory.Langlands.FundamentalCurve
