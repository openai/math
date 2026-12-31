module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.SheerStarAPI.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression.StarProof

/-!
# Star propagation for transverse compression

Proof closure. See `SheerStarAPI.StarAPI` for statement and `StarProof`
for explanation.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio

theorem sheerStar {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [Fabric.ForestTheorem] [PaletteAPI K] (era : Pixel.EraAPI K) :
    SheerStarAPI K := by
  constructor
  intro E I U P X m ι τ L _ _ _ k p x y W r u π s J d c hu hp firm rect f ad
  let q : Compression.Probe k L := ⟨u, π, hu, hp, fun e => firm e⟩
  obtain ⟨_, _, ne⟩ := exists_pair_ne (Place ℚ)
  exact Compression.burn q c rect era ne f ad

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
