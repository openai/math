module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Hall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TrustShort
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Floatpost.BuoyLine
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Ink
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Unwind

/-!
Obtaining chart faithfulness and the propagation/detection principle from geometry.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

theorem buildHall (tower : TowerAPI K) (fleetline : FleetlineAPI K)
    {p : Panel K} (use : p.Use F)
    (bounds : F.Bounds (p.bed I) (hRoad I K))
    (loupe : F.Loupe) (trust : F.TrustShort) :
    Hall F where
  toHWeft := use.toHWeft
  covered := use.loom.covered
  tower := tower
  fleetline := fleetline
  faithful := (Floatpost.atlas fleetline p use.toHBasicWeft).faithful use.loom bounds loupe
  erase {q} qp := CanErase.of fun _ _ ne =>
    Fabric.erase p.P use.loom bounds loupe trust (stamps K q p) (by
      intro r u sh nn c
      rw [← seam_pair, ← seam_turn]
      exact run use.toHBasicWeft tower qp r.lt.ne.symm (turn_nonneg.mpr nn) sh.turn c) ne

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
