module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kinematics
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Hall
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.BuildHall
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Engine.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stasis
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
Assembly.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric _root_.Filter Scale

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {A : Aura K} (h : A.Shines R) (I : Batch)

include h

theorem hall (kit : Kit R) : Hall (A.salt I).X := by
  cases h.rig
  have b := h.boarded_plus I.alloySize
  obtain ⟨useX,loupe⟩ := b.X_use
  refine buildHall kit.tower kit.fleetline useX useX.loom.bounds loupe ?_
  obtain ⟨M, _, _, X, fuel, calm, η, cast⟩ :=
    (h.clear I.alloySize).bite_cast (h.air I.alloySize dark) (b.cloud _) (b.cloud _) b.toOK.nested
  exact trustShort fuel.toSeed cast calm loupe useX.loom.alit

theorem goods {x y : ℕ} {p q : HP I K}
    (hne : x ≠ y) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (A.salt I).Good {mark x p, mark y q} :=
  (h.boarded I.alloySize).good fun _ u =>
    (u.monic (.marks hne hp hq)).regular (mark_nonneg.mpr hq)

end

theorem release
    (kits : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [ContactMarginal K] [PrimeDistribution K] (R : Rates K) [R.Valid], Kit R) :
    Kinematics := by
  intro K _ _ _ _ _ _ _ _ _ _ R _ A sh a I m manifest ok pay st l S tax
  obtain ⟨w,declares,voices⟩ := manifest
  have kit := kits R
  let G : Engine (A.salt I) :=
    ⟨hall sh I kit, (sh.boarded I.alloySize).raw.toHBasicWeft, goods sh I, R,
      kit.splash, kit.chorus, S, l, tax, a.coef I, m, ok, pay, w, declares, voices⟩
  have links : G.Connects (a.sky I).spin := fun z h =>
    ⟨h.castRows, (a.row I).coef_single (a.stir I) z h (a.diag I z h) h.roundRows, fun _ _ => rfl⟩
  exact ⟨G.hall.deterministic l S, G.fleet, G.guides, G.works kit.glyph links st,
    fun _ => G.calm kit.glyph⟩

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
