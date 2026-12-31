module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Windows
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Receives
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Lock
import OAI.NumberTheory.Langlands.GM.Localize
import OAI.NumberTheory.Langlands.WD.WDEuler

/-! # Calibration at every finite place, including ℓ -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Prolongation WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  {D : Wall ι W}
  {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
  {L : Source v →ₜ* W}

variable [GeoAPI] [IndGeomAPI] [LocalWDTheory] [GeoWeightPurity] [LAG.CompactAPI]

theorem calibrate {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K] (act : Actuation K ι)
    (res : Restored D) (full : Full D.label)
    (h : Prolongation.Compatible ι D.label (.id W) l L) :
    PulseCertificate D l L where
  pure _ hx hs := GeoWeightPurity.simple_weight hx hs ι
  supply := supply full
  reading φ hf := by
    let z := Units.map (RingHom.toMonoidHom ι.symm.toRingHom)
      (qCpow (LocalWeil v.Comp) (-(1/2)))
    have hz : ι z.val = qCpow (LocalWeil v.Comp) (-(1/2)) := ι.apply_symm_apply _
    let k := home (L (φ,1))
    refine ⟨propose D k z, fun X hx => ⟨(slot ι X hx).property, ?_⟩, ?_⟩
    · intro Y w hw f y
      rw [← Semi.across_apply, propose_eq D k z hx, heat_thermal hx Y w hw f y, D.see_self,
        map_smulₛₗ,map_smul,map_zpow₀, ← hz]
      rfl
    · intro U hu hun n _ _ b S _ _ C vC
      exact lock b ι vC hf hu
        (((GM.good hu.1 l).localWD_iso (hu.1.loc v)
          (U.galRes_iso_of_base (Subsingleton.elim ..))).unramified_iff.mpr hun)
        (receives act h res hf hz)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
