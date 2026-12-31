module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Covariance
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Calibration
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Calibrate
import OAI.NumberTheory.Langlands.BlochKato.GCC.MatchFinal
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.LAG.CompactClosure

/-! # Good-level calibration theorem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

open GlobalLanglandsGroup

set_option autoImplicit false

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] spine

theorem certificate
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {D : Wall ι W} (res : Restored D) (full : Full D.label)
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp} {L : Prolongation.Source v →ₜ* W}
    (h : Prolongation.Compatible ι D.label (.id W) l L) :
    PulseCertificate D l L := by
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone
  have := LAG.compactAPI
  obtain ⟨B, hB, T, hT⟩ := Closure.existsTower
  exact calibrate (supplyAndActuation T ι).2 res full h

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
