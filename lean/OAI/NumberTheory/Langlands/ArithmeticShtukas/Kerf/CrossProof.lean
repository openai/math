module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Buoy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Coastal

/-!
# Activating coastal crossings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Stereo Supply PIT Anchor Emission Cuisine Cuisine.Tide Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}

variable [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}] [Coast]

theorem crossLaw : CrossLaw := by
  intro F _ _ B S g s I W U K v r σ h send Z _ π wide M d c wd wc
  obtain ⟨_,_,p⟩ := wc.primed
  obtain ⟨_,_,p'⟩ := wd.primed
  obtain ⟨_,hc⟩ := wc.good
  obtain ⟨_,hd⟩ := wd.good
  exact coastal h p p' hc hd (fun t => buoy_case K v h send wd wc t)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
