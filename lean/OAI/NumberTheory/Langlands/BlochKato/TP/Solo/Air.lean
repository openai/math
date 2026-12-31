module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Craft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.VISAK.Visa

/-!
# Ingredients of an experiment

One craft for all epochs.
It gives extra data for visibility (`VISAK`),
and can be used at every zoom for preparing comparison (`Zenith`).
Separately, Powered provides zoom and amplification (`Battery`) data.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Scale Crown Launch

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d : Type} [Fintype d] {χ : Chime K d} {R : Rates K}

structure Air (C : Craft R χ) : Prop where
  extra : VISAK C.D C.dye C.B
  χsound : χ.Sound
  spare : χ.Spare
  lights : ∀ {i : Unit} [e : Epoch i] (U : Zoom (epoch := e) C.D.E), Lights R χ (C.W.aura U)
  zenith : ∀ {i : Unit} [e : Epoch i] (U : Zoom (epoch := e) C.D.E),
    ∃ z, Zenith R χ (C.W.aura U) z

structure Atmosphere (R : Rates K) : Prop extends Powered R where
  air : ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (C : Craft R χ), Air C
  tax : Pixel.TaxAPI K

theorem Air.orbiter {C : Craft R χ} (h : Air C) (pow : Powered R) {i : Unit} [e : Epoch i] :
    Orbiter (epoch := e) R χ :=
  let U := (pow.zoom (epoch := e) C.D.E).some
  ⟨_, h.lights U, C.G, C.g, C.works, C.bal⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
