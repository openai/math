module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Concert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge

import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Kit
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Provider
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Closure

/-!
# Closure: Epoch-free service and applications
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Gait

open Gait Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J} {d : Desk K}

theorem service (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (pl : d.Plays D S) (B : Braid D dye) (T : TanShift D.E) :
    (d.tactus B T (rot.radar R S)).Service := by
  exact (kit ch sa pl B T pw).service (Concerto.Tactus.provider Concerto.apiCall)

variable {tick : Unit} [Epoch tick]

theorem flowing (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (pl : d.Plays D S) (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target)
    {I : Batch} (bat : Battery (W.aura (T.zoom U)) R ℓ S I) :
    (d.cascade B T U W R (rot.radar R S) (bat.fleet.roll rot)).Flowing
      (d.tactus B T (rot.radar R S)) := by
  exact (mighty ch sa pl B T U bat).toFlowing
