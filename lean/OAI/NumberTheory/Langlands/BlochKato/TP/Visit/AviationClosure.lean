module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.VISAK.Visa
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex

import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Aviate
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.OwnClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.TreeClosure

/-!
# Archimedean visibility in the charged context

Assembly file.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio

theorem apparent
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid]
    {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
    {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
    {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
    {rot : Rotor K p J} {B : Braid D dye} {T : TanShift D.E} {d : Gait.Desk K}
    (pw : Powered R)
    (ch : Charged R W ℓ S)
    (sa : Sailing rot ℓ)
    (rate : rot.rate = 1 / 2)
    (visa : VISAK D dye B) (sc : D.Scions dye B.sm)
    (pl : d.Plays D S) :
    Apparent d B T (rot.radar R S) := by
  exact aviate pl (B.endorsed T ch.equipped ch.ok) ch.equipped.rendered
    (Capstone.X.recovery pw ch sa pl B T)
    (owns pw ch sa B T)
    (topples pw ch sa rate visa sc pl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
