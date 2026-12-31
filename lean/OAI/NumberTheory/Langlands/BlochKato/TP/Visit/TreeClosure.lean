module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.TreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.VISAK.Visa
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest.Weather
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest.Flies
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.ReelsClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.OwnClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.FlyClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Extinction

/-!
# Tree case in the AVI context
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio Gait

set_option autoImplicit false

theorem topples
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid]
    {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
    {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
    {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
    {rot : Rotor K p J} {B : Braid D dye} {T : TanShift D.E} {d : Desk K}
    (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (rate : rot.rate = 1 / 2)
    (visa : VISAK D dye B) (sc : D.Scions dye B.sm)
    (pl : d.Plays D S) :
    Topples d B T (rot.radar R S) := by
  refine Tree.Forest.topples_of pl ch.equipped.rendered ch.inf_mem
    (B.endorsed T ch.equipped ch.ok)
    (fun {e} h => (Gait.service pw ch sa h B T).toResult)
    (Width.law pw ch sa B T)
    (spinner B T J ch.equipped ch.ok visa.scalar sc) aviation ?_
  intro F
  exact F.flies (owns pw ch sa B T) (Airlift.flightpath pw ch sa rate visa T)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
