module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stove
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.Proof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Recover
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bake
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FlaskConstruction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Sleeve.SleeveProof

/-! # Packet backend -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

open Filter Set

namespace VorticityPreparation.LocalizedVorticity

public theorem backendTheory [Track.UncutAPI]
    [Chamber.TameTheory] [Passive.Theory] [Passive.DepartureTheory]
    [ImpulseTheory] [Chamber.ViscousTheory] :
    BackendTheory := by
  constructor
  obtain ⟨d, law⟩ := Track.uncut
  intro _ c h
  obtain ⟨m, hm⟩ := h.depth
  have cost : ∀ᶠ V in atTop, ∀ n ∈ Iic m, holderInterpCost n ≤ V :=
    (eventually_all_finite (finite_Iic _)).mpr fun _ _ => eventually_ge_atTop _
  have hv := h.grows_V.tendsto
  filter_upwards [Shield.wallet h, hm,
    hv.eventually cost,
    h.grows_M.tendsto.eventually (eventually_ge_atTop (d : ℝ))]
    with i wc dep cp hd
  have cost : ∀ n ≤ (c i).depth, holderInterpCost n ≤ (c i).V :=
    fun n hn => cp n (hn.trans dep.le)
  have kit := Shield.Wallet.kit (c i)
  have sc := wc.scissors
  have heat := wc.fare.toHeater
  have recovers := Caps.recovery heat sc cost law hd
  exact ⟨recovers, Caps.smelter law hd,
    Caps.flask recovers kit heat sc, Caps.kiln heat sc cost, wc.fare, kit, Sleeve.sleeve kit⟩

end VorticityPreparation.LocalizedVorticity

end OAI.MathematicalPhysics.NavierStokes
