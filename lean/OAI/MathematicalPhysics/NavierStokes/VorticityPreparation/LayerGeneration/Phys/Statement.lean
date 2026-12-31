module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Statement

/-!
# Physical theory API for ascent

Here is the main physical contract (`Theory`). See [Phys/Transcript.lean](Transcript.lean) for
timeline and output descriptions; [Phys/Proof.lean](Proof.lean) for the result.

* Viscous. Produces a trial including a party ready to play the Purify game.
  Release unlocks estimates through the checkpoint, including pointwise holomorphy
  at the port. Release plus `Reset` unlocks estimates through endpoint. In application,
  further arguments will give release (Purify induction) and then `Reset`
  (graph analysis and registration).
* Euler. Independently produces the trajectory to compare to, on the Deep interval.

Both assertions are uniform over inputs after funding; not a regularity
assertion across trials.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Phys

open Set VortexLayer Purify

/-- Agreement of the design with the data sites (canvas `K`) and the spectator;
compatibility with Purify settings `z` and the geometry; validity of the scan. -/
structure License (d : Rigging) (r : Ripple) (K : Set R3) (z : Setting d.p)
    (Λ : Carriers) (k : ℕ) (D : Design) (s : Scan) : Prop where
  dock : Area.Dock d K
  pitch : z.h = d.h
  legal : LegalPath z
  ripple : r.OK d
  data : D.enabled .data = enabledData d.p d.port K
  spectator : D.enabled .spectator = r.enabled
  sample (f : Target) : D.sample .spectator f = r.sample
  scan : s.OK d.p d.plan Λ k D

/-- Real parameter type of the party. -/
abbrev Param := {u : ℝ // |u| ≤ 1}

/-- Fallback outside the parameter range. -/
def param (u : ℝ) : Param :=
  if h : |u| ≤ 1 then ⟨u, h⟩ else ⟨0, by norm_num⟩

/-- Viscous record and Purify game. -/
structure Trial where
  tape : Tape
  party : Party Param

/-- The game's readiness and conditional estimates on the total fluid.

`loaded` ties the party to the design's requested data. `ghost` connects released
party output (only the active fluid) to the total fields at the port. -/
structure Trial.Good (x : Trial) (d : Rigging) (r : Ripple) (K : Set R3)
    (z : Setting d.p) (k : ℕ) (D : Design) (s : Scan) : Prop where
  ready : x.party.Ready z d.port d.n.booth d.pur K
  loaded (u : Param) (f : R3 → R3) :
    D.sample .data (s.pt u).f = dataSample d.p d.port f →
    Loaded d.p d.port K f (x.party.home z u start)
  ghost : x.party.Released → Ghost d.p d.port (x.tape.dock d) (x.party.out z d.port ∘ param)
  early : x.party.Released → x.tape.Early d s k (r.u d)
  late : x.party.Released → x.tape.Reset d k → x.tape.Late d s k

/-- Physical contract for a fixed budget and target jet order. -/
structure Law (p : TierBudgets) (k : ℕ) : Prop where
  viscous {d r K z Λ D s} :
    d.p = p → d.OK → License d r K z Λ k D s → ∃ x : Trial, x.Good d r K z k D s
  euler {d q s Λ} :
    d.p = p → d.OK → q.Good d k →
    (∀ u : ℝ, |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u)) →
    ∃ f : Rival, f.Good q d s k

/-- Physical theory, for every target order given funding. -/
class Theory : Prop where
  law (k : ℕ) : ∀ᶠ p in funded, Law p k

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
