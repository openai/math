module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeBid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DraftPlan

-- internal

/-!
# Planning the lens

ELens.1–5. See `Bid`.
Two operations given a host and bid: the recipe `plan` (including
seed to build tube), and `impress` for the resulting incoming data.
Also operations to make a `bid` from transmission knobs and two inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Ep Ribbon ER

namespace Ep

/-- Planner core using **centered** data. All address dependence
through these arguments (hence good for echo invariance).
Implementation. -/
def planner [Epoch] [Cur] (_h _hi _mast : ℝ) (_key : Ray.Phase 3) (_L : Loom)
    (_b : Bid) : Planner := /-impl-/
  DraftPlan.Context.plan ⟨_h, _hi, _mast, _key, _L, _b⟩

end Ep

@[expose] section

namespace Kit.Lens

variable [Epoch] [Cur] (i : Lens)

/-- Trial leg, including the time shift for this lens. -/
def txLeg (k : TxKnob) : Leg :=
  ((txWire k i.track).leg i.index).shift (mark i.epoch)

/-- Transverse tail label for the ruling through the
bend in the trial design (station data; use sending epoch zero). -/
def txLabel (k : TxKnob) : X 2 :=
  let l := (txWire k i.track).leg i.index
  let z := Ray.dir (X.tail (l.event stationI), l.ruling stationI)
  X.tail (station.wideZoom.sample l.t l.t z (l.t + (album i).s.lo)).1

/-- Make a bid from the trial design; incident pose and gauge lift given. -/
def bid (k : TxKnob) (inc : Ray.Phase 3) (lift : Four ℂ) : Bid :=
  (icon (i.txLeg k) inc, i.txLabel k, lift)

/-- Run the planner for a lens. -/
def plan (L : Loom) (b : Bid) : Planner :=
  let A := rail i
  planner (lensPrice i.track) A.c.hi A.mast A.key (L.center A.c.center) b

/-- Incoming data on the resulting tube, via backwards propagation from
annular prescription; includes gauge part determined using lift. -/
def impress (L : Loom) (b : Bid) : Incoming :=
  let A := rail i
  let P := i.plan L b
  P.ann.incoming A.c.s (A.build L P.seed) b.2.2

end Kit.Lens

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
