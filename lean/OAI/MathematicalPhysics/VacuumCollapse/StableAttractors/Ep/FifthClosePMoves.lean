module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseQMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSensePack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

/-!
# Wave contract: P contribution and delivery

We need a P contribution to produce the target forcing inside.
Samples from Q, together with a frame estimate, determine the
command for the P drive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Fifth ER
@[expose] section
variable [Epoch]

local notation "Ω" => (workV 20)

/-- Programmable sender contribution and its wave. -/
structure PModule where
  album : Album
  wave : TenF → LowDrive → TenF
  act : Spout → (Sense.Pack × FVec →L[ℝ] ℂ)

/-- Frame and frame estimate validity for a delivery. -/
structure Delivery (h : ℋ TenF) (F est : ℋ (ℤ → FVec)) : Prop where
  clean : Clean (K.val ^ (uBudget - 0.061) • h)
  frame (i : ℋ ℤ) : K.Bd (-uBudget + 0.061) (F i)
  est (i : ℋ ℤ) : K.Bd (-uBudget - 0.09) (est i - (F i - rFrame h i))

/-- A low drive carrying commands given samples and a frame estimate.
The estimate is indexed by early epoch i. -/
structure Carries (act : ℋ (Spout → (Sense.Pack × FVec →L[ℝ] ℂ)))
    (h : ℋ TenF) (est : ℋ (ℤ → FVec)) (d : ℋ LowDrive) : Prop where
  good : LowDrive.Good (uBudget - 10^7) d
  close (i : ℋ ℤ) (j : ℋ Spout) (_ : Ev (j ∈ drives)) :
    K.Pays (uBudget + 10^4)
      (d j (i + 3*B) -
        act j (samplePair (sampleQ h) i, est i) • busTpl (.inr j))

/-- Required accuracy combines errors at packet price with
errors simply tiny (tested inside work20). -/
def DeliveryAccuracy (f : ℋ TenF) : Prop :=
  ∃ s : ℋ TenF, Slot 0 (-uBudget - 0.04) s ∧
    (Ω).Low root (-(5*theta)) (f - s)

def deliveryTarget [Cur] (h : TenF) (F : ℤ → FVec) : TenF :=
  law.F gStar + inject h F (scaleCoeff h)

/-- P album contribution. Delivery only required on inputs
with a clean variation and idealized commands. -/
structure PMoves (P : ℋ PModule) : Prop where
  album : Album.Valid P.album
  tint : Ev (∀ s ∈ P.album, s.tint ≠ .Q)
  bound (j : ℋ Spout) : K.Bd 1e5 (P.act j)
  valid : Ev (∀ j ∉ drives, P.act j = 0)
  regular : Regular (waveArgs.prod (LowDrive.range b)) payloadRange
    (fun p => P.wave p.1 p.2)
  bus {h : ℋ TenF} {d : ℋ LowDrive} :
    waveArgs.good h → LowDrive.Good b d →
    (waveLocus busView).Null (P.wave h d)
  delivers {h : ℋ TenF} {d : ℋ LowDrive} {F est : ℋ (ℤ → FVec)} :
    Delivery h F est → Carries P.act h est d →
    DeliveryAccuracy
      (-shortfall P.album (lowLF h, d) (P.wave h d) - deliveryTarget h F)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
