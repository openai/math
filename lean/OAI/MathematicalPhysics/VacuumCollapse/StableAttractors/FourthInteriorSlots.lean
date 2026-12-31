module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime

/-!
# Frames and slots: interface for the power inversion

See EPacket and the packet modules for the actual mechanisms.
Here are the properties used by the inversion. The most surprising two are
compatibility with modulation (e.g. a negligible change of exponential weight)
and weak anchor bounds that enable deduction of nominal uniqueness at some
large enough rate using in particular the rough reduced estimate.
The anchor estimates below are at **values** (Bd), rather than bands;
the gain on injection more than balances the loss on the frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ep

variable [Epoch]

/-- Time prefix for states. Note the stamps: use `earlyTime` (resp.
`scaleStamp`) to say when a frame value (resp. scale coefficient) counts
as present. Growth still uses epoch marks. -/
def SView.through (d : SView) (t : ℋ ℝ) : SView where
  bulk := d.bulk.through t
  frame := d.frame.stampThrough earlyTime t
  scale := d.scale.stampThrough scaleStamp t

/-- Read later by k epochs. -/
def shiftState {ι : Type} (k : ℤ) (u : State ι) : State ι :=
  (ER.shift (mark k) u.h, fun i => u.F (i + k), fun i => u.M (i + k))

end Ep
end

namespace Fourth.I
open Ep

variable [Epoch]

/-- Reading view: for prefix negligibility it suffices that the input be
negligible there (not on the entire wedge), still under a cap assumption. -/
def listens (γ : ℋ ℝ) : SView :=
  (stateV ((wedgeV 20).restrict nearSlot)).growth γ

/-- Interface for frame jumps. -/
structure FrameSpec (J : ℋ (XState → ℤ → FVec)) : Prop where
  band : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState} {c : ℝ},
    (wedS 20 γ).Band root 2 c u →
    (streamV γ).Bd (c + 0.0001 * b) (J u)

  prefix_tiny : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState},
    (wedS 20 γ).Cap 2 u → ∀ {t : ℋ ℝ}, ((listens γ).through t).Null u →
      ((streamV γ).stampThrough earlyTime t).Tiny (J u)

  add : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u v : ℋ XState},
    (wedS 20 γ).Cap 2 u → (wedS 20 γ).Cap 2 v →
      (streamV γ).Tiny (J (u + v) - (J u + J v))

  modulate : ∀ {γ γ' : ℋ ℝ}, Weight γ → Weight γ' →
    ∀ {m : ℋ (ℝ → ℝ)}, Modulator (γ' - γ) m → ∀ {u : ℋ XState},
      (wedS 20 γ).Cap 2 u →
        (streamV γ').Tiny (J (modState m u) - modStream m (J u))

  shift : ∀ {u : ℋ XState}, (stateV (wedgeV 20)).Cap 2 u → ∀ k : ℋ ℤ,
    (View.all K ℤ).Tiny (fun i => J (shiftState k u) i - J u (i + k))

  /-- Weak anchor estimate for frames evolving with no jumps. -/
  anchor : ∃ A : ℝ, ∀ {γ : ℋ ℝ}, Weight γ → Ev (A ≤ γ) →
    ∀ {u : ℋ XState}, (wedS 20 γ).Cap 2 u →
      ∀ {t : ℋ ℝ}, ((streamV γ).stampThrough earlyTime t).Tiny (J u) →
        ∀ {c : ℝ}, ((wed 20 γ).through t).Bd c u.h →
          ((streamV γ).stampThrough scaleStamp t).Bd c u.M →
            ((streamV γ).stampThrough earlyTime t).Bd (c + 0.1 * Ep.s * Ep.p) u.F

/-- Interface for injection. -/
structure InjectSpec (S : ℋ (XState → ER.TenF)) : Prop where
  slot : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState} {c : ℝ},
    (wedS 20 γ).Band 0 2 c u → Slot γ (c + 0.000001) (S u)

  prefix_tiny : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState},
    (wedS 20 γ).Cap 2 u → ∀ {t : ℋ ℝ}, ((listens γ).through t).Null u →
      ((full 50 γ).through t).Null (S u)

  add : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u v : ℋ XState},
    (wedS 20 γ).Cap 2 u → (wedS 20 γ).Cap 2 v →
      (full 50 γ).Null (S (u + v) - (S u + S v))

  modulate : ∀ {γ γ' : ℋ ℝ}, Weight γ → Weight γ' →
    ∀ {m : ℋ (ℝ → ℝ)}, Modulator (γ' - γ) m → ∀ {u : ℋ XState},
      (wedS 20 γ).Cap 2 u →
        (full 50 γ').Null (S (modState m u) - modField m (S u))

  shift : ∀ {u : ℋ XState}, (stateV (wedgeV 20)).Cap 2 u → ∀ k : ℋ ℤ,
    (workV 50).Null (S (shiftState k u) - ER.shift (mark k) (S u))

  anchor : ∀ {γ : ℋ ℝ}, Weight γ → ∀ {u : ℋ XState},
    (wedS 20 γ).Cap 2 u →
      ∀ {t : ℋ ℝ} {c : ℝ}, ((wedS 20 γ).through t).Bd c u →
        ((full 50 γ).through t).Bd (c - 0.3 * Ep.s * Ep.p) (S u)

end Fourth.I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
