module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Image
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery.Estimates
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewShort
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens

/-!
# Echoes in the two apertures

Charges on spots for §§11–13 of V. In particular, the last two
fields of `Equipped` price both *harmonic remainder differences*
on one edge, to telescope up and down the panel.

`Bond`: two endpoint spots admit the triple comparison. Its
normalization `σ` is common across the edge. `s` is the first
tip, `t` the base; as with other recovery comparisons, we move
from `x` to `y` on the scale of `d x`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField ReturningProfiles

/-- Probe with some savings (notably for frame motion) on the first prong. -/
structure Sec.Fine [Scale] [Params] (P : Sec) (i : ℕ) (σ L : ℝ) : Prop
    extends P.Short σ L where
  tight : P.cost .fst ≤ σ / high 951.2 i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo

open Analysis.AsymptoticField ReturningProfiles StableCascade.PhysicalCascade.Lens
  StableCascade.Calendar StableCascade.PhysicalRecovery Set Recovery
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar]

/-- Incoming error, evaluated in child coordinates (`s` parent). -/
def incoming (i : ℕ) (s u : Spot) : Flow :=
  u.reg i - s.forward i

/-- Outgoing error, evaluated in parent coordinates (`s` parent). -/
def outgoing (i a : ℕ) (s u : Spot) : Flow :=
  s.sing i (a + 1) - s.arm.symm.pull (u.body + u.sing i a)

variable [Almanac] [Cinema]

/-- A paid and priced fork at this spot. -/
structure Exposed (i a j : ℕ) (P : Sec) (s : Fork → Spot) : Prop
    extends P.Image i a j s where
  seen (b) : Seen i a j (s b)

/-- Two spots, with secant extension through the entire chord range. -/
structure Bond (i a j : ℕ) (σ : ℝ) (s t : Spot) : Prop where
  pos : 0 < σ
  le : σ ≤ 1
  extend {L} : L ∈ Icc σ 1 → ∃ (P : Sec) (r : Fork → Spot),
    P.Fine i σ L ∧ r (.tip .fst) = s ∧ r .base = t ∧ Exposed i a j P r

class Equipped (i : ℕ) : Prop where
  /- The two reader messages and the inner velocity. -/
  inward {a j P r} : Positive i j → 0 < a → Exposed i a j P r →
    P.Bill (high 949.1 i) (fun b => PhysicalCascade.inward i
      ({ (r b).arm with u := (r b).flash }.vel ((r b).reg i + (r b).body)))
  outward {a j P r} : Positive i j → Exposed i a j P r →
    P.Bill (high 949.1 i) (fun b => PhysicalCascade.outward i ((r b).body + (r b).sing i a))
  inner {a j P r} : Positive i j → Exposed i a j P r →
    P.Jets (m + 2) (m + 1) m (high 949.1 i) (high 949.1 i)
      (fun b => (r b).inner i a) (cabin i)

  /- The two endpoints only: size and leakage. -/
  body_diff {a j σ s t} : Bond i a j σ s t →
    ∀ {x y}, ‖x - y‖ ≤ σ / high 950.8 i * d x →
    Price σ (s.body x) (t.body y) (high 951.16 i / d x ^ 2)
  leak {a j σ s t} : Bond i a j σ s t → 0 < a →
    ∀ {x y}, 0.009 ≤ E i (time i a j) x →
    ‖x - y‖ ≤ σ / high 950.8 i * d x →
    Price σ (s.q x) (t.q y) (1 / high 963 i)
  reg_diff {a j σ s t} : Positive i j → Bond i a j σ s t →
    ∀ {x y}, x ∈ cabin i →
    ‖x - y‖ ≤ σ / high 950.8 i * d x →
    Price σ (s.reg i x) (t.reg i y) (high 953 i)

  /- At an edge. See also the corresponding individual tests in
  IV (`Site.Adjacent`). -/
  incoming_diff {a j σ s t u v} : Positive i j →
    Bond i (a + 1) j σ s t →
    Joined i a j s u → Joined i a j t v →
    ∀ {x y}, x ∈ cabin i →
    ‖x - y‖ ≤ σ / high 950.8 i * d x →
    Price σ (incoming i s u x) (incoming i t v y) (1 / high 957.9 i)
  outgoing_diff {a j σ s t u v} : Positive i j →
    Bond i (a + 1) j σ s t → Bond i a j σ u v →
    Joined i a j s u → Joined i a j t v →
    ∀ {x y}, x ∈ outside i (a + 1) j →
    ‖x - y‖ ≤ σ / high 950.8 i * d x →
    Price σ (outgoing i a s u x) (outgoing i a t v y) (1 / high 957.9 i / d x)

class Licensed : Prop where
  good : Ev i, Equipped i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo

/-! ## Immediate kinematic bounds -/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo.Bond

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [w : Params] [Calendar] [Cinema]
variable {i a j : ℕ} {s t : Spot} {σ : ℝ} (h : Bond i a j σ s t)
variable [Separated w]
include h

theorem arm_locks [Funded i] : Locks s.arm t.arm (σ / high 951.1 i) := by
  obtain ⟨P, r, hs, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
  have hl := (r (.tip .fst)).arm.pos
  have hi := e.arm.linv (.tip .fst)
  constructor
  · refine le_trans (e.arm.l.bill.diff .fst) ?_
    bank [P.cost_pos .fst, hs.tight, hs.pos, hl, hi]
  · refine (e.arm.R.diff .fst).trans ?_
    bank [P.cost_pos .fst, hs.tight, hs.pos]
  · refine (e.arm.c.bill.diff .fst).trans ?_
    bank [P.cost_pos .fst, hs.tight, hs.pos, hl, hi]
  · refine (e.arm.u.bill.diff .fst).trans ?_
    bank [P.cost_pos .fst, hs.tight, hs.pos, hl, e.arm.l_le (.tip .fst)]

theorem duration_diff [Almanac] [Markers] [Snapshots i] [Funded i] :
    |s.duration - t.duration| ≤ σ / high 951.1 i * s.duration := by
  obtain ⟨P, r, hs, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
  have h := Snapshots.armed (e.seen (.tip .fst))
  refine le_trans (e.duration.diff .fst) ?_
  bank [P.cost_pos .fst, hs.tight, hs.pos, delta_nonneg i a j,
    (duration_cost h.duration_price (by bank [])).1]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo.Bond
