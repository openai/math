module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.District
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import Mathlib.Algebra.Ring.Periodic

/-!
# Uniform geometry of ideal legs
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

structure Transmit.District.Periodic (D : District) (d : ℝ) : Prop where
  line : Function.Periodic D.line d
  region : Function.Periodic (fun x => x ∈ D.region) (X.cons d 0)
  corridor : Function.Periodic D.corridor (X.cons d 0)
  rulings : Function.Periodic D.rulings (X.cons d 0)

namespace Leg

/-- Epoch translation. -/
def shift (l : Leg) (d : ℝ) : Leg :=
  { l with start := l.start + d, stop := l.stop + d, t := l.t + d }

/-- Short leg inside the open corridors. -/
structure Short (l : Leg) (G : X 4 → Mat 4) (D : Transmit.District) (span : ℝ) :
    Prop extends Ok l G where
  length_lt : l.stop - l.start < span
  region {u θ : ℝ} : l.Stage u θ → Ray.event u (l.pose G u θ) ∈ D.region
  corridor {u θ : ℝ} : l.Stage u θ →
    (l.pose G u θ).2 ∈ D.corridor (Ray.event u (l.pose G u θ))
  ruling : l.ruling G ∈ D.rulings (l.event G)

structure Converges (l : ℋ Leg) (o : Leg) : Prop where
  start : Cv l.start o.start
  stop : Cv l.stop o.stop
  t : Cv l.t o.t
  z : Cv l.z o.z
  F : Cv l.F o.F
  turn : Cv l.turn o.turn
  kick (j : ℕ) : Cv (l.kick j) (o.kick j)

/-- Leg data difference estimate in tuning (same times). -/
structure Stable (l o : ℋ Leg) (d : ℋ ℝ) : Prop where
  start : Ev (l.start = o.start)
  stop : Ev (l.stop = o.stop)
  t : Ev (l.t = o.t)
  z : ordinary.Dom (l.z - o.z) d
  F : ordinary.Dom (l.F - o.F) d
  turn : ordinary.Dom (l.turn - o.turn) d
  kick (j : ℕ) : ordinary.Dom (l.kick j - o.kick j) d

end Leg

def Wire.shift (w : Wire) (d : ℝ) : Wire :=
  ⟨w.n, fun i => (w.leg i).shift d⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
