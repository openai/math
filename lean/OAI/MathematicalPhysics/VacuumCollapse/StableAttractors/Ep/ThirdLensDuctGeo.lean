module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene

/-!
# Geographic estimates on ducts

Main geography theorem `ductRegions` (DuctGeoAPI): all installed
ducts satisfy these properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Scan Filter Topology

@[expose] section

variable [Epoch]

/-- Outside all bend-event neighborhoods of power radii. -/
def OffBend (x : ℋ (X 4)) : Prop :=
  ∀ w : ℋ Bend, Ev (w ∈ bends) → K.Lo 0 (x - w.pt)

/-- Clearances needed even near bends. -/
structure DuctAway (x : ℋ (X 4)) : Prop where
  low : Ev (g0 =ᶠ[𝓝 x] gStar)
  axis : AxisClear x
  safe : ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Lo 0 δ ∧
    Ev (Metric.closedBall x δ ⊆ Wpunct 58)

/-- Exit timing, working region. Clearances near birth, and on
regular (non-print) ducts away from bends; there the phase and the
whole duct satisfy sharper isotropic symbol caps. -/
structure DuctGeo (p : ℋ Port) (i : ℋ ℤ) : Prop where
  start : Ev ((duct p i).birth = gateTime + mark i)
  stop : ordinary.Dom ((duct p i).stop - mark (i + board.shift p)) 1
  exit : ∃ c : ℝ, 0 < c ∧
    Ev (gateTime + mark (i + board.shift p) + c ≤ (duct p i).stop)
  work {x : ℋ (X 4)} : Duct.Inside (duct p i) x → Ev (x ∈ work 51)
  rim {x : ℋ (X 4)} :
    Duct.Inside (duct p i) x → (¬ K.Lo 0 (x 0 - (duct p i).stop)) →
    Ev (x ∉ Ep.work 49)
  launch {x : ℋ (X 4)} :
    Duct.Inside (duct p i) x → (¬ K.Lo 0 (x 0 - (duct p i).birth)) →
    DuctAway x ∧ Clear x ∧ OffBend x
  regular {x : ℋ (X 4)} :
    Duct.Inside (duct p i) x → Ev (board.Regular p) →
    DuctAway x ∧ (OffBend x → Clear x)
  birth_slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → (¬ K.Lo 0 (q 0 - (duct p i).birth)) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.99 * a) (0.99 * a)
  slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → Ev (board.Regular p) → OffBend ((duct p i).emb q) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.99 * a) (0.99 * a)
  thick_slow {q : ℋ (X 4)} :
    Duct.Here (duct p i) q → Ev (board.IsWire p ∧ board.thick p) →
    OffBend ((duct p i).emb q) →
    Duct.Sound (duct p i) (ER.tensor g0) q (0.81 * a) (0.81 * a)

class DuctRegions : Prop where
  geo {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasOut p) → DuctGeo p i
  /-- Near bends (some radius with inverse subpower), remaining
  duration matched up to sublog error. -/
  adapter : ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Mag 0 δ ∧
    ∀ {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)} {w : ℋ Bend},
      Ev (board.HasOut p) → Duct.Inside (duct p i) x →
      Ev (w ∈ bends) → Ev (dist x w.pt ≤ δ) →
      K.Mag 0 (Real.exp (((duct p i).stop - x 0) - w.remaining))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
