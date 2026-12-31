module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# The duct estimates

Eikonal, caustic-free ray coordinates (Far.1), sharp ray-label
differentiation (ELens.8–9, Beam.3), gate clocks.

The clock in gate zones is a common affine coordinate in the Minkowski
chart; it agrees through first order with cylinder time at the gate.
On printing rays, the clock is cylinder time outside the small starting
zone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Topology Filter

@[expose] section

variable [Epoch]

/-- Duct estimates local to a gate. -/
structure Gated (d : ℋ Duct) (s : ℋ Sill) : Prop where
  visits : Duct.Here d (X.cons s.time 0)
  center : H.Bd (-1) (d.emb (X.cons s.time 0) - s.x)
  near {q : ℋ (X 4)} :
    Duct.Here d q → H.Bd (-0.3) (q 0 - s.time) →
      Ev (d.time =ᶠ[𝓝 (d.emb q)] s.clock) ∧
      Duct.Sound d (ER.tensor g0) q (0.99 * a) (0.99 * a)

/-- Estimates on a duct for output port p and birth epoch i. -/
structure DuctGood (p : ℋ Port) (i : ℋ ℤ) : Prop where
  radius : Ev ((duct p i).radius = ductRadius p)
  clear : Duct.Clear (duct p i) (ER.tensor g0) z z
  regular : Ev (board.Regular p) →
    Duct.Clear (duct p i) (ER.tensor g0) (2 * a) (0.99 * a)
  thick : Ev (board.IsWire p ∧ board.thick p) →
    Duct.Clear (duct p i) (ER.tensor g0) (2 * a) (0.81 * a)
  birth : Ev ((duct p i).birth = (sillAt p.gate i).time)
  launch : Ev ((duct p i).launch =
    (sillAt p.gate i).pose (optic.label p) (optic.chirp p))
  at_birth : Gated (duct p i) (sillAt p.gate i)
  at_dst : Ev (board.IsWire p) →
    Gated (duct p i) (sillAt (board.dst p).gate (i + board.shift p))
  flat {q : ℋ (X 4)} :
    Ev (¬ board.IsWire p) → Duct.Here (duct p i) q →
    K.Lo 0 (q 0 - (duct p i).birth) →
    Ev ((duct p i).time =ᶠ[𝓝 ((duct p i).emb q)] fun x => x 0)
  flat_second {q : ℋ (X 4)} :
    Ev (¬ board.IsWire p) → Duct.Here (duct p i) q →
    K.Lo 0 (q 0 - (duct p i).birth) →
    K.Bd 0 (fderiv ℝ (jac (duct p i).back) ((duct p i).emb q))

class GoodDucts : Prop where
  good {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasOut p) → DuctGood p i

end

namespace DuctGood
open scoped Dominance

variable [Epoch] {p : ℋ Port} {i : ℋ ℤ} (h : DuctGood p i)
include h

lemma radius_range :
    Ev (H.val ^ (-0.985 : ℝ) ≤ (duct p i).radius ∧
      (duct p i).radius ≤ H.val ^ (-0.75 : ℝ)) := /-impl-/ by
  evt [h.radius, H.large 1] with hr hp
  rw [hr, ductRadius]
  split_ifs <;> constructor <;> apply Real.rpow_le_rpow_of_exponent_le hp <;> norm_num

lemma radius_lo : H.Lo (-0.985) (duct p i).radius := /-impl-/ by
  dominance only [h.radius_range.mono And.left]

lemma radius_bd : H.Bd (-0.75) (duct p i).radius := /-impl-/ by
  dominance only [h.radius_range.mono And.right, h.clear.pos]

end DuctGood

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
