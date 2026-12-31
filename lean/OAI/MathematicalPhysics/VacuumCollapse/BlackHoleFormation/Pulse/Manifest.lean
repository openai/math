module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Mode
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTank

/-!
# Family manifests

A manifest combines the compact Tank computation with its cargo.
Its parameters are always (b,y) with steering y.
We ask for two basic conditions: that the family runs, and that
the outgoing front from the cargo propagates successfully.

`Ready` is for the pre-perturbation step; the family is built from
shell experiments on an allowable, ideal cargo. In particular it
comes with smooth compact pulses, affine in b in line mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

structure Manifest where
  cargo : Cargo
  tank : Tank
  c : Param → Chest

namespace Manifest
open SmoothBranching

open Edge

variable (m : Manifest)

def seed : Front := Front.seed m.cargo.edge
def signal (z : Param) : Beam := (m.c z).S

structure Good (k : ℕ) (Z δ : ℝ) (a : V 3) : Prop where
  cargo : m.cargo.Good k
  runs : m.tank.Runs k Z m.cargo.inlet m.c
  rides : m.tank.Rides Z δ a m.seed m.c

/-- A challenge of finite linear readings. They may depend on the
cargo itself and on the schedule of cuts at infinity. No continuity. -/
abbrev Reader (q : ℕ) := Cargo → ℝ → Tilt → Beam →ₗ[ℝ] V q

structure Ready (k : ℕ) (Z δ : ℝ) (a : V 3) (B : Set Cargo)
    (mode : Mode) {q : ℕ} (read : Reader q) : Prop extends m.Good k Z δ a where
  composed : m.cargo.Composed
  mem : m.cargo ∈ B
  early : EqOn m.tank.L level (Iic m.tank.a)
  quiet : ∃ A > m.tank.a, ∀ᶠ z in 𝓝ˢ params, ∀ v, v ≤ A ∨ 0.01 ≤ v →
    ∀ q, q ≠ 0 → m.signal z (v,q) = 0
  money : ∃ f, mode.Slope f ∧ ∀ᶠ z in 𝓝ˢ params, ∀ u : Q, u ≠ 0 →
    (∫ v in m.tank.a..0.01, flux m.tank.L (m.signal z) (v,u)) = f z.1
  same_reading (z : Param) :
    read m.cargo m.tank.a m.tank.L (m.signal z) = read m.cargo m.tank.a m.tank.L (m.signal 0)
  affine : mode = .line → ∀ (b y p),
    m.signal (b,y) p = m.signal (0,y) p + b * (m.signal (1,y) p - m.signal (0,y) p)

end Manifest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
