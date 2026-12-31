module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.River
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TFillTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position

/-!
# Map of the sectors

Guarantees on the core-coordinate shell. Through overlaps we require
**equality**, not merely small difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Glide
open scoped ContDiff Matrix.Norms.Elementwise

def Buffer (x : V 4) : Prop :=
  |Hall.radius x - 3| ≤ 0.2601

structure Sleeve (a : Hall ℝ) : Prop where
  tube : 0 < a.tube
  level : Continuous a.level
  floor : Continuous a.floor
  smooth : ContDiff ℝ ∞ a.ann.gCart
  quiet (x) : |Hall.radius x - 3| ≤ 0.37 → |a.level x| ≤ 0.3 * a.tube →
    Coord.ricci a.ann.gCart x = a.lam • a.ann.gCart x
  toric (x) : Ax.ToricAt a.ann.gCart x

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Play]

class LoopMain [MainEnv] : Prop where
  ev : Ev (Sleeve (Play.main 0).hall)

class LoopDisk [DiskEnv] : Prop where
  ev : Ev (∀ i, Sleeve (Play.disk i 0).hall)

/-- Through the overlaps of the board. -/
structure Board.Covers (b : Board) (river : Cloth ℝ) : Prop where
  cover (x) : ∃ l, b.Elected x l
  isOpen (l) : IsOpen {x | b.Elected x l}

  screw (i) : 0 < (b.screw i).a
  invariant (i) (x) :
    let a := b.hall (.disk i)
    a.level ((b.screw i).unwind.map x) = a.level x

  unique {x i j} : Buffer x → b.Elected x (some (.disk i)) →
    b.Elected x (some (.disk j)) → i = j

  edge {x l} : Buffer x → 1e-4 ≤ |(b.hall .main).R x - 0.005| →
    b.Elected x l → l = some .main

  floor {x} : Buffer x → b.Elected x (some .main) → (b.hall .main).floor x ≤ 0.048

  central : (b.hall .main).ann.gCart = b.q
  metric {x} : Buffer x → b.Elected x none → Coord.IsMetricAt ∞ b.q x
  vacuum {x} : Buffer x → b.Elected x none →
    Coord.ricci b.q x = (b.hall .main).lam • b.q x

  overlap {x i} : Buffer x → b.Elected x (some (.disk i)) → b.Elected x none →
    b.q x = (b.screw i).unwind.pull (b.hall (.disk i)).ann.gCart x

  joins {x i} : Buffer x → b.Elected x (some (.disk i)) → b.Elected x (some .main) →
    let a := b.hall .main
    (-0.099) ≤ a.off x ∧ a.off x ≤ 0.048 ∧
    100 * a.tube < a.level x ∧
    river x = (b.screw i).unwind.pull (b.hall (.disk i)).ann.gCart x

variable [Ridge] [Loop] [Table] [MainEnv] [DiskEnv] [Rain.River]

class Kit : Prop where
  ev : Ev (ours.Covers Rain.River.g)
  core {X : KV 4} {x : Hy (V 4)} (h : Reads X x) (i : Center)
    (k : Cart.size ((Belt.base (.disk i)).find X) ≤ 1/4)
    (hr : |AxK.srad X - 3| ≤ 0.04 ∧ |X 3| ≤ 0.04) :
    Ev (∀ t l, ours.Elected (Ax.shiftT t x) l → l = some (.disk i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
