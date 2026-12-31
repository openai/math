module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.BridgeTime

/-!
# Filling: shell regions

Sectors of the final core-coordinate shell. This lets us specify
which solution is used where (ADS: private disks, glider annulus).
See `Board.Evaluates` for a corresponding *estimate* on the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace T.Fill
open Ultra Stage Silo Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

/-- Central solution and private coordinate systems from the
stationary preparation. The screw acts from computational to physical.
-/
class Table [Request] [Design] [Forecast] [Block] where
  q : Hy (Cloth ℝ)
  screw : DiskID → Hy (Screw ℝ)

/-- Also collecting information from the compact iterations. -/
structure Board where
  q : Cloth ℝ
  screw : DiskID → Screw ℝ
  hall : Lane → Hall ℝ
  venue : Lane → Cloth ℝ

def ours [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Play] [MainEnv] [DiskEnv]
    [Table] [UIdx] : Board where
  q := Table.q
  screw i := Table.screw i
  hall
  | .main => (Play.main 0).hall
  | .disk i => (Play.disk i 0).hall
  venue l := Vista.venue l

/-- Index for the cover. `none` means central; the other sectors
use the corresponding compact iteration. -/
abbrev Sector := Option Lane

def Outer (x : Fin 4 → ℝ) : Prop :=
  2.74 ≤ Hall.radius x ∧ Hall.radius x ≤ 3.26

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.tube (h : Hall ℝ) : ℝ := h.ann.a * h.ann.quiet

namespace Board
variable (b : Board)

def Inside (l : Lane) (x : Fin 4 → ℝ) : Prop :=
  -0.26 * (b.hall l).tube < (b.hall l).level x

def Outside (l : Lane) (x : Fin 4 → ℝ) : Prop :=
  (b.hall l).level x < -0.24 * (b.hall l).tube

/-- At physical coordinates. The levels are invariant under
the screw for our actual board. -/
def Elected (x : Fin 4 → ℝ) : Sector → Prop
 | some (.disk i) => b.Inside (.disk i) x
 | some .main => (∀ i, b.Outside (.disk i) x) ∧ b.Inside .main x
 | none => (∀ i, b.Outside (.disk i) x) ∧ b.Outside .main x

variable [Request] [Design] [Moment]

def NearVenue (l : Lane) (g : Cloth ℝ) (y : Fin 4 → ℝ) : Prop :=
  ContDiffAt ℝ ∞ g y ∧ jnorm (S 215) (g - b.venue l) y ≤ d ^ S 555

def Matches (g : Cloth ℝ) (x : Fin 4 → ℝ) : Sector → Prop
 | none => g =ᶠ[𝓝 x] b.q
 | some .main => b.NearVenue .main g x
 | some (.disk i) => ∃ k : Cloth ℝ,
    b.NearVenue (.disk i) k ((b.screw i).unwind.map x) ∧
    g =ᶠ[𝓝 x] (b.screw i).unwind.pull k

def Evaluates (g : Cloth ℝ) : Prop :=
  ∀ x, Outer x → ContDiffAt ℝ ∞ g x ∧ ∃ e, b.Elected x e ∧ b.Matches g x e

end Board
end T.Fill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
