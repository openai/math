module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac

/-!
# Past piece

The past tile for gluing (Za5, Am). In the flat-at-infinity case we use
the past half of the MG itself, attached along the start cut; in other
applications a piece may have a wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set World
open scoped ContDiff Topology

/-- A past piece with the start surface marked on Z. -/
structure Under where
  X : Tab
  K : Set X.N
  σ : V 3 → X.N
  Z : Set (V 3)

namespace Under

variable (u : Under)

def tile : Tile u.X.N := ⟨u.K, u.K, u.X.Region u.K, ∅, u.σ '' u.Z⟩

open Classical in
/-- Workspace cuts expect entire-space labels; clip when necessary. -/
def clip (z : V 3) : V 3 := if z ∈ u.Z then z else 0

structure Ok (Λ : ℝ) (k : ℕ∞ω) : Prop where
  margin : u.X.Margin Λ k u.K
  below : u.X.Below u.K u.σ u.Z
  tile_ok : u.tile.Ok u.X.h
  connected : IsConnected u.tile.P
  noRay : ∀ p, ¬ u.X.h.Ray u.K p
  closed : IsClosed u.Z
  wide : ∀ ⦃z⦄, radClock z ≤ 1 / 2 → u.Z ∈ 𝓝 z

structure Good (d : Data) : Prop where
  all : u.Z = univ
  omega : u.X.Ω = 1
  mg : u.X.h.MG univ u.σ
  data : u.X.h.data u.σ = d
  past : u.K = u.X.h.past univ (range u.σ)

variable {u} {z : V 3} {Λ : ℝ} {k : ℕ∞ω}

theorem clip_eq (hz : z ∈ u.Z) : u.clip z = z := ite_eq_left hz

theorem Ok.mem (h : u.Ok Λ k) (hz : radClock z ≤ 1 / 2) : z ∈ u.Z :=
  mem_of_mem_nhds (h.wide hz)

theorem Ok.clip_mem (h : u.Ok Λ k) (z) : u.clip z ∈ u.Z := by
  unfold clip
  split
  · assumption
  · apply h.mem
    have : radClock 0 ≤ 0 := radClock_nonpos.mpr (rad_zero.trans_le rim_pos.le)
    exact this.trans (by norm_num)

namespace Good

variable {d : Data} (h : u.Good d)
include h

theorem clip_id : u.clip = id := funext fun z => clip_eq (h.all.symm ▸ mem_univ z)

theorem omega_one (x) : u.X.Ω x = 1 := congrFun h.omega x

theorem phys : u.X.g = u.X.h := Tab.g_eq_of_one h.omega_one

theorem dataAt (z) : u.X.DataAt u.σ d z where
  cd := (h.mg.cd.cdAt (by simp)).of_le (by decide)
  omega := Filter.Eventually.of_forall h.omega_one
  space := by rw [h.phys]; exact h.mg.spacelike z
  eq := by rw [h.phys, h.data]

end Good
end Under

class UnderAPI : Prop where
  exists_good {d : Data} (hd : d.SmoothVac) : ∃ u : Under, u.Good d
  ok {u : Under} {d : Data} (h : u.Good d) {k : ℕ∞ω} (hmin : 30 ≤ k) (hmax : k ≤ ∞) : u.Ok 0 k

namespace Under.Good
export UnderAPI (ok)
end Under.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
