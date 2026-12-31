module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open Stabilization

/-!
# Spectral stations

Common package for spectral slicing, deformation, splitting and endgame.
We use no allocator here. Damping, frequency control and auxiliary armor
are the "background" hypotheses; a spectral cut and frame coordinates are
the extra finite-dimensional structure.

Also included is a lighter version for the shrinking chamber, where
we need spectral control at different rates, and don't keep track
of a frame.

No physical/gauge equations are required in these definitions; they and any
paired chamber data are imposed separately.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground (Ten ℝ)

open Stabilization.Branching.Ha.Reactor

/-! ## Expanding side -/

namespace East

/-- Phase reader. -/
abbrev Reader (d : ℕ) := Phase G →ₗ[ℝ] V d

/-- Chamber. -/
abbrev core := ke 0.196
abbrev shop := shopE 0.196

def cell (s : Setup) (u : U) : Cell :=
  ⟨shop, s.expand 0, u⟩

/-- Metric return. -/
def ret (γ : ℕ) (P β : ℝ) (s : Setup) (u : U) : Return SymIx :=
  ⟨machine γ (cell s u), shop, P, β⟩

/-- Auxiliary return at armor rate. -/
def aux (γ : ℕ) (P : ℝ) (s : Setup) (u : U) (a : Aux) : Return Ix :=
  ⟨(s.expand 0).auxMach γ a u, shop, P, -4⟩

structure Base (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop where
  valid : θ.Valid
  low : 600000 ≤ k
  high : 10 * k ≤ 8 * θ.S
  one : 1 ≤ P
  no_alloc : s.na = 0
  hall : HallE s 0 0.196 u k P
  ready : Ready γ univ u
  damped : (s.expand 0).Damped P u core
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) core

structure Stable (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop
    extends Base θ γ P k s u where
  armored : (s.expand 0).Armored u core shop

structure Frame (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U)
    (β : ℝ) {d : ℕ} (R : Reader d) : Prop extends Stable θ γ P k s u where
  rate : -0.1 ≤ β
  gap : (ret γ P β s u).gap
  reads : (ret γ P β s u).Reads R

end East

/-! ## Shrinking side -/

namespace West

/-- Phase reader. -/
abbrev Reader (d : ℕ) := Phase G →ₗ[ℝ] V d

/-- Chamber. -/
abbrev core := ki
abbrev shop := shopI

def cell (s : Setup) (u : U) : Cell :=
  ⟨shop, s.shrink, u⟩

/-- Metric return. -/
def ret (γ : ℕ) (P β : ℝ) (s : Setup) (u : U) : Return SymIx :=
  ⟨machine γ (cell s u), shop, P, β⟩

/-- Auxiliary return at armor rate. -/
def aux (γ : ℕ) (P : ℝ) (s : Setup) (u : U) (a : Aux) : Return Ix :=
  ⟨s.shrink.auxMach γ a u, shop, P, -4⟩

structure Base (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop where
  valid : θ.Valid
  low : 600000 ≤ k
  one : 1 ≤ P
  hall : HallI s u k P
  ready : Ready γ core u
  damped : s.shrink.Damped P u core
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) core

structure Stable (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop
    extends Base θ γ P k s u where
  armored : s.shrink.Armored u core shop

end West

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
