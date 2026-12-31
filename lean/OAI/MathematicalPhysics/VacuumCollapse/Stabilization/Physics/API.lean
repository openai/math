module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementSound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics

open Stabilization

/-!
# The two physical stations

Reading off the station conclusions once each chamber is in shape.

* Both: strict auxiliary stability, propagation for compatible data, etc.
* E: the reduced metric spectrum through the requested levels.
* E: clearing constraints and relating equations, also for branch variations
  supported away from inflow.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Stabilization.Public Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-- Relation to headline size S. -/
structure Height (θ : Turf) (S : ℝ) (k : ℕ) : Prop where
  large : 10 ^ 12 ≤ S
  low : 0.04 * S ≤ k
  high : S ≤ θ.S

variable (γ : ℕ) (P β : ℝ) (s : Setup) (u : U)

def step : Step G := fun t =>
  Ground.trace t ∘ₗ (East.ret γ P β s u).solve ∘ₗ LinearMap.inl ℝ _ _

def block {d} (R : East.Reader d) : Block G d where
  emb := (East.ret γ P β s u).emb R
  get := (East.ret γ P β s u).get R
  M := (East.ret γ P β s u).action R

def ReducedEq : Prop := ∀ t x, x ∈ East.core → (s.expand 0).F u t x = 0

def Vacuum : Prop := ∀ z, sp z ∈ East.core → weft .e u z = 0

structure Laws (S : ℝ) {d : ℕ} (R : East.Reader d) : Prop where
  station : Station P S (rflip 0.123) DE .e (s.expand 0) u
  propagation : NLPropagates s u
  evolution : (step γ P β s u).Laws DE P (0.01 * S) ((s.expand 0).dF u)
  block : (block γ P β s u R).Laws (step γ P β s u) DE P (0.01 * S) (- (β * P))
  stable : ReturnIndex 0 ((East.ret γ P β s u).action R) →
    (step γ P β s u).Stable DE P (0.01 * S)

class API : Prop where
  west {θ : Turf} {S P : ℝ} {k : ℕ} {s : Setup} {u : U}
      (height : Height θ S k) (valid : θ.Valid) (one : 1 ≤ P)
      (hall : HallI s u k P) (armor : ArmorI θ s u P)
      (solves : ∀ t x, x ∈ ki → s.shrink.F u t x = 0)
      (inside : Inside P 0.133 .i u s.locus) :
    Station P S 0.133 DI .i s.shrink u

  east {θ γ P S k s u β} {d : ℕ} {R : East.Reader d}
      (height : Height θ S k) (frame : East.Frame θ γ P k s u β R) (neg : β < 0)
      (czero : (s.expand 0).C u = 0) (solves : ReducedEq s u)
      (inside : Inside P (rflip 0.123) .e u s.locus) :
    Laws γ P β s u S R

  solve_iff {θ γ P k s u}
      (base : East.Base θ γ P k s u)
      (czero : (s.expand 0).C u = 0) :
    ReducedEq s u ↔ Vacuum u

  clears {θ γ P k s u v}
      (stable : East.Stable θ γ P k s v)
      (czero : (s.expand 0).C u = 0)
      (same : ∀ t, EqOn (v t) (u t) (ballE 0.130))
      (solves : ReducedEq s v) :
    (s.expand 0).C v = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics
