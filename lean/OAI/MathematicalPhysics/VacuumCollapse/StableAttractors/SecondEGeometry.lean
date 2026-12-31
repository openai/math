module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEModel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass

/-!
# Background geometry and rates (V B2, E3; Passage, Stock)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace CoreModel

open Cyl

structure GeometryCore (m : CoreModel) (M count r : ℕ) (α : ℝ) : Prop where
  geo : StationGeo M α m.L m.G m.H m.mark
  escape : Passage.Escape count m.G m.H m.mark.ray
  rates : |m.s - (r + 1/2)| < 1/10

/-- Geometry required throughout the station constructions. This
includes horizon trapping and dynamics on both cylinders; it does not
include the extra cone tests used before focused-wave stabilization.
We also include the prescribed rate window. -/
abbrev Geometry (m : CoreModel) (c : Source.Config) : Prop :=
  m.GeometryCore c.M c.count c.r c.α

/-- Extra tests of enhanced geometry, before focused-wave stabilization. -/
abbrev Central (m : CoreModel) : Prop :=
  CenterCones m.G m.H

namespace GeometryCore

variable {m : CoreModel} {M count r : ℕ} {α : ℝ}
variable (h : m.GeometryCore M count r α)
include h

theorem periodic (s : Side) : Periodic (m.g s) m.L := by
  intro x
  funext i
  induction i using Sym2.ind with
  | _ j k => exact congrFun (congrFun (h.geo.periodic s x) j) k

theorem metric : m.Reg (4 * M) := by
  intro s x hx
  rw [CAt, contDiffAt_pi]
  refine Sym2.ind fun i j => ?_
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (h.geo.good.good s x hx).smooth i) j

end GeometryCore

end CoreModel
end

/-- Size assumptions in background theorems.
Via `Ready` see `Second.ReadyAPI`. -/
class Source.Config.EReady (c : StableAttractors.Source.Config) : Prop where
  large : 10000000000 ≤ c.M
  small : c.M ^ 2 < c.N
  late : c.N ^ 2 < c.r

namespace Source.Config
variable (c : Config) [c.EReady]

theorem EReady.alpha_lt : c.α < 1 / (10^9 * c.M) := by
  have lm : (10000000000 : ℝ) ≤ c.M := by exact_mod_cast (EReady.large (c := c))
  have sn : (c.M : ℝ)^2 < c.N := by exact_mod_cast (EReady.small (c := c))
  rw [α, ← one_div]
  apply one_div_lt_one_div_of_lt
  · positivity
  · nlinarith

theorem EReady.M_lt : c.M ^ 2 < c.r :=
  (EReady.small (c := c)).trans ((Nat.le_self_pow (by decide) _).trans_lt EReady.late)

end Source.Config

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
