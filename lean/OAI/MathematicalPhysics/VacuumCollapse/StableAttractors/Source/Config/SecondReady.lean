module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config

/-!
# Large configurations

A common hierarchy condition for results that don't require any further
staging. Linear consequences included to help arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config

set_option autoImplicit false
@[expose] public section

class Ready (c : Config) : Prop where
  large : 10^20 ≤ c.M
  count : 10^20 * c.M ≤ c.count
  wide : c.count ^ 100 ≤ c.N
  deep : c.N ^ 100 ≤ c.D
  gap : c.N ^ 100 * c.D ≤ c.r
  late : 10^20 * c.count ≤ c.N
  many : 10^20 * c.N ≤ c.D
  high : 10^20 * c.D ≤ c.r
  odd : Odd c.r

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config
