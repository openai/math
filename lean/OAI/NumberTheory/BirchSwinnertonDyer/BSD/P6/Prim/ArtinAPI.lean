module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin.Artin

/-!
# Quarter-turn inertia (API)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West
variable {p : Primes} {w : FPlace gField}

theorem ray_i_two (hp : p.val ≠ 2) (hw : w.p = evenPrime) :
    ∃ g ∈ w.inertia, ray p g = gIU := by
  exact Artin.ray_i_two hp hw

theorem ray_i_only (hp : p.val ≠ 2) (hw : w.p = evenPrime) (g) (hg : g ∈ w.inertia) :
    ray p g ∈ Subgroup.zpowers gIU := by
  exact Artin.ray_i_only hp hw g hg

theorem ray_i_inert (hp : IsInert p) (hw : w.p = p) :
    ∃ g ∈ w.inertia, ray p g = gIU := by
  exact Artin.ray_i_inert hp hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
