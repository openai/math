module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.FastImpl

/-!
# Fast tests for epoch systems

`FastImpl`: proof via ribbons, families and their subdivision, shrinking
and removal diagrams.

For removals see `Removal` (`Epoch.removals`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open BSD.P3.Stars

variable {s : Finset ℝ} (e : Epoch) (hs : e.Zone s)

/-- The epoch system satisfies the short-system absolute tests at the
standard horizon in the fast category on each fixed root. -/
theorem fast12 {I : Type} {b : Bgt I} {k : I → Docking}
    (hk : b.Orb k) (q : ℝ → ℝ) :
    Fast12 (e.scheme hs hk q) horizon (fun _ => e.R.b) := by
  exact e.fast12_impl hs hk q

theorem spark_fast12 (k : Docking) (q : ℝ → ℝ) :
    Fast12 (e.spark hs k q) horizon (fun _ => e.R.b) :=
  e.fast12 hs (Bgt.orb_const _ k) q

theorem plasma_fast12 (q : ℝ → ℝ) :
    Fast12 (e.plasma hs q) horizon (fun _ => e.R.b) :=
  e.fast12 hs Bgt.orb_plasma q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
