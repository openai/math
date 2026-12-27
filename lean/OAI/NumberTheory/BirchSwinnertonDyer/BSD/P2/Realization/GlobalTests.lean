module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetsPerform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalAccessor

/-!
# Marker operators and jets on global sections
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open BSD.P3

variable (R : Realization) [R.World] (x : ℝ) (m : ℕ) [NeZero m]
variable (u : Marker.Ori) (t : Qbar)

theorem tay_factors (s : ℝ) :
    R.JetFactors x ((R.ops x).tay u t s)
      {(u.flip.index 0, u.aperture - s)}
      {(u.index t, s)} := by
  rw [ops_eq]; exact GlobalImpl.tay_factors R x u t s

theorem perform_repl_mem (I : NonemptyInterval ℝ) (j : JetIndex)
    (hf : j.1.P.Fit) (hne : u.marker.slot ≠ j.1) (s : ℝ) :
    ∀ y ∈ (R.stage x m).van j s, R.perform x m ((R.ops x).repl u t I) y ∈
      (R.stage x m).van j s := by
  rw [ops_eq]; exact GlobalImpl.repl_fresh R x m u t I j hf hne s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
