module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# The analytic, computable launch datum

This is the effective Cauchy datum assertion at the end of the launch argument and
for the random exponents application (not yet computation on the ray). See the
manuscript §Special Cauchy data; construction based on Zd4.

* Computability uses the `Eff` representation and is uniform through all spatial
  derivatives; the input spatial point need not itself be computable.
* We obtain separate exact-static-end and computable analytic examples in the rest
  frame, with the **same** positive rational mass; on the analytic datum the error
  on the static tail has Gaussian decay with all derivatives. The explicit
  derivative-order growth estimate means even the tail control can be taken effective:
  the constants bounding its size and the cutoff radius may of course be rounded up.
  As in the manuscript this is an existence theorem, not an algorithm computing
  witnesses (or the constants) given the open set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

structure ComputableData (d : Data) : Prop where
  eff : Eff d
  derivatives : Eff (fun l : List (Fin 3) => pds l d)

def AnalyticExamples (v : Set (ℝ × V 3 × Data)) : Prop :=
  ∃ m : ℚ, 0 < m ∧ ∃ (d e : Data) (R : ℝ),
    ((m : ℝ), 0, d) ∈ v ∧ ((m : ℝ), 0, e) ∈ v ∧ d.StaticEnd m R ∧
    AnalyticOnNhd ℝ e Set.univ ∧ ComputableData e ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : V 3), R ≤ rad x →
      Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ n (e - Data.schwarzschild m) x‖ ≤
        C * (C * n) ^ n

class AnalyticDatumAPI : Prop where
  /-- Given a successful exact-static datum with witness, also find inside the same
  strong open set a computable analytic example. -/
  build {j : ℕ} {v : Set (ℝ × V 3 × Data)} {d : Data} {m R : ℝ}
    (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) (hs : d.StaticEnd m R)
    (hw : Launch.SpliceWitness d) : AnalyticExamples v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
