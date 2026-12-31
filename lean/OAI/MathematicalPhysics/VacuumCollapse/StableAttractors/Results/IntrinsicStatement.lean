module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results.GlobalStatements

/-!
# Statement: stable attractors of vacuum collapse (Paper V, Theorem A)

Target `Results.PaperV` at end.
As in that theorem: not just the periodic geometry common across a basin, but
also the measured singular curvature profile, determined even by time-oriented
conformal geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

/-- **Paper V, Theorem A.**

* `J` is the level, `M` an auxiliary horizon regularity parameter as in Local.
* `σ` is the pattern, including model and profile (function and exponent).
* `Collapse` gives (i), (ii). `Intrinsic` gives (iii), for the *same* witnesses.
-/
def PaperV : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ J in atTop,
    ∃ x y : ℝ, 2 < x ∧ x < y ∧
      ∀ O ⊆ Ioo x y, IsOpen O → O.Nonempty →
        ∃ (σ : Pattern) (basin : Set AFData),
          σ.Good M J ∧ σ.record.ν ∈ O ∧
          AFData.Basin J basin ∧
          ∀ d ∈ basin, InMG J space 0 d.data d.Smooth fun S base =>
            ∃ patch es,
              Collapse M J 0 σ S base patch es ∧ S.Intrinsic σ.record es.ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results
