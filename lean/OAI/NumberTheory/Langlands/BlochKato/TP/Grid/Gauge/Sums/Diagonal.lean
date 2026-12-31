module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory

/-!
# Diagonal masks
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X} {I J : ℕ → Type}

namespace Gauge

/-- Compatibility with bounded sums on signed batches implies the
corresponding rowwise multiplication property, hence supports masks. -/
theorem Sums.mult {g l : Gauge A} {k} (h : g.Sums l X.s.fullDomain k) :
    g.Mult l (fun n x ↦ |x| ≤ k n) := by
  intro I d hd r hr z w hz he
  classical
  refine h hd hd (fun n j i ↦ if i = j then r n j else 0) ?_ hz ?_
  · filter_upwards [hr] with n hr j
    constructor
    · have := hd.finite n
      let := Fintype.ofFinite (I n)
      simpa [finsum_eq_sum_of_fintype, apply_ite abs] using hr j
    · intro i hi
      by_cases h : i = j
      · rw [h]
      simp [h] at hi
  · filter_upwards [he] with ω he j
    have := hd.finite (X.T.idx ω)
    let := Fintype.ofFinite (I (X.T.idx ω))
    simpa [finsum_eq_sum_of_fintype, ite_smul] using he j

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
