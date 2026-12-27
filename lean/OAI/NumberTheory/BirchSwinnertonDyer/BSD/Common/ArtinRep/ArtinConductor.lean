module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinTrace

/-!
# Linearity of conductor
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter

namespace BSD.Common.ArtinRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : ArtinRep K)

lemma integrableOn_codim (v : FPlace K) :
    IntegrableOn (A.codim v) (Set.Ioi (-1 : ℝ)) := by exact A.integrableOn_codim' v

lemma eventually_codim :
    ∀ᶠ v : FPlace K in cofinite, ∀ r, A.codim v r = 0 := by exact A.eventually_codim'

lemma eventually_conductorExp :
    ∀ᶠ v : FPlace K in cofinite, A.conductorExp v = 0 := by
  filter_upwards [A.eventually_codim] with v hv
  simp [conductorExp, hv]

lemma hasSum_logConductor :
    HasSum (fun v : FPlace K => Real.log v.q * A.conductorExp v) A.logConductor := by exact A.hasSum_logConductor'

variable {A} {ι : Type} [Fintype ι] {B : ι → ArtinRep K} {c : ι → ℤ}

lemma Combo.conductorExp (h : Combo A B c) (v : FPlace K) :
    A.conductorExp v = ∑ i, (c i : ℝ) * (B i).conductorExp v := by exact h.conductorExp' v

lemma Combo.logConductor (h : Combo A B c) :
    A.logConductor = ∑ i, (c i : ℝ) * (B i).logConductor := by exact h.logConductor'

/-- Two linear characters with the same kernel have the same conductor. -/
lemma logConductor_eq_of_ker_eq {A' : ArtinRep K}
    (h : A.dim = 1) (h' : A'.dim = 1) (he : A.ρ.ker = A'.ρ.ker) :
    A.logConductor = A'.logConductor := by exact logConductor_eq_of_ker_eq' h h' he

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
