module

public import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.Probability.Langlands.ProbabilityDefs
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Difference law

`F.diffLaw G` is the distribution of F minus G (would describe displacement
*from G to F*). For integrable flags, its calls are computed by means of lattice
operations.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Law of a difference, obtained by subtraction on the common grid. -/
def Score.diffLaw (F G : Score L) : Measure ℝ :=
  (F.pairLaw G).map (fun p => p.1 - p.2)

instance (F G : Score L) : IsFiniteMeasure (F.diffLaw G) := by
  unfold Score.diffLaw
  infer_instance

variable [CutOK L]

theorem Grid.Realizes.diffLaw {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {D : Grid Ω L} {F G : Score L} {f g : Ω → ℝ}
    (rf : D.Realizes F f) (rg : D.Realizes G g) :
    F.diffLaw G = D.law.map (fun x => f x - g x) := by
  rw [Score.diffLaw, rf.pairLaw rg, Measure.map_map (by fun_prop) (rf.meas.prodMk rg.meas)]
  rfl

namespace Score

open Probability.Langlands

variable (F G : Score L)

@[simp] theorem diffLaw_real_univ : (F.diffLaw G).real Set.univ = rk (⊤ : L) := by
  rw [diffLaw, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, ← measureReal_def, pairLaw_real_univ]

@[simp] theorem map_neg_diffLaw : (F.diffLaw G).map Neg.neg = G.diffLaw F := by
  rw [(F.realizes_snd G).diffLaw (F.realizes_fst G), law_pairGrid, diffLaw,
    Measure.map_map measurable_neg (by fun_prop)]
  simp only [Function.comp_def, neg_sub]

@[simp] theorem diffLaw_zero : F.diffLaw 0 = F.law := by
  rw [zero_def, F.realizes.diffLaw (F.grid.realizes_constant _)]
  simp

omit [CutOK L] in
theorem d1_eq_diffLaw : F.d1 G = ∫ x, |x| ∂F.diffLaw G := by
  rw [diffLaw, integral_map (by fun_prop) (by fun_prop)]
  rfl

omit [CutOK L] in
theorem d2_sq_eq_diffLaw : F.d2 G ^ 2 = ∫ x, x ^ 2 ∂F.diffLaw G := by
  rw [diffLaw, integral_map (by fun_prop) (by fun_prop), d2_sq_eq_integral]

variable {F G}

theorem integrable_diffLaw (hf : F.L1) (hg : G.L1) : Integrable id (F.diffLaw G) := by
  rw [diffLaw, integrable_map_measure (by fun_prop) (by fun_prop), ← law_pairGrid]
  exact ((F.realizes_fst G).integrable hf).sub ((F.realizes_snd G).integrable hg)

theorem memLp_diffLaw (hf : F.L2) (hg : G.L2) : MemLp id 2 (F.diffLaw G) := by
  rw [diffLaw, memLp_map_measure_iff (by fun_prop) (by fun_prop), ← law_pairGrid]
  exact ((F.realizes_fst G).memLp hf).sub ((F.realizes_snd G).memLp hg)

theorem integral_id_diffLaw (hf : F.L1) (hg : G.L1) :
    (∫ x, x ∂F.diffLaw G) = F.mean - G.mean := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.mean, rg.mean, diffLaw, ← law_pairGrid,
    integral_map (by fun_prop) (by fun_prop), integral_sub (rf.integrable hf) (rg.integrable hg)]

theorem callPayoff_diffLaw (hf : F.L1) (hg : G.L1) (s : ℝ) :
    callPayoff (F.diffLaw G) s =
      (F ⊔ G.addConst s).mean - (G.addConst s).mean := by
  have rf := F.realizes_fst G
  have rg := (F.realizes_snd G).addConst s
  have hi := rg.integrable (hg.addConst s)
  rw [(rf.sup rg).mean, rg.mean,
    ← integral_sub ((rf.sup rg).integrable (hf.sup (hg.addConst s))) hi,
    callPayoff, diffLaw, ← law_pairGrid, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (.of_forall (fun p => ?_))
  change max (p.1 - p.2 - s) 0 = max p.1 (p.2 + s) - (p.2 + s)
  rw [← max_sub_sub_right, sub_self, sub_add_eq_sub_sub]

end OAI.NumberTheory.Langlands.Score
