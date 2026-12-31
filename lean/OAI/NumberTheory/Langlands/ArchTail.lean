module

public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.ArchNoZero
public import OAI.NumberTheory.Langlands.Proper
import OAI.NumberTheory.Langlands.UnlambdaLemmas
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.LocalWeil.WeilFacts

/-!
# Archimedean tail and origin
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup _root_.NumberField
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [FullLocal K] [FullLocalBasic K] [FullArchContact K]

namespace Prolong

open Langlands

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

theorem unlambda_arch_tail {δ : ℝ} (h : 0 < δ) (h' : δ ≤ 1) :
    unlambda P.fieldContact {z | δ < |z.1.toAdd|} ≤ ENNReal.ofReal (8 * Real.log (2 / δ)) := by
  rw [FullArchContact.formula P, P.locInf_isClosedEmbedding.measurableEmbedding.map_apply,
    Set.preimage_ofPred_eq]
  simp only [P.time_locInf]
  exact LocalWeil.archLaw_tail _ h h'

theorem arch_zero :
    P.fieldContact {z | z.1 = 1} = 0 := by
  rw [← unlambda_time_zero (hs := measurableSet_eq_fun measurable_fst measurable_const)
      (hz := fun _ h => h), FullArchContact.formula P,
      P.locInf_isClosedEmbedding.measurableEmbedding.map_apply, Set.preimage_ofPred_eq]
  simp only [P.time_locInf]
  have := LocalWeil.ac_clock_archLaw v.Comp (measure_singleton (0 : ℝ))
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at this
  exact this

end Prolong


theorem archNoZero_of_formula : ArchNoZero K where
  eq_zero x {v} h := by
    obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) v x h
    have hz := P.arch_zero
    rw [P.fieldContact_eq, Measure.smul_apply,
      (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding.comap_apply, nsmul_eq_mul] at hz
    have h' := (mul_eq_zero.mp hz).resolve_left
      (by exact_mod_cast (absDegree_pos _).ne')
    change P.pt.contact ((ZF.subtype _ _) '' ((ZF.subtype K (.id ℚ)) ⁻¹' {z | z.1 = 1})) = _ at h'
    rwa [Set.image_preimage_eq _ (ZF.subtype_surjective _ _)] at h'

end OAI.NumberTheory.Langlands
