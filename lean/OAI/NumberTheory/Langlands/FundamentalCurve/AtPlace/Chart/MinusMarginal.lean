module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Chart.SheetModel
import OAI.NumberTheory.Langlands.LocalWeil.ClassPolar

/-!
# Negative sheet marginal via local kernel
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.NumberField _root_.MeasureTheory GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}

open TimeGroup ArithmeticGeometry.Langlands.ArchKernel LocalWeil
open scoped ENNReal

namespace Chart

open Langlands

variable (X : Chart P)

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma minus_marginal [SingledKernel K] (rv : absDegree v.Comp = 1) :
    ((symmWave P).comap X.neg).map Prod.fst =
      ((2:ℝ≥0∞)⁻¹ • minus).map Prod.fst := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, X.neg_emb.comap_apply,
      Measure.map_apply measurable_fst hs]
  let B := {a : v.Compˣ | a ≠ localScale _ (localTime _ a) ∧ localTime _ a ∈ s}
  have mb : MeasurableSet B :=
    (measurableSet_eq_fun measurable_id' (by fun_prop)).compl.inter
      (hs.preimage (map_continuous _).measurable)
  have ho : 1 ∉ B := fun h => h.1 (by simp)
  let T := target P ⁻¹' B
  have mt : MeasurableSet T := mb.preimage (map_continuous _).measurable
  have ep (z) : X.pos z ∉ T := by
    change target P (X.ρ (sheet _ z)) ∉ B
    rw [X.picard,classArith_sheet_real rv]
    exact fun h => h.1 (by rw [localTime_localScale])
  have en (z) : X.neg z ∈ T ↔ z.1 ∈ s := by
    change target P (X.ρ (sheetJ _ z)) ∈ B ↔ _
    rw [X.picard,classArith_sheetJ rv]
    have ne : -localScale v.Comp z.1 ≠ localScale v.Comp z.1 :=
      fun h => neg_ne_self.mpr (Units.ne_zero _) (congrArg Units.val h)
    simp [B,localTime_neg_unit,localTime_localScale,ne]

  have img : X.neg '' (Prod.fst ⁻¹' s) = T := by
    ext d
    refine ⟨by rintro ⟨z,hz,rfl⟩; exact (en z).mpr hz, fun hd => ?_⟩
    rcases X.cases_d d with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact (ep z hd).elim
    · exact ⟨z,(en z).mp hd,rfl⟩
  have pred : localKernel v.Comp B = (archLaw v.Comp).map X.ρ T := by
    unfold T
    rw [← Measure.map_apply (map_continuous _).measurable mb,
      Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
      show _ ∘ _ = _ from funext X.picard, map_archLaw]
  rw [img, SingledKernel.off_one P B mb ho,pred,X.predicted rv,Measure.add_apply,
      Measure.smul_apply,Measure.map_apply (map_continuous _).measurable mt,
      show X.pos ⁻¹' T = ∅ from eq_empty_iff_forall_notMem.mpr ep,
      measure_empty,smul_zero,zero_add,Measure.smul_apply,Measure.smul_apply,X.neg_emb.map_apply,
      show X.neg ⁻¹' T = Prod.fst ⁻¹' s from Set.ext en]

end Chart

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
