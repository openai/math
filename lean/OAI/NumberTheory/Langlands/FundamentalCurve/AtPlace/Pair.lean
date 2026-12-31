module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Calibrate
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas
public import OAI.NumberTheory.Langlands.PicardLoc
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealFormula
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas.FiniteLaws

/-!
# Pairing finite and infinite presentations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K] [Singles K] [PicardLaws K] [SingledKernel K] [LocalLaws K]
  [GlobalWeilLaws] [WeilLocalization] [HasWeilMap K] [SmallSingles K]

theorem arch_chart {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v) :
    ∃ X : Chart P, X.Formula ∧ X.Calibrated := by
  rcases absDegree_arch v.Comp with rv|cv
  · obtain ⟨E,_,_,ι',w,Q,b,cw,deg⟩ := quadratic_arc P rv
    obtain ⟨Y⟩ := complex_chart Q cw
    obtain ⟨X,h⟩ := real_chart b rv cw deg Y
    exact ⟨X,real_formula rv cw h (complex_formula cw Y),h.calibrated cw⟩
  obtain ⟨X⟩ := complex_chart P cv
  exact ⟨X,complex_formula cv X,complex_calibrated cv X⟩

open scoped Atlas

theorem pair [Ram.ExtensionLaws] [PicardLoc K] (D : FiniteAtlas K) :
    ∃ L : FullLocal K,
      letI := L
      FullLocalLaws K ∧ FullLocalPicard K ∧ FullFiniteContact K ∧ FullArchContact K := by
  let X {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : InfinitePlace F} (P : Prolong K ι v) := (arch_chart P).choose
  let A : Atlas K := {
    finite := D
    infMap := fun P => (X P).ρ
    infBasic := fun P => ⟨(X P).bij,(X P).gal,(X P).time⟩ }
  have : FullLocalMoveArch K := by
    constructor
    intro F _ _ ι E _ _ ι' v P w Q b z
    have h := Chart.Calibrated.moves (arch_chart P).choose_spec.2
      (arch_chart Q).choose_spec.2 b z
    exact (b.coe_map _).symm.trans (congrArg Subtype.val h)
  refine ⟨inferInstance, {}, ?_,inferInstance, ?_⟩
  · constructor
    · intro _ _ _ _ _ P x
      erw [Atlas.locFin_eq,P.picard_apply,P.locClass_apply,(Atlas.chart P).S.toWeil_joint]
      rfl
    · intro _ _ _ _ _ P x
      change pic P ((X P).ρ x) = _
      rw [← (X P).picard,single_target]
  · constructor
    intro _ _ _ _ _ P
    have formula : (X P).Formula := (arch_chart P).choose_spec.1
    rw [← map_symmWave, ← formula, Measure.map_map measurable_subtype_coe
      (map_continuous _).measurable]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
