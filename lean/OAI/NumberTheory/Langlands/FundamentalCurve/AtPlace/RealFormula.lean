module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Chart.MinusSheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchArc

/-!
# The real law
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  {X : Chart P} {Y : Chart Q} {b : LocalArc P Q}

open Langlands.TimeGroup ArithmeticGeometry.Langlands.ArchKernel Langlands.LocalWeil
open scoped ENNReal

private lemma twist (h : Along b X Y) :
    ∃ g, MeasurePreserving g plus plus ∧ b.map ∘ Y.pos = X.pos ∘ g := by
  have e (g : TimeGroup Circle → TimeGroup Circle)
      (hg : ∀ z, b.g.archTwistUnits (polar z) = polar (g z)) :
      b.map ∘ Y.pos = X.pos ∘ g := by
    funext z
    change b.map (Y.ρ (sheet _ z)) = X.ρ (sheet _ (g z))
    rw [h,sheet_apply,map_ofComplex,hg,sheet_apply]
  rcases b.g.archTwist_or b.continuous with he|he
  · exact ⟨id, MeasurePreserving.id _, e _ (fun _ => Units.ext (by simp [he]))⟩
  let g : TimeGroup Circle → TimeGroup Circle := Prod.map id Inv.inv
  have mg : MeasurePreserving g (kappa Circle) (kappa Circle) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_inv _)
  refine ⟨g,preserving_plus mg (fun _ => rfl) (fun _ => .inr rfl),e g (fun z => ?_)⟩
  exact (show _ = star (polar z) from Units.ext (by rw [b.g.coe_archTwistUnits,he]; rfl)).trans
    (Chart.polar_star z)


variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma upper_wave (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2)
    (h : Along b X Y) (hy : Y.Formula) :
    (symmWave P).restrict (range X.pos) = (2:ℝ≥0∞)⁻¹ • plus.map X.pos := by
  have me := b.map_isOpenEmbedding.measurableEmbedding
  have pull : symmWave Q = (2:ℝ≥0∞) • (symmWave P).comap b.map := by
    ext s
    rw [wave_via b rv cw,Measure.smul_apply,me.comap_apply]; rfl
  have ep : (symmWave Q).map b.map = plus.map X.pos := by
    obtain ⟨g,hg,e⟩ := twist h
    rw [← hy,archLaw,ite_eq_right (by omega),Measure.map_map
        (map_continuous Y.ρ).measurable (map_continuous _).measurable]
    change (plus.map Y.pos).map _ = _
    rw [Measure.map_map me.measurable (map_continuous _).measurable,e,
        ← Measure.map_map (map_continuous _).measurable hg.measurable,hg.map_eq]
  have hr : range X.pos = range b.map := Set.ext fun d => by rw [X.range_pos,plus_range b cw]
  rw [hr,← ep,pull, Measure.map_smul _ me.measurable.aemeasurable, me.map_comap,smul_smul,
    ENNReal.inv_mul_cancel (by simp) (by simp),one_smul]

lemma real_formula [SingledKernel K] (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2)
    (h : Along b X Y) (hy : Y.Formula) : X.Formula := by
  rw [Chart.Formula,X.predicted rv,← upper_wave rv cw h hy, ← X.negative rv,
    add_comm, show range X.pos = (range X.neg)ᶜ by rw [X.range_neg rv,compl_compl],
    Measure.restrict_add_restrict_compl X.neg_emb.measurableSet_range]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
