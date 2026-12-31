module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Locus
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Application
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Limit
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Pull
import OAI.NumberTheory.Langlands.SU2.PoissonFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Haar
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Factor.Lift
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Regular term equals the pushed Poisson density
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

open CompactFactor
open scoped ENNReal
attribute [local instance] Prolong.fieldSetup

variable (B : Factor P.D) (memW : ∀ d, d ∈ S.W ↔ B.q d = 1)
  (proj : ∀ u, B.q (S.s u) = B.σ u)
include memW proj

omit [StabProjection K] in
private lemma joint_q (w : S.W) u : B.q (S.joint (w,u)) = B.σ u := by
  rw [S.joint_apply,map_mul,(memW w).mp w.2,one_mul,proj]

private lemma fiber (m : ℕ) {f : P.D → ℝ≥0∞} (hf : Measurable f) x y (h : B.σ x = B.σ y) :
    ∫⁻ w, f (S.joint (w,x)) ∂degHaar S.W m =
    ∫⁻ w, f (S.joint (w,y)) ∂degHaar S.W m := by
  let a : S.W := ⟨S.s x * (S.s y)⁻¹,(memW _).mpr (by simp [proj,h])⟩
  have ha : deg a = 0 := by
    change deg (P.toWeil (S.s _ * _)) = 0
    simp [S.toWeil_s]
  have eq w : S.joint (w,x) = S.joint (w*a,y) := by
    change _ * S.s x = (_ * (_ * _)) * S.s y
    simp [mul_assoc]
  conv_rhs => rw [← S.haar_right ha m, lintegral_map (by fun_prop) (measurable_mul_const _)]
  simp_rw [eq]

private lemma weighted (m : ℕ) {f : P.D → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, f d ∂S.regular m) =
      ∫⁻ d, ENNReal.ofReal (B.val (m * step v) d) * f d
        ∂(((degHaar S.W m).prod (haarProb SU2)).map S.joint) := by
  have hm := (map_continuous S.joint).measurable
  have me := hf.comp hm
  have md : Measurable (fun d => ENNReal.ofReal (B.val (m * step v) d) * f d) :=
    ((B.measurable (m * step v)).ennreal_ofReal.mul hf)
  have mk : Measurable (fun u => ∫⁻ w, f (S.joint (w,u)) ∂degHaar S.W m) :=
    Measurable.lintegral_prod_left me
  have hr : Real.exp (-(m * Real.log v.q) / 2) ∈ Icc 0 1 := Presentation.param_mem v m
  have := SU2.probability_poissonMeasure hr
  have := B.isCompactLie
  rw [Presentation.regular,regSlice,S.q_eq,
    lintegral_map hf hm, lintegral_prod_symm _ (by exact me.aemeasurable),
    SU2.poissonFiber B.surj hr mk (fiber S B memW proj m hf),
    lintegral_map md hm, lintegral_prod_symm _ (by exact (md.comp hm).aemeasurable)]
  simp_rw [Factor.val,joint_q S B memW proj]
  exact lintegral_congr (fun u => (lintegral_const_mul _ (by fun_prop)).symm)

private lemma slice_density (m : ℕ) {s} (hs : MeasurableSet s) :
    B.dens (m * step v) (s ∩ stepSlice P m) = periodMass v * S.regular m s := by
  rw [B.density_apply (hs.inter (compact_stepSlice P m).measurableSet),
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  change (∫⁻ d, _ ∂((TimeGroup.beta P.D).restrict (stepSlice P m))) = _
  rw [uniform S m, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← lintegral_indicator_one hs,
    weighted S B memW proj m (f := s.indicator 1) (measurable_const.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

private lemma estimates_given (h : B.Law) : S.Estimates := by
  have nn (m : ℕ) : 0 ≤ m * step v := mul_nonneg (by positivity) (step_pos v).le
  constructor
  · intro m s hs off
    rw [Measure.restrict_apply hs, ← slice_density S B memW proj m hs]
    exact h.lower _ (nn m) _ (hs.inter (compact_stepSlice P m).measurableSet)
      inter_subset_right (fun he => off he.1)
  · intro m s hs off
    rw [Measure.restrict_apply hs, ← slice_density S B memW proj m hs]
    refine h.upper _ (nn m) _ (hs.inter (compact_stepSlice P m).measurableSet)
      inter_subset_right ?_
    intro hm d hd e
    simp [(step_pos v).ne'] at hm
    exact off hm hd.1 ((memW _).mpr e)

omit memW proj in
theorem of_factor (h : B.Law) : ∃ S : Presentation P, S.Estimates := by
  obtain ⟨s,proj,comm⟩ := B.lift
  let W : ClosedSubgroup P.D :=
    ⟨B.q.toMonoidHom.ker,isClosed_eq (map_continuous B.q) continuous_const⟩
  have onto d : ∃ w : W, ∃ u, (w : P.D) * s u = d := by
    obtain ⟨u,hu⟩ := B.surj (B.q d)
    refine ⟨⟨d * (s u)⁻¹,?_⟩,u,inv_mul_cancel_right ..⟩
    change B.q _ = 1
    rw [map_mul,map_inv,proj,hu,mul_inv_cancel]
  refine ⟨⟨W,s,fun w => comm _ w.2,onto⟩,?_⟩
  exact estimates_given _ B (fun _ => Iff.rfl) proj h

omit memW proj in
theorem rational_estimates [LocalLaws K] {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) :
    ∃ S : Presentation P, S.Estimates := by
  have hp : 0 < P.pt.rational.period := by
    rw [show P.pt.rational = _ from P.place]
    exact step_pos v
  let := P.pt.setup
  obtain ⟨B,hB⟩ := pull P.inclAbs P.inclAbs_surjective (fun _ => rfl) P.preserving_beta_rat
    (by
      have hm : Measurable P.inclAbs := P.preserving_beta_rat.measurable
      rw [mapOffOne_eq_restrict_map hm.aemeasurable]
      change _ = (P.massD.map _).restrict _
      rw [P.map_massD_rat, P.pt.finite_lam.restrict_eq])
    (exists_factor P.pt hp)
  apply of_factor B
  refine Factor.limit P.finite_massD
    (open_slice (step_pos v) P.stabilizer_period.mem_grid)
    (fun _ hv => ⟨_,fun d hd => ?_,hB⟩)
  have : d = 1 := P.inclAbs_injective ((show P.inclAbs d = 1 from hd).trans (map_one _).symm)
  exact this.symm ▸ mem_of_mem_nhds hv

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
