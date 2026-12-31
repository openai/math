module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Met
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.MeasureTheory.FiniteMeasure.Product
import OAI.Probability.Langlands.QuantileLimit

/-!
# Convolution persists

On each fixed generic object with fixed list of tilts, view the
law as a finite measure as a function of the form. This function
is continuous: indeed call values are Lipschitz, by uniform
bounds on the profit function from pole estimates. Thus
convolution persists by density of old forms.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion

open Probability.Langlands

open scoped Ac _root_.Topology
open _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory

variable {R : Arith} [R.Coherent] {X Y : R.G}

section
variable (fs : List (Score (Sb X)))

private theorem profit_bound (t : ℝ) {L M : Form X} (h : edist L M < ⊤) :
    (L.rep.tilt fs).profit t - (M.rep.tilt fs).profit t ≤ (edist L M).toReal := by
  rw [sub_le_iff_le_add']
  refine Degree.profit_le _ fun p => ?_
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add ((M.rep.tilt fs).net_le_profit t p) le_rfl)
  unfold Degree.net Bundle.tilt
  simp only [Degree.add_apply, sub_eq_add_neg]
  rw [add_right_comm _ _ (↑(edist L M).toReal : EReal),
    add_right_comm (M.rep.degree p) _ (↑(edist L M).toReal : EReal)]
  exact add_le_add (add_le_add (Form.d_le_add_edist h p) le_rfl) le_rfl

private theorem pay_lip (t : ℝ) :
    LipschitzWith 1 (fun L : Form X => callPayoff (L.rep.tilt fs).hn.law t) := by
  intro L M
  rw [ENNReal.coe_one, one_mul]
  rcases lt_or_eq_of_le (le_top (a := edist L M)) with h|h
  swap; · simp [h]
  simp only [← Degree.profit_eq_callPayoff]
  rw [← ENNReal.ofReal_toReal h.ne, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨profit_bound fs t h, by rw [edist_comm] at h ⊢; exact profit_bound fs t h⟩

private def fm (L : Form X) : FiniteMeasure ℝ :=
  ⟨(L.rep.tilt fs).hn.law, inferInstance⟩

private theorem continuous_fm : Continuous (fm fs) := by
  rw [continuous_iff_continuousAt]
  intro L
  refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun f => ?_
  change Filter.Tendsto (fun M : Form X => ∫ x, f x ∂(M.rep.tilt fs).hn.law)
    (𝓝 L) (𝓝 (∫ x, f x ∂(L.rep.tilt fs).hn.law))
  refine tendsto_integral_of_call_growth (fun _ => Degree.hn_l1 _) (Degree.hn_l1 _) ?_
    (fun _ => (pay_lip fs _).continuous.tendsto L) f.continuous
    (g := fun _ => 0) continuous_const (C := ‖f‖) ?_
    (fun _ => integrable_zero _ _ _) (integrable_zero _ _ _) ?_
  · simp only [Score.law_real_univ]; exact tendsto_const_nhds
  · simpa using f.norm_coe_le_norm
  · simp
end

private lemma fm_law (A : R.Bundle) (fs : List (Score A.Cut)) :
    (fm fs A.form : Measure ℝ) = (A.tilt fs).hn.law := by
  have e : A.form.rep.degree = A.degree := by ext; exact A.d_form _
  change (A.form.rep.tilt fs).hn.law = _
  unfold Bundle.tilt
  rw [e]

private lemma fm_product (fs : List (Score (Sb X))) (gs : List (Score (Sb Y))) :
    Continuous (fun z : Form X × Form Y =>
      ((fm fs z.1).prod (fm gs z.2)).map (fun t => t.1 + t.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (FiniteMeasure.tendsto_prod
      (((continuous_fm fs).comp continuous_fst).tendsto z)
      (((continuous_fm gs).comp continuous_snd).tendsto z)) (by fun_prop)

private lemma fm_tensor (hs : List (Score (Sb (X ⊗ₒ Y)))) (L : Form X) (M : Form Y) :
    (fm hs (L.tensor M) : Measure ℝ) = ((L.rep.tensor M.rep).tilt hs).hn.law := by
  rw [← fm_law, ← Bundle.tensor_form, L.form_rep, M.form_rep]

variable {Q : R.FormCompletion} [Q.S.Coherent]

private lemma fm_old (h : Q.Valid) (fs : List (Score (Sb X))) (L : Form X) :
    fm (R := Q.S) (X := X) fs (Q.form L) = fm fs L := by
  have e : (Q.form L).rep.degree = L.rep.degree := by ext; exact h.old_degree _ _
  apply Subtype.ext
  change ((Q.form L).rep.tilt fs).hn.law = (L.rep.tilt fs).hn.law
  unfold Bundle.tilt
  rw [e]

private lemma pass_law (h : Q.Valid) (A B : Q.S.Bundle)
    (fs : List (Score A.Cut)) (gs : List (Score B.Cut))
    (hs : List (Score (A.tensor B).Cut))
    (old : ∀ (L : Form (R := R) A.gen) (M : Form (R := R) B.gen),
      ((L.rep.tensor M.rep).tilt hs).hn.law =
        (L.rep.tilt fs).hn.law ∗ (M.rep.tilt gs).hn.law) :
    ((A.tensor B).tilt hs).hn.law = (A.tilt fs).hn.law ∗ (B.tilt gs).hn.law := by
  rw [← fm_law, ← fm_law, ← fm_law, ← Bundle.tensor_form]
  suffices e : (fun z : Form A.gen × Form B.gen => fm hs (z.1.tensor z.2)) =
      fun z => ((fm fs z.1).prod (fm gs z.2)).map (fun t => t.1 + t.2) from
    congrArg Subtype.val (congrFun e (A.form, B.form))
  refine ((h.dense A.gen).prodMap (h.dense B.gen)).equalizer
    ((continuous_fm hs).comp Form.uniformContinuous_tensor.continuous)
    (fm_product fs gs) ?_
  funext ⟨L,M⟩
  simp only [Function.comp_apply, Prod.map_apply]
  rw [← Q.form_tensor, fm_old h, fm_old h, fm_old h]
  apply Subtype.ext
  exact (fm_tensor _ L M).trans (old L M)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion

open scoped Ac

variable {R : Arith} {Q : R.FormCompletion}

private lemma lists [R.Coherent] [Q.S.Coherent]
    {X Y : Q.S.G} {fs : List (Score (Sb X))} {gs : List (Score (Sb Y))}
    {hs : List (Score (Sb (X ⊗ₒ Y)))}
    (h : TensorList fs gs hs) :
    TensorList (R := R) (P := X) (Q := Y) fs gs hs := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e ih

public theorem persistence [FormTorsionCompleteAPI] : CompletionPersistenceAPI where
  coherent h _ := h.pass_coherent
  trimmed _ _ := Valid.pass_trimmed
  isDense h _ := h.pass_dense
  compatible h _ := by
    let := h.pass_coherent
    refine Compatible.of_convolution fun A B => ?_
    simpa only [Bundle.tilt_nil] using
      pass_law h A B [] [] [] (fun L M => by
        simp only [Bundle.tilt_nil]; exact Compatible.convolution ..)
  ambient h _ := by
    let := h.pass_coherent
    let := h.torsion_complete
    refine Ambient.of_tiltConvolution fun A B fs gs hs hab hf hg => ?_
    exact pass_law h A B fs gs hs (fun L M => Ambient.tiltConvolution L.rep M.rep
      (lists hab) hf hg)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion
