module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreCutLimit
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Transporting levelwise equality

Pair the layers of two Lovász functionals and propagate the condition
that their sum vanishes a.e.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
open _root_.MeasureTheory Filter Topology

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (D : Degree L) (E : Degree M)

/-- Lovász superadditivity (from general degree theory). -/
def AddLaw : Prop :=
  ∀ ⦃x y : Score L⦄, x.Bounded → y.Bounded → D.lovasz x + D.lovasz y ≤ D.lovasz (x + y)

/-- A nonnegative pair whose positive layers have vanishing sum a.e. -/
structure Twin (x : Score L × Score M) : Prop where
  nn : 0 ≤ x
  left : x.1.Bounded
  right : x.2.Bounded
  ae : ∀ᵐ t, 0 < t → D (x.1.ge t) + E (x.2.ge t) = 0

variable {D E} {x y : Score L × Score M}

lemma twin_of_gt (h : 0 ≤ x) (h₁ : x.1.Bounded) (h₂ : x.2.Bounded)
    (h₃ : ∀ t, 0 < t → D (x.1.gt t) + E (x.2.gt t) = 0) :
    Twin D E x := by
  refine ⟨h, h₁, h₂, ?_⟩
  filter_upwards [x.1.ae_ge_eq_gt, x.2.ae_ge_eq_gt] with t a b c
  rw [a, b]; exact h₃ t c

omit [CutOK L] in
private lemma layer_neg {x : Score L} (h : 0 ≤ x) {t : ℝ} (ht : t ≤ 0) :
    D.layer x t = 0 := by
  have e : x.ge t = ⊤ := top_unique <| by
    change (Score.constant 0) ≤ x at h
    simpa [ht] using h t
  rw [Degree.layer, e, ite_eq_left ht, EReal.sub_self (D.ne_top _) D.top_ne_bot]

omit [CutOK L] [CutOK M] in
lemma Twin.eq (h : Twin D E x) : D.lovasz x.1 + E.lovasz x.2 = 0 := by
  rw [Degree.lovasz, Degree.lovasz, ← eIntegral_add (D.admissible_of_bounded h.left)
    (E.admissible_of_bounded h.right), ← eIntegral_zero (volume : Measure ℝ)]
  refine eIntegral_congr_ae ?_
  filter_upwards [h.ae] with t ht
  rcases le_or_gt t 0 with e | e
  · rw [layer_neg h.nn.1 e, layer_neg h.nn.2 e, add_zero]
  simpa [Degree.layer, e.not_ge] using ht e

private lemma ae_eq {f : ℝ → EReal} (hf : UpperIntegrable f)
    (h : ∀ᵐ t, 0 ≤ f t) (le : eIntegral volume f ≤ 0) :
    ∀ᵐ t, f t = 0 := by
  have e : (∫⁻ t, (-f t).toENNReal) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure ℝ))]
    apply lintegral_congr_ae
    filter_upwards [h] with t ht
    exact EReal.toENNReal_of_nonpos (by simpa)
  rw [eIntegral, e, EReal.coe_ennreal_zero, sub_zero, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero] at le
  filter_upwards [h, (lintegral_eq_zero_iff' hf.1.ereal_toENNReal).mp le] with t ht he
  exact le_antisymm (EReal.toENNReal_eq_zero_iff.mp he) ht

lemma Twin.inf (hx : Twin D E x) (hy : Twin D E y)
    (hs : Twin D E (x ⊔ y)) (ha : Twin D E (x + y))
    (hd : AddLaw D) (he : AddLaw E) (comm : (x ⊔ y) + (x ⊓ y) = x + y) :
    Twin D E (x ⊓ y) := by
  have nn : 0 ≤ x ⊓ y := le_inf hx.nn hy.nn
  have h₁ := hx.left.inf hy.left
  have h₂ := hx.right.inf hy.right
  refine ⟨nn, h₁, h₂, ?_⟩
  have ia := D.admissible_of_bounded h₁
  have ib := E.admissible_of_bounded h₂
  suffices z : ∀ᵐ t, D.layer (x.1 ⊓ y.1) t + E.layer (x.2 ⊓ y.2) t = 0 by
    filter_upwards [z] with t ht h
    simpa [Degree.layer, h.not_ge] using ht
  apply ae_eq (UpperIntegrable.add ia ib)
  · filter_upwards [hx.ae, hy.ae, hs.ae] with t X Y S
    rcases le_or_gt t 0 with h | h
    · exact le_of_eq (by rw [layer_neg (show 0 ≤ x.1 ⊓ y.1 from nn.1) h,
        layer_neg (show 0 ≤ x.2 ⊓ y.2 from nn.2) h, add_zero])
    · have := add_le_add (D.supermod (x.1.ge t) (y.1.ge t)) (E.supermod (x.2.ge t) (y.2.ge t))
      simp only [Prod.fst_sup, Prod.snd_sup, Score.ge_sup] at S
      rw [add_add_add_comm, X h, Y h, add_zero, add_add_add_comm, S h, zero_add] at this
      simpa [Degree.layer, h.not_ge] using this
  · rw [eIntegral_add ia ib]
    have := add_le_add (hd hs.left h₁) (he hs.right h₂)
    rw [add_add_add_comm, hs.eq, zero_add] at this
    rw [← comm] at ha
    exact le_trans this ha.eq.le

lemma Twin.support (hx : Twin D E x) : 0 ≤ D (x.1.gt 0) + E (x.2.gt 0) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  have hu : UpperSemicontinuous (fun z : L × M => D z.1 + E z.2) :=
    (D.usc.comp continuous_fst).add' (E.usc.comp continuous_snd) fun _ =>
      EReal.continuousAt_add (.inl (D.ne_top _)) (.inr (E.ne_top _))
  by_contra! h
  have h' := ((x.1.tendsto_ge_right 0).prodMk_nhds (x.2.tendsto_ge_right 0)).eventually
    (hu (x.1.gt 0, x.2.gt 0) 0 h)
  obtain ⟨b, hb, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
  have e : volume (Set.Ioo (0 : ℝ) b) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hx.ae)
    exact fun t ht hh => (he ht).ne (hh ht.1)
  apply (show 0 < b from hb).not_ge
  simpa [Real.volume_Ioo] using e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
