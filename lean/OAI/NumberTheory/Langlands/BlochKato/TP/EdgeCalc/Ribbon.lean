module

public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle

/-!
# Mass estimates on support bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open MeasureTheory.Langlands Langlands

open scoped NNReal


open Langlands.TimeGroup Real _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Ribbon (A : ℝ) (F : Profile K) : Prop :=
  ∀ x, 0 < F x → exp |x.1.toAdd| ≤ A

variable {F G : Profile K} {A : ℝ}

lemma Ribbon.mass (h : Ribbon A F) (ha : 0 ≤ A) {H} (hb : ∀ x, F x ≤ H) :
    F.mass ≤ 2*A*H := by
  have hn : 0 ≤ H := (F.nonneg 1).trans (hb 1)
  let s := (Multiplicative.toAdd ∘ Prod.fst : TimeGroup K → ℝ) ⁻¹' Set.Icc (-A) A
  have hs : MeasurableSet s := continuous_fst.toAdd.measurable measurableSet_Icc
  have e : kappa K s = ENNReal.ofReal (2*A) := by
    change (volume.prod (haarProb K))
      (Prod.fst ⁻¹' (Multiplicative.toAdd ⁻¹' Set.Icc (-A) A)) = _
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one,
      preserving_toAdd.measure_preimage measurableSet_Icc.nullMeasurableSet, volume_Icc]
    ring_nf
  have lt : kappa K s ≠ ⊤ := e.symm ▸ ENNReal.ofReal_ne_top
  apply le_trans (integral_mono F.integrable
    (integrable_indicator_iff hs |>.mpr (integrableOn_const (C := H) lt)) ?_)
  · rw [integral_indicator hs, setIntegral_const, measureReal_def, e,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro x
    obtain hx|hx := (F.nonneg x).eq_or_lt
    · rw [← hx]
      exact Set.indicator_nonneg (fun _ _ ↦ hn) x
    · have hx' : x ∈ s := abs_le.mp
        (show |x.1.toAdd| ≤ A by linarith [add_one_le_exp |x.1.toAdd|, h x hx])
      rw [Set.indicator_of_mem hx']
      exact hb x

lemma Ribbon.weight (h : Ribbon A G) (hfg : F ≤ G) {t : ℝ} (ht : |t| ≤ 1) :
    (G.weight t).mass - (F.weight t).mass ≤ A * (G.mass - F.mass) := by
  unfold Profile.mass
  rw [← integral_sub (Profile.integrable _) (Profile.integrable _),
    ← integral_sub G.integrable F.integrable, ← integral_const_mul]
  refine integral_mono ((G.weight t).integrable.sub (F.weight t).integrable)
    ((G.integrable.sub F.integrable).const_mul _) (fun x ↦ ?_)
  simp only [Profile.weight_apply, ← mul_sub]
  obtain he|hl := (hfg x).eq_or_lt
  · simp [he]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hl.le)
  apply le_trans _ (h x ((F.nonneg x).trans_lt hl))
  rw [exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht)

lemma Ribbon.moment_diff (h : Ribbon A G) (hfg : F ≤ G) :
    G.moment - F.moment ≤ A * (G.mass - F.mass) := by
  simpa only [Profile.moment_eq_mass_weight] using (h.weight hfg (t := 1) (by simp))

lemma Ribbon.moment (h : Ribbon A F) : F.moment ≤ A * F.mass := by
  simpa using h.moment_diff (F := 0) (fun x ↦ F.nonneg x)

variable {q : LieQuotient K} {H L : ℝ}

lemma bound_mass (h : Bound q A H L F) : F.mass ≤ 2*A*H :=
  (Ribbon.mass h.region (zero_le_one.trans h.one_le) h.height)

lemma bound_moment (h : Bound q A H L F) : F.moment ≤ A * (2*A*H) :=
  (Ribbon.moment h.region).trans
    (mul_le_mul_of_nonneg_left (bound_mass h) (zero_le_one.trans h.one_le))

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
