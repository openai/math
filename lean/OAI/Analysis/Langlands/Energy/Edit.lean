module

public import OAI.Analysis.Langlands.Energy.AggregateJump
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! The one-sided energy edit estimate. -/

public section

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

open ArithmeticIntersections Real _root_.MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G]
  {Ω : Measure (TimeGroup G)} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
  {α : Type*} {label : TimeGroup G → α} {A L : ℝ}
  {ι : Type*} [Fintype ι]
  {t : Finset ℝ} {x ℓ a n v : ℝ} {f g : ι → Profile G}

lemma Clean.edit_jump (h : Clean Ω label A L) (hf : Sheet label t x ℓ a n f)
    (hg : ∀ i, InBand x 1 a (g i)) (hv : exp (-n) ≤ v) (hd : ∑ i, dist (f i) (g i) ≤ a * v) :
    (∫⁻ z in window G 1,
      ENNReal.ofReal (∑ i, (jump (f i).signal z - jump (g i).signal z)) ∂Ω) ≤
      ENNReal.ofReal (A * (15 * exp (x+1) * a^2 * v) * (6 * (L+n))) := by
  refine h.decay hf.hn hv (by positivity) ?_ ?_ ?_
  · exact Finset.measurable_fun_sum _ (fun _ _ ↦
      ((continuous_jump (Profile.isSignal _)).sub
        (continuous_jump (Profile.isSignal _))).measurable)
  · intro z
    calc
      _ ≤ ∑ i, 8 * exp (x+1) * a * dist (f i) (g i) :=
        Finset.sum_le_sum fun i _ ↦ (abs_le.mp ((hf.band_one i).jump_lip (hg i) z)).2
      _ ≤ 15 * exp (x+1) * a * (a * v) := by
        rw [← Finset.mul_sum]
        have ha := hf.ha
        exact mul_le_mul (by gcongr; norm_num) hd (by positivity) (by positivity)
      _ = _ := by ring
  · intro u hu s hs z hz
    apply le_trans _ (hf.tidy_jump hs (zero_le_one.trans hu) hz)
    exact Finset.sum_le_sum fun _ _ ↦ sub_le_self _ (jump_nonneg ..)

omit [SecondCountableTopology G] [T2Space G] in
lemma jump_zero_signal (z) : jump (0 : Profile G).signal z = 0 := by simp [jump]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [SecondCountableTopology G]
    [T2Space G] in
lemma Piece.sheet {f} (hf : Piece label t x ℓ a f) (hℓ : ℓ ≤ 1)
    (hn : 1 ≤ n) (ht : t.card ≤ exp n) :
    Sheet label t x ℓ a n (fun _ : Unit ↦ f) :=
  ⟨hf.band.nonneg, fun _ ↦ hf, fun _ _ h ↦ (h rfl).elim, hℓ, hn, ht⟩

lemma Clean.finite (h : Clean Ω label A L) (he : HasJumpFormula E Ω)
    {f} (hf : Piece label t x ℓ a f) (hℓ : ℓ ≤ 1) : E f.signal ≠ ∞ := by
  rw [he.finite_iff zero_lt_one f.signal.isSignal]
  refine ⟨(continuous_jump f.signal.isSignal).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (jump_nonneg _))]
  let n := (t.card : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (by positivity)
  have ht : t.card ≤ exp n := by dsimp [n]; linarith [add_one_le_exp n]
  have hv : exp (-n) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hd : (∑ _ : Unit, dist f 0) ≤ a * 1 := by
    simpa using (hf.band.unit hℓ).mass_le
  have hb := (h.edit_jump (hf.sheet hℓ hn ht) (fun _ ↦ InBand.zero hf.band.nonneg)
    hv hd).trans_lt ENNReal.ofReal_lt_top
  simpa only [jump_zero_signal, sub_zero, Fintype.sum_unique] using hb

omit [SecondCountableTopology G] [T2Space G] in
lemma zero_energy (he : HasJumpFormula E Ω) :
    E (0 : Profile G).signal = 0 := by
  have hz : InBand 0 1 0 (0 : Profile G) := .zero le_rfl
  have hj : jump (0 : Profile G).signal = fun _ ↦ 0 := funext jump_zero_signal
  have hf := (he.finite_iff zero_lt_one (0 : Profile G).signal.isSignal).mpr
    (by rw [hj]; exact integrable_zero _ _ _)
  rw [← ENNReal.ofReal_toReal hf]
  rw [he.eq zero_lt_one (0 : Profile G).signal.isSignal hz.signal.span hf, hj]
  simp [poleCost]

@[expose] noncomputable def editCost (A : ℝ) : ℝ :=
  ((1 + |jumpCoeff 1|) * 2 + A * 15 * 6 / 4) * exp 1

lemma editCost_nonneg (hA : 0 ≤ A) : 0 ≤ editCost A := by unfold editCost; positivity

lemma Clean.edit (h : Clean Ω label A L) (he : HasJumpFormula E Ω)
    (hf : Sheet label t x ℓ a n f)
    (hg : ∀ i, InBand x 1 a (g i)) (eg : ∀ i, E (g i).signal ≠ ∞)
    (hv : exp (-n) ≤ v) (hd : ∑ i, dist (f i) (g i) ≤ a * v) :
    ∑ i, ((E (f i).signal).toReal - (E (g i).signal).toReal) ≤
      editCost A * (L+n) * exp x * a^2 * v := by
  have ha := hf.ha
  have hv' := (exp_pos _).le.trans hv
  have hL : 1 ≤ L+n := hf.hn.trans (le_add_of_nonneg_left h.L_nonneg)
  have ef := fun i ↦ h.finite he (hf.piece i) hf.hℓ
  let J (i : ι) (z) := jump (f i).signal z - jump (g i).signal z
  let μ := Ω.restrict (window G 1)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (J i) μ :=
    ((he.finite_iff zero_lt_one (f i).signal.isSignal).mp (ef i)).sub
      ((he.finite_iff zero_lt_one (g i).signal.isSignal).mp (eg i))
  let k := (1 + |jumpCoeff 1|) * (2 * exp (x+1) * a)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ ∑ i, (k * dist (f i) (g i) + (∫ z, J i z ∂μ) / 4) :=
      Finset.sum_le_sum fun i _ ↦ InBand.edit he (hf.band_one i) (hg i) (ef i) (eg i)
    _ ≤ k * ((a*v) * (L+n)) + (A * (15 * exp (x+1) * a^2 * v) * (6 * (L+n))) / 4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          ← integral_finsetSum _ hi]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hk)
        (div_le_div_of_nonneg_right ?_ (by norm_num))
      · exact hd.trans (le_mul_of_one_le_right (by positivity) hL)
      · have hA := h.A_nonneg
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_finsetSum _ hi)]
        exact (sub_le_self _ ENNReal.toReal_nonneg).trans
          (ENNReal.toReal_le_of_le_ofReal (by positivity) (h.edit_jump hf hg hv hd))
    _ = _ := by dsimp [k, editCost]; rw [exp_add]; ring

/-- Energy budget via jump formula. -/
lemma Clean.budget (h : Clean Ω label A L) (he : HasJumpFormula E Ω) :
    MeshBudget (fun f ↦ E f.signal) label L (editCost A) where
  L_nonneg := h.L_nonneg
  C_nonneg := editCost_nonneg h.A_nonneg
  jordan := h.jordan
  finite := h.finite he
  payVol := by
    intro ι _ t x ℓ a n v f ha hf hd hℓ hn ht hv hs
    have H : Sheet label t x ℓ a n f := ⟨ha,hf,hd,hℓ,hn,ht⟩
    simpa only [zero_energy he, ENNReal.toReal_zero, sub_zero] using
      h.edit he H (fun _ ↦ InBand.zero ha)
        (fun _ ↦ by simp only [zero_energy he, ne_eq, ENNReal.zero_ne_top, not_false_eq_true])
        hv (by simpa using hs)
  decrease _ hf hg eg hℓ hn ht hv hm := by
    have H := h.edit he (hf.sheet hℓ hn ht) (fun _ ↦ hg.unit hℓ)
      (fun _ ↦ eg) hv (by simpa using hm)
    rw [Fintype.sum_unique] at H
    exact sub_le_iff_le_add'.mp H

end OAI.Analysis.Langlands.Energy
