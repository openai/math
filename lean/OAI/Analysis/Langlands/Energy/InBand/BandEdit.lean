module

public import OAI.Analysis.Langlands.Energy.MeshBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.NumberTheory.Langlands.WaveHeight

/-! Energy edit bounds at a single jump. -/

public section

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections TimeGroup Real

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {x ℓ a : ℝ} {f g : Profile G}

namespace InBand

omit [Group G] in
lemma zero (ha : 0 ≤ a) : InBand x ℓ a (0 : Profile G) :=
  ⟨fun _ ↦ ha, fun _ h ↦ (h rfl).elim⟩

lemma nonneg (hf : InBand x ℓ a f) : 0 ≤ a := f.nonneg 1 |>.trans (hf.1 1)

omit [Group G] in
lemma unit (hf : InBand x ℓ a f) (hℓ : ℓ ≤ 1) : InBand x 1 a f :=
  ⟨hf.1, fun z hz ↦ ⟨(hf.2 z hz).1,(hf.2 z hz).2.trans (by linarith)⟩⟩

lemma signal [BorelSpace G] (hf : InBand x 1 a f) : InBand x 1 (exp ((x+1)/2) * a) f.signal := by
  constructor
  · intro z
    rw [Profile.signal_apply]
    by_cases hz : f z = 0
    · rw [hz, mul_zero]
      exact mul_nonneg (exp_pos _).le hf.nonneg
    exact mul_le_mul (exp_le_exp.mpr (by linarith [(hf.2 z hz).2])) (hf.1 z)
      (f.nonneg _) (exp_pos _).le
  · intro z hz
    exact hf.2 z (fun he ↦ hz (by simp [he]))

omit [Group G] in
lemma span (hf : InBand x 1 a f) : SpanLE f 1 := by
  intro z hz w hw
  obtain ⟨_,_⟩ := hf.2 z hz
  obtain ⟨_,_⟩ := hf.2 w hw
  rw [abs_le]
  constructor <;> linarith

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma mass_le (hf : InBand x 1 a f) : f.mass ≤ a := by
  simpa using sum_mass_le hf.nonneg (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
    (fun _ _ h ↦ (h rfl).elim) zero_le_one

private lemma mass_lip (f g : Profile G) : |f.mass - g.mass| ≤ dist f g := by
  rw [← Real.dist_eq]
  exact Profile.lipschitzWith_mass.dist_le_mul f g |>.trans (by simp)

private lemma dist_weight (hf : InBand x 1 a f) (hg : InBand x 1 a g) {s : ℝ} (hs : 0 ≤ s) :
    dist (f.weight s) (g.weight s) ≤ exp (s*(x+1)) * dist f g := by
  refine Profile.dist_weight_le _ _ _ _ (fun z hz ↦ ?_)
  gcongr
  exact hz.elim (fun h ↦ (hf.2 z h).2) (fun h ↦ (hg.2 z h).2)

lemma dist_signal (hf : InBand x 1 a f) (hg : InBand x 1 a g) :
    dist f.signal g.signal ≤ exp ((x+1)/2) * dist f g := by
  rw [div_eq_inv_mul, ← one_div]
  exact hf.dist_weight hg (by positivity)

lemma moment_lip (hf : InBand x 1 a f) (hg : InBand x 1 a g) :
    |f.moment - g.moment| ≤ exp (x+1) * dist f g := by
  simp only [Profile.moment_eq_mass_weight]
  exact (mass_lip ..).trans (by simpa using hf.dist_weight hg zero_le_one)

lemma moment_le (hf : InBand x 1 a f) : f.moment ≤ exp (x+1) * a := by
  have h := hf.moment_lip (zero hf.nonneg)
  rw [Profile.moment_zero, sub_zero, Profile.dist_zero_right] at h
  exact (le_abs_self _).trans (h.trans (by gcongr; exact hf.mass_le))

lemma pole_lip (hf : InBand x 1 a f) (hg : InBand x 1 a g) :
    |poleCost f.signal - poleCost g.signal| ≤ 2 * exp (x+1) * a * dist f g := by
  rw [poleCost_signal, poleCost_signal]
  calc
    _ ≤ |f.mass * f.moment - f.mass * g.moment| +
        |f.mass * g.moment - g.mass * g.moment| := abs_sub_le ..
    _ ≤ a * (exp (x+1) * dist f g) + dist f g * (exp (x+1) * a) := by
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg f.mass_nonneg,
        abs_of_nonneg g.moment_nonneg]
      exact add_le_add (mul_le_mul hf.mass_le (hf.moment_lip hg) (abs_nonneg _) hf.nonneg)
        (mul_le_mul (mass_lip ..) hg.moment_le g.moment_nonneg dist_nonneg)
    _ = _ := by ring

private lemma corr_lip₁ (hf : InBand x 1 a f) (g h : Profile G) (z) :
    |corr g f z - corr h f z| ≤ a * dist g h := by
  rw [corr, corr, ← integral_sub (integrable_corr g.isSignal f.isSignal z)
    (integrable_corr h.isSignal f.isSignal z)]
  rw [Profile.dist_eq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((g.integrable.sub h.integrable).norm.const_mul a) (.of_forall fun w ↦ ?_)
  change ‖_ - _‖ ≤ a * ‖g w - h w‖
  rw [← sub_mul, norm_mul, Profile.norm_apply, mul_comm a]
  exact mul_le_mul_of_nonneg_left (hf.1 _) (norm_nonneg _)

lemma corr_lip (hf : InBand x 1 a f) (hg : InBand x 1 a g) (z) :
    |corr f.signal f.signal z - corr g.signal g.signal z| ≤
      2 * exp (x+1) * a * dist f g := by
  apply (abs_sub_le _ (corr g.signal f.signal z) _).trans
  have h₁ := hf.signal.corr_lip₁ f.signal g.signal z
  have h₂ := hg.signal.corr_lip₁ f.signal g.signal z⁻¹
  rw [corr_inv, corr_inv] at h₂
  apply (add_le_add h₁ h₂).trans
  have ha := hf.nonneg
  rw [← two_mul]
  calc
    _ ≤ 2 * (exp ((x+1)/2) * a * (exp ((x+1)/2) * dist f g)) := by
      gcongr
      exact hf.dist_signal hg
    _ = _ := by
      conv_rhs => rw [← add_halves (x+1), exp_add]
      ring

lemma jump_lip (hf : InBand x 1 a f) (hg : InBand x 1 a g) (z) :
    |jump f.signal z - jump g.signal z| ≤ 8 * exp (x+1) * a * dist f g := by
  rw [jump_eq f.signal.isSignal, jump_eq g.signal.isSignal]
  rw [abs_le]
  have h₁ := abs_le.mp (hf.corr_lip hg 1)
  have h₂ := abs_le.mp (hf.corr_lip hg z)
  constructor <;> linarith

open scoped ENNReal in
lemma edit {E} {Ω : Measure (TimeGroup G)} (h : HasJumpFormula E Ω)
    (hf : InBand x 1 a f) (hg : InBand x 1 a g)
    (ef : E f.signal ≠ ∞) (eg : E g.signal ≠ ∞) :
    (E f.signal).toReal - (E g.signal).toReal ≤
      (1 + |jumpCoeff 1|) * (2 * exp (x+1) * a) * dist f g +
      (∫ z in window G 1, jump f.signal z - jump g.signal z ∂Ω) / 4 := by
  rw [h.eq zero_lt_one f.signal.isSignal hf.signal.span ef,
      h.eq zero_lt_one g.signal.isSignal hg.signal.span eg,
      integral_sub ((h.finite_iff zero_lt_one f.signal.isSignal).mp ef)
        ((h.finite_iff zero_lt_one g.signal.isSignal).mp eg),
      ← corr_one, ← corr_one]
  have hp := (abs_le.mp (hf.pole_lip hg)).2
  have hc := mul_le_mul_of_nonneg_left (hf.corr_lip hg 1) (abs_nonneg (jumpCoeff 1))
  rw [← abs_mul] at hc
  linarith [(abs_le.mp hc).2]

end InBand
end OAI.Analysis.Langlands.Energy
