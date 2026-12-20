module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two one-sided integral limit lemmas

For passing to the limits in the surface estimate.
-/

public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.D.Surface

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Reverse Fatou in upper-bound form. -/
lemma integral_ge_of_upper
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (f : ι → α → ℝ) (hf : ∀ᶠ i in l, Integrable (f i) μ)
    {g : α → ℝ} (hg : Integrable g μ)
    (hupper : ∀ᵐ x ∂μ, ∀ r, g x < r → ∀ᶠ i in l, f i x ≤ r)
    (u : α → ℝ) (hu : Integrable u μ)
    (hub : ∀ᶠ i in l, ∀ᵐ x ∂μ, f i x ≤ u x)
    {c : ℝ} (hc : ∀ b < c, ∀ᶠ i in l, b ≤ ∫ x, f i x ∂μ) :
    c ≤ ∫ x, g x ∂μ := by
  have t : Tendsto (fun i => ∫ x, (f i ⊔ g) x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ + ‖u x‖)
      (hf.mono fun i hi => (hi.sup hg).aestronglyMeasurable)
      ?_ (hg.norm.add hu.norm) ?_
    · filter_upwards [hub] with i hi
      filter_upwards [hi] with x hx
      change ‖max (f i x) (g x)‖ ≤ _
      simp only [Real.norm_eq_abs]
      apply abs_le.mpr
      exact ⟨le_max_of_le_right (by linarith [abs_nonneg (u x), neg_le_abs (g x)]),
        max_le (by linarith [le_abs_self (u x), abs_nonneg (g x)])
          (by linarith [le_abs_self (g x), abs_nonneg (u x)])⟩
    · filter_upwards [hupper] with x hx
      apply tendsto_order.2
      constructor
      · exact fun r hr => Eventually.of_forall fun _ => hr.trans_le (le_max_right ..)
      · intro r hr
        obtain ⟨b,hb,hbr⟩ := exists_between hr
        exact (hx b hb).mono fun _ hi => (max_le hi hb.le).trans_lt hbr
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ge_of_tendsto t ?_
  filter_upwards [hf, hc b hb] with i hi hbi
  exact hbi.trans (integral_mono hi (hi.sup hg) le_sup_left)

/-- Reverse monotone convergence with a finite uniform lower bound. -/
lemma integral_ge_of_antitone
    (f : ℕ → α → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (h : Antitone f) (c : ℝ) (hc : ∀ n, c ≤ ∫ x, f n x ∂μ) :
    ∃ g : α → ℝ, Integrable g μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
      c ≤ ∫ x, g x ∂μ := by
  let d n x := ENNReal.ofReal (f 0 x - f n x)
  have hm (n) : AEMeasurable (d n) μ :=
    ((hf 0).sub (hf n)).aemeasurable.ennreal_ofReal
  have hd (x) : Monotone fun n => d n x :=
    fun _ _ hle => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (h hle x))
  have hn (n x) : 0 ≤ f 0 x - f n x := sub_nonneg.mpr (h (Nat.zero_le _) x)
  let D x := ⨆ n, d n x
  have hD : AEMeasurable D μ := AEMeasurable.iSup hm
  have fin : (∫⁻ x, D x ∂μ) ≠ ∞ := by
    rw [lintegral_iSup' hm (Eventually.of_forall hd)]
    refine (lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top
      (r := (∫ x, f 0 x ∂μ) - c))).ne
    intro n
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf 0).sub' (hf n))
      (Eventually.of_forall (hn n)), integral_sub (hf 0) (hf n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (hc n))
  let g x := f 0 x - (D x).toReal
  have hg : Integrable g μ :=
    (hf 0).sub (integrable_toReal_of_lintegral_ne_top hD fin)
  have t : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_lt_top' hD fin] with x hx
    have tx : Tendsto (fun n => (d n x).toReal) atTop (𝓝 (D x).toReal) :=
      (ENNReal.tendsto_toReal hx.ne).comp (tendsto_atTop_iSup (hd x))
    simpa only [d, ENNReal.toReal_ofReal (hn ..), sub_sub_cancel] using
      tx.const_sub (f 0 x)
  refine ⟨g,hg,t,integral_ge_of_upper (l := atTop) f (Eventually.of_forall hf) hg
    ?_ (f 0) (hf 0) (Eventually.of_forall fun n =>
      Eventually.of_forall (h (Nat.zero_le n)))
    (fun _ hb => Eventually.of_forall fun n => hb.le.trans (hc n))⟩
  exact t.mono fun _ hx _ hr => hx.eventually (ge_mem_nhds hr)

end OAI.NumberTheory.BSD.C11.D.Surface
