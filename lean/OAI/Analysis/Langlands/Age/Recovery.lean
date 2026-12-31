module

public import OAI.Analysis.Langlands.Age.Valid
public import OAI.Analysis.Langlands.Age.Support
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Spectral recovery by recurrence

P9 sw:X4. First show that for g compact the residual pairing against its
rightward translates goes to zero in two limits (approximate l better
and better first; then translate further and further right). Then
transfer back through pairing kernels and recurrence.
-/

public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Topology RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Additive induction over compact ages using short positive pieces. -/
lemma Compact.short_induction {P : Age G → Prop}
    {f : Age G} (hf : f.Compact) {δ : ℝ} (hδ : 0 < δ)
    (short : ∀ (a : ℝ) (g : Age G), 0 ≤ g → g.InPitch (Ioc a (a+δ)) → P g)
    (add : ∀ g h, P g → P h → P (g+h)) (neg : ∀ g, P g → P (-g)) : P f := by
  have aux (a : ℝ) (g : Age G) (hg : g.InPitch (Ioc a (a+δ))) : P g := by
    rw [← posPart_sub_negPart g, sub_eq_add_neg]
    exact add _ _ (short a _ (posPart_nonneg _) (hg.sup .zero))
      (neg _ (short a _ (negPart_nonneg _) (hg.neg.sup .zero)))
  obtain ⟨n,a,e⟩ := hf.pieces hδ
  rw [e]
  exact Finset.sum_induction _ _ add (aux 0 _ .zero)
    fun _ _ => aux _ _ (cut_inPitch _ _)


lemma tendsto_H_slide (f : Age G) :
    Tendsto (fun t => H (f.slide t)) atTop (𝓝 0) := by
  simp only [slide, H_left]
  suffices Tendsto (fun t : ℝ => (rt ((ofAdd t,1) : TimeGroup G))⁻¹) atTop (𝓝 0) by
    simpa using this.mul_const (H f)
  change Tendsto (fun t => (Real.exp (t/2))⁻¹) atTop (𝓝 0)
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)).inv_tendsto_atTop

lemma slide_nonneg {f : Age G} (h : 0 ≤ f) (t) : 0 ≤ f.slide t := by
  simpa [slide] using left_mono (ofAdd t,1) h

namespace Score.Sound

variable {M : Score G} (hs : M.Sound)

include hs

lemma ext_positive (w : M.Space)
    (h : ∀ g : Age G, 0 ≤ g → g.Compact → ⟪w,M.vec g⟫ = 0) : w = 0 := by
  have aux (g : Age G) (hg : g.Compact) : ⟪w,M.vec g⟫ = 0 := by
    rw [← posPart_sub_negPart g, map_sub, inner_sub_right,
        h _ (posPart_nonneg _) (hg.sup .zero), h _ (negPart_nonneg _) (hg.neg.sup .zero), sub_zero]
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  refine hs.dense.induction_on w (p := fun x => ⟪w,x⟫ = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun f => ?_
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (hs.converges_trunc f).vec)
    (by simp_rw [aux _ (compact_trunc ..)]; exact tendsto_const_nhds)


lemma axis_right (w : M.Space) (C : ℝ)
    (h : ∀ g : Age G, 0 ≤ g → g.Compact → |⟪w,M.vec g⟫| ≤ C * H g) : w = 0 := by
  refine hs.ext_positive _ fun g hg hc => ?_
  obtain ⟨t, ht, tv⟩ := hs.recurrent g
  have hz : |⟪w,M.vec g⟫| ≤ C * 0 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner tv).abs
      (((tendsto_H_slide g).comp ht).const_mul C)
      fun n => h _ (slide_nonneg hg _) (hc.slide _)
  simpa using hz

lemma axis_left (w : M.Space) (C : ℝ)
    (h : ∀ g : Age G, 0 ≤ g → g.Compact → |⟪w,M.vec g⟫| ≤ C * V g) : w = 0 := by
  refine hs.ext_positive _ fun g hg hc => ?_
  obtain ⟨t, ht, tv⟩ := hs.recurrent g.check
  have tv' : Tendsto (fun n => M.vec (g.check.slide (t n)).check) atTop (𝓝 (M.vec g)) := by
    conv_rhs => rw [← check_check g]
    rw [tendsto_iff_norm_sub_tendsto_zero] at tv ⊢
    simp_rw [← map_sub, ← check_sub, hs.norm_check]
    simpa only [map_sub] using tv

  have cn {f : Age G} (hf : 0 ≤ f) : 0 ≤ f.check := by simpa using check_mono hf
  have hz : |⟪w,M.vec g⟫| ≤ C * 0 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner tv').abs
      (((tendsto_H_slide g.check).comp ht).const_mul C)
      fun n => by simpa using h _ (cn (slide_nonneg (cn hg) (t n))) (hc.check.slide _).check
  simpa using hz

omit hs

private lemma residual (r : ℕ → M.Space) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (C R δ : ℝ) (hδ : 0 < δ)
    (near : ∀ a, R < a → ∀ g : Age G, 0 ≤ g → g.InPitch (Ioc a (a+δ)) →
      ∃ D : ℝ, ∀ n, |⟪r n,M.vec g⟫| ≤ C * H g + D * e n)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (g : Age G) (hg : g.Compact) :
    Tendsto (fun p : ℕ × ℕ => ⟪r p.2, M.vec (g.slide (t p.1))⟫)
      (atTop.curry atTop) (𝓝 0) := by
  refine hg.short_induction (P := fun g => Tendsto (fun p : ℕ × ℕ =>
    ⟪r p.2, M.vec (g.slide (t p.1))⟫) (atTop.curry atTop) (𝓝 0)) hδ ?_ ?_ ?_
  · intro a g hg' hp
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_curry_iff]
    have h1 : Tendsto (fun n => C * H (g.slide (t n))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((tendsto_H_slide g).comp ht).const_mul C
    filter_upwards [ht.eventually (eventually_gt_atTop (R-a)),
      h1.eventually (gt_mem_nhds hε)] with n hn hen
    obtain ⟨D, hD⟩ := near _ (sub_lt_iff_lt_add.mp hn) _ (slide_nonneg hg' _)
      (by rw [add_assoc]; exact hp.slide_Ioc _)
    have t2 := tendsto_const_nhds (x := C * H (g.slide (t n))) |>.add (he.const_mul D)
    rw [mul_zero, add_zero] at t2
    filter_upwards [t2.eventually (gt_mem_nhds hen)] with m hm
    simpa [Real.dist_eq] using (hD m).trans_lt hm
  · intro _ _ ih ih'
    simpa [slide, inner_add_right] using ih.add ih'
  · intro _ ih
    simpa [slide] using ih.neg

include hs

/-- Recurrence plus bump richness recovers the spectral pairings. -/
theorem valid (rich : Rich G) : M.Valid where
  toSound := hs
  rich := rich
  axis_H := hs.axis_right
  axis_V := hs.axis_left
  relative w f hf l hl hb C R δ hδ near g hc hg := by
    obtain ⟨s,ht,tv⟩ := hs.recurrent g
    obtain ⟨ε,-,hε,tε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose t ht' h_err using fun i => rich.approx _ hf _ hl hb _ (hε i)
    let err (i : ℕ) (z : TimeGroup G) := (1 + u z) * |l z - t i z|
    have hu : Integrable (fun z => u z * l z) (kappa G) := by
      refine f.integrable_u.mono' (continuous_u.aestronglyMeasurable.mul
        hl.aestronglyMeasurable) ?_
      filter_upwards [hb] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (u_pos _).le hz.1)]
      exact mul_le_mul_of_nonneg_left hz.2 (u_pos _).le
    have ierr (i) : Integrable (err i) (kappa G) := by
      refine (((hl.sub (t i).integrable).add (hu.sub (t i).integrable_u)).abs).congr
        (ae_of_all _ fun z => ?_)
      change |l z - t i z + (u z * l z - u z * t i z)| = (1+u z) * _
      rw [← mul_sub, ← one_add_mul, abs_mul, abs_of_pos (add_pos one_pos (u_pos _))]
    let e i := ∫ z, |l z - t i z| ∂kappa G

    have te : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) tε
      refine le_trans (integral_mono (hl.sub (t i).integrable).abs (ierr i) (fun z => ?_))
        (h_err i).le
      exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (u_pos _).le)
    have res := residual (fun i => w - M.vec (t i)) e te C R δ hδ
      (fun a h g hg hpg => (near a h g hg hpg).imp fun _ hD i => hD _ (ht' i))
      s ht g hc
    obtain ⟨B,hB⟩ := hg.kernel.bounded
    have B0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
    let pair (k : TimeGroup G → ℝ) := ∫ z, rt z * l z * k z ∂kappa G
    have cmp (i : ℕ) {v k} (hv : M.Kernel v k) (hk : ∀ z, |k z| ≤ B) :
        |pair k - ⟪M.vec (t i), M.vec v⟫| ≤ B * ε i := by
      have ip : Integrable (fun z => rt z * l z * k z) (kappa G) := by
        refine (hv.integrable f).mono ( (continuous_rt.aestronglyMeasurable.mul
          hl.aestronglyMeasurable).mul hv.continuous.aestronglyMeasurable) ?_
        filter_upwards [hb] with z hz
        rw [sig_apply, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hz.1,
          Real.norm_of_nonneg (show 0 ≤ f z from hf z)]
        gcongr
        exact hz.2
      unfold pair; rw [hv.inner, ← integral_sub ip (hv.integrable _), ← Real.norm_eq_abs]

      refine le_trans (norm_integral_le_of_norm_le ((ierr i).mul_const B)
        (ae_of_all _ fun z => ?_)) ?_
      · rw [sig_apply, ← sub_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (rt_pos z)]
        have xr : rt z ≤ 1 + u z := by
          rw [← rt_mul_rt]; nlinarith only [sq_nonneg (rt z - 1)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right xr (abs_nonneg _))
          (hk z) (abs_nonneg _) (mul_nonneg ((rt_pos z).le.trans xr) (abs_nonneg _))
      · rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left (h_err i).le B0
    have last (i) : |⟪w - M.vec (t i), M.vec g⟫| ≤ B * ε i := by
      let L : Filter (ℕ × ℕ) := atTop.curry atTop
      have : L.NeBot := neBot_iff.mpr fun h => by
        have hf : ∀ᶠ _ in L, False := by rw [h]; simp
        exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
      have tvL : Tendsto (fun p => M.vec (g.slide (s p.1))) L (𝓝 (M.vec g)) :=
        tv.comp (tendsto_fst.mono_left curry_le_prod)
      have teL : Tendsto (fun p => ε p.2) L (𝓝 0) :=
        tε.comp (tendsto_snd.mono_left curry_le_prod)
      rw [← zero_add (B * ε i), ← zero_add 0, show (0:ℝ) + 0 = |(0:ℝ)| + B * 0 by simp]
      refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner tvL).abs
        ((res.abs.add (teL.const_mul B)).add tendsto_const_nhds) ?_
      rintro ⟨n,m⟩
      let a : TimeGroup G := (ofAdd (s n),1)
      have c j := cmp j (hg.kernel.left hs a) (fun _ => hB _)

      rw [inner_sub_left, inner_sub_left]
      refine (abs_sub_le _ (pair (fun z => M.K g (a⁻¹*z))) _).trans
        (add_le_add ?_ (c i))
      exact (abs_sub_le _ ⟪M.vec (t m), M.vec (g.left a)⟫ _).trans
        (add_le_add le_rfl (by rw [abs_sub_comm]; exact c m))
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    have zero : Tendsto (fun i => B * ε i + B * ε i) atTop (𝓝 0) := by
      simpa using (tε.const_mul B).add (tε.const_mul B)
    refine ge_of_tendsto' zero fun i => (abs_sub_le _ ⟪M.vec (t i), M.vec g⟫ _).trans ?_
    rw [← inner_sub_left]
    exact add_le_add (last i) (by rw [abs_sub_comm]; exact cmp i hg.kernel hB)

end Score.Sound
end OAI.Analysis.Langlands.Age
