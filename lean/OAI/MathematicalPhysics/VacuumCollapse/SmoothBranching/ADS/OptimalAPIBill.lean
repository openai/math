module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Additional Sobolev calculus

A few helpers in the idiom of `Action.Energy.Cost`, for use in
the proof of the long smooth evolution bound.

* Unit box
* Taylor/linearization
* Slice L² and getting between slab and slice
* Slice calculus: `Optimal.Page`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Auction Ultra.Grow

open Ultra Action Action.Energy CEFE Set MeasureTheory
open Action.Adapter (NL)
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {σ : Strength} {w : Box} {j k : ℕ} {t a b : Hy ℝ} {u v : Hy (ESU → E)} {f : Hy (ESU → F)}

/-! ## Unit box -/

namespace Optimal

abbrev unit (t : Hy ℝ) : Box := ⟨t, t + 1⟩

lemma unit_wide : (unit t).Wide := by show Ev (t + 1 / 4 ≤ t + 1); aprice []

lemma unit_short : (unit t).Short := by show t + 1 - t ≲ 1; aprice []

lemma unit_sub {t : Hy ℝ} (ht : Ev (Fits w.l w.r t)) : (unit t).Sub w := ht

end Optimal

open Optimal

namespace Action.Energy

lemma Cost.of_unit (hw : w.Short) (hw' : Ev (w.l + 1 ≤ w.r))
    (h : ∀ t : Hy ℝ, Ev (Fits w.l w.r t) → Cost σ (unit t) k u a) :
    Cost σ w k u a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Ev (w.r ≤ w.l + (n : ℝ)) := by
    obtain ⟨C, _, hC⟩ := hw
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact ⟨n, by aprice [hn, hC]⟩
  suffices ∀ t : Hy ℝ, Ev (t ≤ w.r ∧ t ≤ w.l + (n : ℝ)) → Cost σ ⟨w.l, t⟩ k u a from
    this w.r (hn.mono fun g => ⟨le_rfl, g⟩)
  clear hn
  have base := h w.l (hw'.mono fun g => ⟨le_rfl, g⟩)
  induction n with
  | zero =>
    intro t ht
    exact base.shrink (show Ev (w.l ≤ w.l ∧ t ≤ w.l + 1) by aprice [ht])
  | succ n ih =>
    intro t ht
    by_cases early : Ev (t ≤ w.l + 1)
    · exact base.shrink (early.mono fun g => ⟨le_rfl, g⟩)
    have g := ih (t - 1) (by aprice [ht])
    have f := h (t - 1) (show Ev (w.l ≤ t - 1 ∧ t - 1 + 1 ≤ w.r) by aprice [early, ht])
    exact g.glue (f.shrink (show Ev (t - 1 ≤ t - 1 ∧ t ≤ t - 1 + 1) by aprice []))

/-! ## Taylor -/

lemma Cost.negate (h : Cost σ w k u a) : Cost σ w k (-u) a :=
  h.clm (-ContinuousLinearMap.id ℝ E)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [RM.LocalPWAPI]

lemma Cost.diffuse (h : Big w k (u - v) a) (hw : w.Wide) (hk : 3 ≤ k)
    (hv : Big w k v 1) (ha : a ≲ 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) :
    Big w k (H ∘ u - H ∘ v) a := by
  have hu : Big w k u 1 :=
    ((h.pay ha).add hv).congr (Ev.of_forall (sub_add_cancel ..))
  exact h.comp_sub hw hk (hu.cap hw hk) hv hH

variable [Height.System] [Height.API]

/-- In applications one may include a stationary coefficient field
or position term in (both u and) v. -/
lemma Cost.taylor (h : Big w k (u - v) a) (hw : w.Wide) (hk : 6 ≤ k)
    (hv : Big w k v 1) (ha : a ≲ 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) :
    Big w k (fun p => H (u p) - H (v p) - fderiv ℝ H (v p) (u p - v p)) (a ^ 2) := by
  obtain ⟨S, hS, eq, diag⟩ := PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ
    (Subset.refl _) (by simpa using hH.contDiffOn (s := univ))
  have d : Big w k ((fun p => (u p, v p)) - (fun p => (v p, v p))) a := by
    apply (h.prod (Cost.zero (E := E))).congr
    exact .of_forall (by intro; ext <;> simp)
  apply (((d.diffuse hw (by omega) (hv.prod hv) ha hS).act h hw hk le_rfl).pay
    (show a * a ≲ a ^ 2 by ugrow [])).congr
  apply Ev.of_forall; intro; ext p
  rw [eq _ (mem_univ _) _ (mem_univ _), ← diag _ (mem_univ _)]
  rfl

lemma Cost.odd_comp (h : Big w k u a) (g : Big w k v a) (s : Big w k (u + v) (a ^ 2))
    (hw : w.Wide) (hk : 6 ≤ k) (ha : a ≲ 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) (hz : H 0 = 0) :
    Big w k (H ∘ u + H ∘ v) (a ^ 2) := by
  have hu := (h.sub Cost.zero).taylor hw hk Cost.zero ha hH
  have hv := (g.sub Cost.zero).taylor hw hk Cost.zero ha hH
  apply ((hu.add hv).add (s.clm (fderiv ℝ H 0))).congr
  apply Ev.of_forall; intro; ext
  simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply, hz, sub_zero, map_add]
  abel

end Action.Energy

namespace Optimal
open Action.Height (north)

/-! ## Slices -/

abbrev patch := area3.restrict north

omit [NormedSpace ℝ E] in
lemma slice_nn {s : ℝ} {h : ESU → E} : 0 ≤ slice s h := lpNorm_nonneg ..

section
variable {r s : ℝ} {h : ESU → E}
section
omit [NormedSpace ℝ E]

lemma northCompact : IsCompact north :=
  (isClosed_le continuous_const (S3.cm_z (k := 0)).continuous).isCompact

lemma ae_patch : ∀ᵐ q ∂patch, q ∈ north := ae_restrict_mem northCompact.measurableSet

lemma mem_slice (hc : Continuous h) : MemLp (fun q => h (s, q)) 2 patch := by
  have hct := hc.comp (continuous_const (y := s) |>.prodMk continuous_id)
  obtain ⟨C, hC⟩ := northCompact.exists_bound_of_continuousOn hct.continuousOn
  exact MemLp.of_bound hct.aestronglyMeasurable C (ae_patch.mono hC)

lemma slice_sqrt (hc : Continuous h) :
    slice s h = Real.sqrt (∫ q, ‖h (s, q)‖ ^ 2 ∂patch) := by
  rw [slice, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (mem_slice hc).aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow]

lemma slice_square (hc : Continuous h) :
    slice s h ^ 2 = ∫ q, ‖h (s, q)‖ ^ 2 ∂patch := by
  rw [slice_sqrt hc, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

lemma vol_patch (I : Set ℝ) : iSlabVol I = (volume.restrict I).prod patch :=
  (Measure.prod_restrict I north).symm

lemma int_slab (hc : Continuous h) :
    Integrable h (iSlabVol (Icc r s)) :=
  hc.continuousOn.integrableOn_compact (isCompact_Icc.prod northCompact)

lemma continuous_slice (hc : Continuous h) :
    Continuous (fun s => slice s h) := by
  simp only [slice_sqrt hc]
  apply Continuous.sqrt
  apply continuous_parametric_integral_of_continuous _ northCompact
  exact hc.norm.pow 2

end

lemma box_square (hc : Continuous h) :
    dNorm 0 (iSlabVol (Icc r s)) h ^ 2 =
      ∫ p, ‖h p‖ ^ 2 ∂(iSlabVol (Icc r s)) := by
  have e : dNorm 0 (iSlabVol (Icc r s)) h = Real.sqrt (∫ p, ‖h p‖ ^ 2 ∂(iSlabVol (Icc r s))) := by
    rw [dNorm_zero, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hc.aestronglyMeasurable]
    simp [Real.sqrt_eq_rpow]
  rw [e, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

lemma box_slice (hc : Continuous h) :
    dNorm 0 (iSlabVol (Icc r s)) h ^ 2 =
      ∫ t in Icc r s, slice t h ^ 2 := by
  rw [box_square hc]
  simp only [slice_square hc, vol_patch]
  exact integral_prod _ (by rw [← vol_patch]; exact int_slab (hc.norm.pow 2))

end

/-! ## Page -/

structure Page (σ : Strength) (t : Hy ℝ) (u : Hy (ESU → E)) (a : Hy ℝ) : Prop where
  sm : Smooth u
  fee : σ.rel (slice t u) a

namespace Page

lemma pay (h : Page σ t u a) (g : a ≲ b) : Page σ t u b := ⟨h.sm, h.fee.post g⟩

lemma zero : Page (E := E) σ t 0 a :=
  ⟨Ev.of_forall cm_const, Strength.rel.zero.pre (.of_ev_eq (.of_forall (lpNorm_zero ..)))⟩

lemma add (h : Page σ t u a) (g : Page σ t v a) : Page σ t (u + v) a :=
  ⟨h.sm.add g.sm, (h.fee.add g.fee).pre (.of_le (.of_forall slice_nn)
    (h.sm.mono fun hu => lpNorm_add_le (mem_slice hu.continuous) (by norm_num)))⟩

lemma sub (h : Page σ t u a) (g : Page σ t v a) : Page σ t (u - v) a :=
  ⟨h.sm.sub g.sm, (h.fee.add g.fee).pre (.of_le (.of_forall slice_nn)
    (h.sm.mono fun hu => lpNorm_sub_le (mem_slice hu.continuous) (by norm_num)))⟩

lemma sum {ι : Type} (s : Finset ι) {u : Hy (ι → ESU → E)}
    (h : ∀ i, Page σ t (u i) a) : Page σ t (fun p => ∑ i ∈ s, u i p) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih => simp only [Finset.sum_insert hs]; exact (h i).add ih

lemma ample (h : Page .big t u a) : slice t u ≲ a := h.fee
lemma small (h : Page .little t u a) : slice t u ≺₀ a := h.fee

lemma congr (h : Page σ t u a) (e : Ev (u = v)) : Page σ t v a := by
  refine ⟨?_, h.fee.pre (.of_ev_eq ?_)⟩
  · filter_upwards [h.sm, e] with _ hu e; rwa [← e]
  · filter_upwards [e] with _ e; rw [e]

end Page

omit [NormedSpace ℝ E] in
lemma int_patch {h : S3 → E} (hc : Continuous h) : Integrable h patch :=
  hc.continuousOn.integrableOn_compact northCompact

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma slice_le {s : ℝ} {h : ESU → E} {g : ESU → F}
    (hc : Continuous h) (gc : Continuous g) {C : ℝ}
    (hbound : ∀ q ∈ north, ‖h (s, q)‖ ≤ C * ‖g (s, q)‖) :
    slice s h ≤ |C| * slice s g := by
  apply (sq_le_sq₀ slice_nn (mul_nonneg (abs_nonneg _) slice_nn)).mp
  rw [slice_square hc, mul_pow, sq_abs, slice_square gc, ← integral_const_mul]
  apply integral_mono_ae
  · exact int_patch ((hc.comp (continuous_const.prodMk continuous_id)).norm.pow _)
  · exact int_patch (continuous_const.mul
      ((gc.comp (continuous_const.prodMk continuous_id)).norm.pow _))
  filter_upwards [ae_patch] with q hq
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound q hq) _

namespace Page

lemma apply_bound (h : Page σ t u a) (hf : Smooth f)
    (hm : Ev (∀ q ∈ north, ‖f (t, q)‖ ≤ b * ‖u (t, q)‖)) :
    Page σ t f (b * a) := by
  have g : Ev (0 ≤ slice t f ∧ slice t f ≤ |b| * slice t u) := by
    filter_upwards [h.sm, hf, hm] with _ hu hf hm
    exact ⟨slice_nn, slice_le hf.continuous hu.continuous hm⟩
  cases σ
  · exact ⟨hf, show slice t f ≲ b * a by ugrow [g, h.ample]⟩
  · exact ⟨hf, show slice t f ≺₀ b * a by ugrow [g, h.small]⟩

lemma weak (h : Page σ t u a) (hf : Smooth f)
    (hm : Ev (∀ q ∈ north, ‖f (t, q)‖ ≤ ‖u (t, q)‖)) :
    Page σ t f a := by
  simpa only [one_mul] using h.apply_bound (b := 1) hf (by simpa only [one_mul])

lemma eqOn (h : Page σ t u a) (hv : Smooth v)
    (e : Ev (∀ q ∈ north, u (t, q) = v (t, q))) :
    Page σ t v a := h.weak hv (e.mono fun e q hq => by rw [e q hq])

lemma clm (h : Page σ t u a) (L : NL E F) :
    Page σ t (L ∘ u) a :=
  (h.apply_bound (b := ‖L‖) (h.sm.comp L.contDiff)
    (.of_forall (fun _ _ => L.le_opNorm _))).pay (by ugrow [])

lemma mult (h : Page σ t u a) (g : Cap w f b) (hf : Smooth f)
    (ht : Ev (t ∈ w.I)) (L : NL F (NL E G)) :
    Page σ t (fun p => L (f p) (u p)) (b * a) := by
  obtain ⟨c, hc, hb⟩ := g.clm L
  refine (h.apply_bound (b := c) (hf.bilin h.sm L) ?_).pay (by ugrow [hc])
  filter_upwards [ht, hb] with _ ht hb q hq
  exact ((L _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb _ ⟨ht, hq⟩) (norm_nonneg _))

end Page

end Optimal

namespace Optimal

/-! ## Trace -/

private lemma mean_low {l r : ℝ} (w : l + 1 / 4 ≤ r) {g : ℝ → ℝ}
    (hc : Continuous g) (nn : ∀ x, 0 ≤ g x) :
    ∃ x ∈ Icc l r, g x ≤ 4 * ∫ t in Icc l r, g t := by
  have lr : l ≤ r := by linarith
  obtain ⟨x, hx, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) hc.continuousOn
  refine ⟨x, hx, ?_⟩
  have h : (∫ _ in Icc l r, g x) ≤ ∫ t in Icc l r, g t :=
    integral_mono_ae (integrable_const _) (hc.integrableOn_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono m)
  rw [setIntegral_const, Real.volume_real_Icc_of_le lr, smul_eq_mul] at h
  nlinarith [nn x]

private lemma line_trace {l r t : ℝ} (w : l + 1 / 4 ≤ r) (ht : t ∈ Icc l r)
    {h g : ℝ → E} (gc : Continuous g) (hd : ∀ s, HasDerivAt h (g s) s) :
    ‖h t‖ ^ 2 ≤ 5 * (∫ y in Icc l r, ‖h y‖ ^ 2) + ∫ y in Icc l r, ‖g y‖ ^ 2 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s, hs, hs'⟩ := mean_low w (show Continuous (fun y => ‖h y‖ ^ 2) from hc.norm.pow _)
    (fun _ => sq_nonneg _)
  obtain ⟨L, hl, he⟩ := exists_dual_vector'' ℝ (h t)
  have low (x : E) : L x ^ 2 ≤ ‖x‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hl))
  let p (y : ℝ) := 2 * L (h y) * L (g y)
  have pc := show Continuous p from
    (continuous_const.mul (L.continuous.comp hc)).mul (L.continuous.comp gc)
  have d (y : ℝ) : HasDerivAt (fun z => L (h z) ^ 2) (p y) y := by
    simpa [p] using! ((L.hasFDerivAt.comp_hasDerivAt y (hd y)).pow 2)
  have m : L (h t) ^ 2 - L (h s) ^ 2 ≤
      (∫ y in Icc l r, ‖h y‖ ^ 2) + ∫ y in Icc l r, ‖g y‖ ^ 2 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => d y) (pc.intervalIntegrable s t),
      ← integral_add]
    calc
      _ ≤ ∫ y in uIoc s t, ‖p y‖ :=
        (le_abs_self _).trans (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := p))
      _ ≤ ∫ y in Icc l r, ‖p y‖ := integral_mono_measure
        (Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) le_rfl)
        (.of_forall (fun _ => norm_nonneg _)) pc.norm.integrableOn_Icc
      _ ≤ _ := by
        refine integral_mono pc.norm.integrableOn_Icc
          (((hc.norm.pow _).add (gc.norm.pow _)).integrableOn_Icc) (fun y => ?_)
        change |2 * _ * _| ≤ ‖h y‖ ^ 2 + ‖g y‖ ^ 2
        apply abs_le.mpr
        constructor <;> linarith only [low (h y), low (g y),
          sq_nonneg (L (h y) + L (g y)), sq_nonneg (L (h y) - L (g y))]
    · exact (hc.norm.pow _).integrableOn_Icc
    · exact (gc.norm.pow _).integrableOn_Icc
  rw [show L (h t) = ‖h t‖ from he] at m
  linarith [low (h s)]

theorem trace_slice {l r t : ℝ} (w : l + 1 / 4 ≤ r) (ht : t ∈ Icc l r)
    {h : ESU → E} (hc : Cm ESU 1 h) (gc : Continuous (Ederiv 0 h)) :
    slice t h ^ 2 ≤
      5 * dNorm 0 (iSlabVol (Icc l r)) h ^ 2 +
        dNorm 0 (iSlabVol (Icc l r)) (Ederiv 0 h) ^ 2 := by
  have hi := int_slab (r := l) (s := r) (hc.continuous.norm.pow 2)
  have gi := int_slab (r := l) (s := r) (gc.norm.pow 2)
  rw [vol_patch] at hi gi
  rw [slice_square hc.continuous, box_square hc.continuous, box_square gc, vol_patch,
    integral_prod_symm, integral_prod_symm, ← integral_const_mul, ← integral_add]
  · refine integral_mono ?_ ?_ (fun q => ?_)
    · exact int_patch ((hc.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow _)
    · exact (hi.integral_prod_right.const_mul _).add gi.integral_prod_right
    · exact line_trace w ht (gc.comp (continuous_id.prodMk continuous_const))
        (fun _ => hasDerivAt_Ederiv (hc _))
  · exact hi.integral_prod_right.const_mul _
  · exact gi.integral_prod_right
  · exact gi
  · exact hi

end Optimal

namespace Action.Energy

lemma Cost.page_of_time (h : Cost σ w 0 u a) (g : Cost σ w 0 (Ederiv 0 u) a)
    (hw : w.Wide) (ht : Ev (t ∈ w.I)) : Page σ t u a := by
  have e : Ev (slice t u ^ 2 ≤ 5 * w.fee 0 u ^ 2 + w.fee 0 (Ederiv 0 u) ^ 2) := by
    filter_upwards [hw, ht, h.sm, g.sm] with _ hw ht hu hg
    exact trace_slice hw ht (fun _ => (hu _).of_le (by decide)) hg.continuous
  cases σ
  · exact ⟨h.sm, show slice t u ≲ a by ugrow [e, h.ample, g.ample]⟩
  · exact ⟨h.sm, show slice t u ≺₀ a by ugrow [e, h.small, g.small]⟩

lemma Cost.page (h : Cost σ w 1 u a)
    (hw : w.Wide) (ht : Ev (t ∈ w.I)) : Page σ t u a :=
  (h.down (Nat.zero_le _)).page_of_time (h.deriv 0) hw ht

lemma Cost.of_slice (hu : Smooth u) (hw : w.Short) (hw' : Ev (w.l ≤ w.r))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ w.I) → σ.rel (slice t u) a) :
    Cost σ w 0 u a := by
  have g : Ev (∃ t ∈ w.I, w.fee 0 u ^ 2 ≤ (w.r - w.l) * slice t u ^ 2) := by
    filter_upwards [hu, hw'] with _ hu hw
    have hc : Continuous (fun t => slice t u ^ 2) := (continuous_slice hu.continuous).pow 2
    obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hw) hc.continuousOn
    refine ⟨t, ht, ?_⟩
    rw [Box.fee, box_slice hu.continuous]
    have p : (∫ s in Icc w.l w.r, slice s u ^ 2) ≤ ∫ _ in Icc w.l w.r, slice t u ^ 2 :=
      integral_mono_ae hc.integrableOn_Icc (integrable_const _)
        ((ae_restrict_mem measurableSet_Icc).mono m)
    rwa [setIntegral_const, Real.volume_real_Icc_of_le hw, smul_eq_mul] at p
  obtain ⟨t, pt⟩ := ev_exists.mp g
  obtain ⟨ht, e⟩ := ev_and.mp pt
  refine ⟨hu, (hs t ht).pre ?_⟩
  unfold Box.Short at hw
  ugrow [e, hw]

lemma Cost.of_page (hw : w.Short) (hw' : Ev (w.l ≤ w.r))
    (h : ∀ t : Hy ℝ, Ev (t ∈ w.I) → Page σ t u a) : Cost σ w 0 u a :=
  Cost.of_slice (h w.l (hw'.mono fun hw => ⟨le_rfl, hw⟩)).sm hw hw' fun t ht => (h t ht).fee

end Action.Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
