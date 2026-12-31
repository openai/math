module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Core
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Test functions and elementary distributional algebra

A distribution is represented by a sequence of smooth functions,
with equivalence exactly when the difference tends weakly to zero locally. The algebra
below supports pointwise additions, linear operations and differentiation as well as
pairing identities. Also a partition of unity principle (`cutoff_induction`,
`Test.induction`) and uniqueness of the smooth value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

instance : tail.NeBot := by unfold tail; infer_instance

section Conv
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  {s t : Sq α} {x y : α}

theorem Conv.tendsto (h : Conv s x) : Tendsto @s tail (𝓝 x) := h

theorem Conv.const (x : α) : Conv x x := tendsto_const_nhds

theorem Conv.unique [T2Space α] (h : Conv s x) (g : Conv s y) : x = y :=
  tendsto_nhds_unique h g

theorem Conv.sqlim_eq [T2Space α] [Nonempty α] (h : Conv s x) : sqlim s = x :=
  h.tendsto.limUnder_eq

theorem Conv.congr (h : Conv s x) (e : ∀ [RIdx], s = t) : Conv t x :=
  h.tendsto.congr' (Eventually.of_forall @e)

theorem Conv.map (h : Conv s x) {f : α → β} (g : ContinuousAt f x) :
    Conv (f s) (f x) := g.tendsto.comp h

theorem Conv.add [Add α] [ContinuousAdd α] (h : Conv s x) (g : Conv t y) :
    Conv (s + t) (x + y) := h.tendsto.add g

theorem Conv.sub [Sub α] [ContinuousSub α] (h : Conv s x) (g : Conv t y) :
    Conv (s - t) (x - y) := h.tendsto.sub g

theorem Conv.neg [Neg α] [ContinuousNeg α] (h : Conv s x) :
    Conv (-s) (-x) := h.tendsto.neg

end Conv

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ## Smooth germs -/

section

variable {x : E} {f g : E → F}

theorem Sm.eventually (h : Sm f x) : ∀ᶠ y in 𝓝 x, Sm f y :=
  eventually_eventually_nhds.mpr h

theorem Sm.cd (h : Sm f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h

theorem Sm.congr (h : Sm f x) (e : g =ᶠ[𝓝 x] f) : Sm g x := by
  filter_upwards [h, eventually_eventually_nhds.mpr e] with y hy ey
  exact hy.congr_of_eventuallyEq ey

theorem Sm.const (a : F) : Sm (fun _ => a) x :=
  .of_forall fun _ => contDiffAt_const

theorem Sm.zero : Sm (0 : E → F) x := Sm.const 0

theorem Sm.comp {g : F → G} (hg : Sm g (f x)) (hf : Sm f x) : Sm (g ∘ f) x :=
  ((hf.cd.continuousAt.tendsto.eventually hg).and hf).mono fun _ h =>
    h.1.comp _ h.2

theorem Sm.add (hf : Sm f x) (hg : Sm g x) : Sm (f + g) x :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem Sm.sub (hf : Sm f x) (hg : Sm g x) : Sm (f - g) x :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem Sm.neg (hf : Sm f x) : Sm (-f) x :=
  hf.mono fun _ h => h.neg

theorem Sm.clm_apply {L : E → F →L[ℝ] G} (hL : Sm L x) (hf : Sm f x) :
    Sm (fun y => L y (f y)) x :=
  (hL.and hf).mono fun _ h => h.1.clm_apply h.2

theorem Sm.fderiv (hf : Sm f x) : Sm (fderiv ℝ f) x :=
  hf.mono fun _ h => h.fderiv_right (by simp)

variable {u v : Sq (E → F)}

theorem Sm.reps (hf : Sm f x) : Reps f x :=
  hf.mono fun _ h _ => h

theorem Reps.sm (h : Reps u x) [RIdx] : Sm u x :=
  h.mono fun _ h => h

theorem Reps.cd (h : Reps u x) [RIdx] : ContDiffAt ℝ ∞ u x :=
  h.sm.cd

theorem Reps.eventually (h : Reps u x) : ∀ᶠ y in 𝓝 x, Reps u y :=
  eventually_eventually_nhds.mpr h

theorem Reps.congr (h : Reps u x) (e : ∀ᶠ y in 𝓝 x, ∀ [RIdx], v y = u y) : Reps v x := by
  filter_upwards [h, eventually_eventually_nhds.mpr e] with y hy ey i
  exact hy.congr_of_eventuallyEq (ey.mono fun _ h => h)

theorem Reps.zero : Reps (F := F) 0 x := Sm.zero.reps

theorem Reps.add (hu : Reps u x) (hv : Reps v x) : Reps (u + v) x :=
  (hu.and hv).mono fun _ h _ => h.1.add h.2

theorem Reps.sub (hu : Reps u x) (hv : Reps v x) : Reps (u - v) x :=
  (hu.and hv).mono fun _ h _ => h.1.sub h.2

theorem Reps.neg (hu : Reps u x) : Reps (-u) x :=
  hu.mono fun _ h _ => h.neg

theorem Reps.clm_apply {L : Sq (E → F →L[ℝ] G)} (hL : Reps L x) (hu : Reps u x) :
    Reps (fun y => L y (u y)) x :=
  (hL.and hu).mono fun _ h _ => h.1.clm_apply h.2

theorem Reps.fderiv (hu : Reps u x) : Reps (fderiv ℝ u) x :=
  hu.mono fun _ h _ => h.fderiv_right (by simp)

theorem Reps.comp {v : Sq (F → G)} (hv : Reps v (f x)) (hf : Sm f x) :
    Reps (v ∘ f) x :=
  ((hf.cd.continuousAt.tendsto.eventually hv).and hf).mono fun _ h _ => h.1.comp _ h.2

end

/-! ## Test algebra -/

section Test

variable {a b : E → F} {s t : Set E}

theorem Test.mono (ha : Test a s) (h : s ⊆ t) : Test a t :=
  ⟨ha.cd, ha.compact, ha.support.trans h⟩

theorem Test.tsupp (ha : Test a s) : Test a (tsupport a) :=
  ⟨ha.cd, ha.compact, Subset.rfl⟩

theorem Test.sm (ha : Test a s) {x : E} : Sm a x :=
  .of_forall fun _ => ha.cd.contDiffAt

theorem Test.of_compact (hs : IsCompact s) (h : Function.support a ⊆ s)
    (ha : ∀ x ∈ s, ContDiffAt ℝ ∞ a x) : Test a s := by
  have h' : tsupport a ⊆ s := closure_minimal h hs.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), .of_support_subset_isCompact hs h, h'⟩
  by_cases hx : x ∈ s
  · exact ha x hx
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@h' x) hx))

theorem Test.of_map (ha : Test a s) {b : E → G}
    (h : ∀ x, a x = 0 → b x = 0)
    (hb : ∀ x ∈ s, ContDiffAt ℝ ∞ b x) : Test b s := by
  have hs : Function.support b ⊆ Function.support a := fun x => mt (h x)
  exact (Test.of_compact ha.compact (hs.trans (subset_tsupport _))
    fun x hx => hb x (ha.support hx)).mono ha.support

theorem Test.zero : Test (0 : E → F) s :=
  ⟨contDiff_const, .zero, by rw [tsupport_zero]; exact empty_subset _⟩

theorem Test.add (ha : Test a s) (hb : Test b s) : Test (a + b) s :=
  ⟨ha.cd.add hb.cd, ha.compact.add hb.compact,
    (tsupport_add _ _).trans (union_subset ha.support hb.support)⟩

theorem Test.sub (ha : Test a s) (hb : Test b s) : Test (a - b) s :=
  ⟨ha.cd.sub hb.cd, ha.compact.sub hb.compact,
    (tsupport_sub _ _).trans (union_subset ha.support hb.support)⟩

theorem Test.neg (ha : Test a s) : Test (-a) s :=
  ⟨ha.cd.neg, ha.compact.neg, (tsupport_neg a).subset.trans ha.support⟩

theorem Test.const_smul (ha : Test a s) (r : ℝ) : Test (r • a) s :=
  ha.of_map (fun _ h => by rw [Pi.smul_apply, h, smul_zero])
    fun _ _ => contDiffAt_const.smul ha.sm.cd

theorem Test.smul_left (ha : Test a s) {c : E → ℝ} (hc : ∀ x ∈ s, Sm c x) :
    Test (fun x => c x • a x) s :=
  ha.of_map (fun _ h => by simp only [h, smul_zero])
    fun x hx => (hc x hx).cd.smul ha.sm.cd

theorem Test.smul_right {c : E → ℝ} (hc : Test c s) (ha : ∀ x ∈ s, Sm a x) :
    Test (fun x => c x • a x) s :=
  hc.of_map (fun _ h => by simp only [h, zero_smul])
    fun x hx => hc.sm.cd.smul (ha x hx).cd

theorem Test.clm (ha : Test a s) (L : F →L[ℝ] G) :
    Test (fun x => L (a x)) s :=
  ha.of_map (fun _ h => by simp only [h, map_zero])
    fun x _ => L.contDiff.contDiffAt.comp x ha.sm.cd

theorem Test.clm_apply {a : E → F →L[ℝ] G} (ha : Test a s) {g : E → F}
    (hg : ∀ x ∈ s, Sm g x) : Test (fun x => a x (g x)) s :=
  ha.of_map (fun _ h => by simp only [h, zero_apply])
    fun x hx => ha.sm.cd.clm_apply (hg x hx).cd

theorem Test.clm_comp {a : E → F →L[ℝ] G} (ha : Test a s) {g : E → H →L[ℝ] F}
    (hg : ∀ x ∈ s, Sm g x) : Test (fun x => (a x).comp (g x)) s :=
  ha.of_map (fun _ h => by simp only [h, ContinuousLinearMap.zero_comp])
    fun x hx => ha.sm.cd.clm_comp (hg x hx).cd

theorem Test.post {a : E → F →L[ℝ] G} (ha : Test a s) (L : G →L[ℝ] H) :
    Test (fun x => L.comp (a x)) s :=
  ha.of_map (fun _ h => by simp only [h, ContinuousLinearMap.comp_zero])
    fun _ _ => contDiffAt_const.clm_comp ha.sm.cd

theorem Test.fderiv (ha : Test a s) : Test (fderiv ℝ a) s := by
  refine Test.mono ?_ ha.support
  exact .of_compact ha.compact
    ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ)) fun _ _ => ha.sm.fderiv.cd

end Test

section Cut
variable {s K : Set E}

private theorem Test.mul_smooth {f g : E → ℝ} (hf : Test f s)
    (hg : ContDiff ℝ ∞ g) : Test (f * g) s :=
  hf.smul_right (fun _ _ => .of_forall fun _ => hg.contDiffAt)

variable [FiniteDimensional ℝ E]

theorem exists_bump {x : E} (hs : s ∈ 𝓝 x) :
    ∃ f : E → ℝ, Test f s ∧ f =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let f : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨f, ⟨f.contDiff, f.hasCompactSupport, f.tsupport_eq.subset.trans hr'⟩,
    f.eventuallyEq_one⟩

/-- Partition argument without keeping the sum. A property of bumps closed under
addition, true for all sufficiently localized bumps, is true of a cutoff near a compact. -/
theorem cutoff_induction {P : (E → ℝ) → Prop} (hK : IsCompact K) (hz : P 0)
    (ha : ∀ ⦃f g⦄, Test f univ → Test g univ → P f → P g → P (f + g))
    (hl : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ f, Test f s → P f) :
    ∃ f, Test f univ ∧ (∀ x ∈ K, f =ᶠ[𝓝 x] 1) ∧ P f := by
  let q (t : Set E) := ∃ f, Test f univ ∧ (∀ x ∈ t, f =ᶠ[𝓝 x] 1) ∧
    ∀ c, ContDiff ℝ ∞ c → P (f * c)
  suffices q K by
    obtain ⟨f, hf, ef, pf⟩ := this
    exact ⟨f, hf, ef, by simpa only [mul_one] using pf 1 contDiff_const⟩
  refine hK.induction_on (p := q) ?_ ?_ ?_ ?_
  · refine ⟨0, .zero, fun _ h => h.elim, fun c _ => ?_⟩
    rwa [zero_mul]
  · rintro _ _ h ⟨f, hf, ef, pf⟩
    exact ⟨f, hf, fun x hx => ef x (h hx), pf⟩
  · rintro _ _ ⟨f, hf, ef, pf⟩ ⟨g, hg, eg, pg⟩
    have h : ContDiff ℝ ∞ (1 - f) := contDiff_const.sub hf.cd
    refine ⟨f + g * (1 - f), hf.add (hg.mul_smooth h), ?_, ?_⟩
    · rintro x (hx|hx)
      · filter_upwards [ef x hx] with y hy
        rw [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hy, sub_self, mul_zero, add_zero]
      · filter_upwards [eg x hx] with y hy
        rw [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hy, Pi.one_apply, one_mul,
          add_sub_cancel]
    · intro c hc
      rw [add_mul, mul_assoc]
      exact ha (hf.mul_smooth hc) (hg.mul_smooth (h.mul hc)) (pf _ hc) (pg _ (h.mul hc))
  · intro x hx
    obtain ⟨s, hs, hs'⟩ := hl x hx
    obtain ⟨f, hf, ef⟩ := exists_bump hs
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr ef),
      f, hf.mono (subset_univ _), fun _ h => h, fun c hc => hs' _ (hf.mul_smooth hc)⟩

theorem exists_cutoff (hK : IsCompact K) (hs : ∀ x ∈ K, s ∈ 𝓝 x) :
    ∃ f : E → ℝ, Test f s ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] 1 := by
  obtain ⟨f, _, ef, pf⟩ := cutoff_induction (P := fun f => Test f s) hK .zero
    (fun _ _ _ _ => Test.add)
    (fun x hx => ⟨s, hs x hx, fun _ h => h⟩)
  exact ⟨f, pf, ef⟩

/-- Partition principle for additive properties of test functions. -/
theorem Test.induction {P : (E → F) → Prop} {a : E → F} (ha : Test a s)
    (hz : P 0) (hp : ∀ ⦃f g⦄, Test f s → Test g s → P f → P g → P (f + g))
    (hl : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ f, Test f t → P f) : P a := by
  let r (c : E → ℝ) : E → F := fun x => c x • a x
  suffices ∃ c, Test c univ ∧ (∀ x ∈ tsupport a, c =ᶠ[𝓝 x] 1) ∧ P (r c) by
    obtain ⟨c, -, ec, pc⟩ := this
    have e : r c = a := by
      funext x
      by_cases h : a x = 0
      · simp only [r, h, smul_zero]
      · have hc : c x = 1 := (ec x (subset_tsupport _ h)).self_of_nhds
        simp only [r, hc, one_smul]
    rwa [e] at pc
  refine cutoff_induction ha.compact ?_ ?_ ?_
  · simpa only [r, Pi.zero_apply, zero_smul]
  · intro f g hf hg pf pg
    have e : r (f + g) = r f + r g := funext fun _ => add_smul ..
    rw [e]
    exact hp (ha.smul_left fun _ _ => hf.sm) (ha.smul_left fun _ _ => hg.sm) pf pg
  · intro x hx
    obtain ⟨t, ht, ht'⟩ := hl x (ha.support hx)
    exact ⟨t, ht, fun c hc => ht' _ (hc.smul_right fun _ _ => ha.sm)⟩
end Cut

/-! ## Pairing with smooth functions -/

variable [MeasureSpace E]

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → F) (a : E → F →L[ℝ] G)

theorem eval_zero : eval (G := G) f 0 = 0 := integral_zero _ _

theorem eval_neg : eval f (-a) = -eval f a := integral_neg _

theorem eval_smul (r : ℝ) : eval f (r • a) = r • eval f a :=
  integral_smul r _

theorem eval_clm_apply (L : E → F →L[ℝ] G) (b : E → G →L[ℝ] H) :
    eval (fun x => L x (f x)) b = eval f (fun x => (b x).comp (L x)) := rfl

theorem zero_eval : eval 0 a = 0 := by
  simp only [eval, Pi.zero_apply, map_zero, integral_zero]

theorem neg_eval : eval (-f) a = -eval f a := by
  simp only [eval, Pi.neg_apply, map_neg, integral_neg]

end

theorem eval_congr {f g : E → F} {a : E → F →L[ℝ] G} {s : Set E}
    (h : EqOn f g s) (ha : Test a s) : eval f a = eval g a := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : a x = 0
  · simp only [hx, zero_apply]
  · exact congrArg (a x) (h (ha.support (subset_tsupport _ hx)))

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem Test.integrable {a : E → F} {s} (ha : Test a s) : Integrable a :=
  ha.cd.continuous.integrable_of_hasCompactSupport ha.compact

section Eval

variable {f g : E → F} {a b : E → F →L[ℝ] G} {s : Set E}

theorem eval_add (hf : ∀ x ∈ s, Sm f x) (ha : Test a s) (hb : Test b s) :
    eval f (a + b) = eval f a + eval f b :=
  integral_add (ha.clm_apply hf).integrable (hb.clm_apply hf).integrable

theorem add_eval (hf : ∀ x ∈ s, Sm f x) (hg : ∀ x ∈ s, Sm g x) (ha : Test a s) :
    eval (f + g) a = eval f a + eval g a := by
  simp only [eval, Pi.add_apply, map_add]
  exact integral_add (ha.clm_apply hf).integrable (ha.clm_apply hg).integrable

theorem sub_eval (hf : ∀ x ∈ s, Sm f x) (hg : ∀ x ∈ s, Sm g x) (ha : Test a s) :
    eval (f - g) a = eval f a - eval g a := by
  simp only [eval, Pi.sub_apply, map_sub]
  exact integral_sub (ha.clm_apply hf).integrable (ha.clm_apply hg).integrable

theorem eval_post [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] (hf : ∀ x ∈ s, Sm f x)
    (ha : Test a s) (L : G →L[ℝ] H) :
    eval f (fun x => L.comp (a x)) = L (eval f a) :=
  L.integral_comp_comm (ha.clm_apply hf).integrable

theorem fderiv_apply_eval [FiniteDimensional ℝ E] (hf : ∀ x ∈ s, Sm f x)
    (ha : Test a s) (v : E) :
    eval (fun x => fderiv ℝ f x v) a = -eval f (fun x => fderiv ℝ a x v) := by
  refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (f := a) (g := f) (B := .id ℝ _) (v := v) ?_ ?_ ?_ ?_ ?_
  · exact ((ha.fderiv.clm_apply fun _ _ => Sm.const v).clm_apply hf).integrable
  · exact (ha.clm_apply fun x hx => (hf x hx).fderiv.clm_apply (Sm.const v)).integrable
  · exact (ha.clm_apply hf).integrable
  · exact fun _ _ => ha.sm.cd.differentiableAt (by simp)
  · exact fun x hx => (hf x (ha.support hx)).cd.differentiableAt (by simp)

end Eval

theorem exists_frame (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ (n : ℕ) (e : Fin n → F) (l : Fin n → F →L[ℝ] ℝ),
      ∀ x, ∑ i, l i x • e i = x :=
  let b := Module.finBasis ℝ F
  ⟨_, b, fun i => LinearMap.toContinuousLinearMap (b.coord i), b.sum_repr⟩

theorem ext_dual [FiniteDimensional ℝ F] {x y : F}
    (h : ∀ l : F →L[ℝ] ℝ, l x = l y) : x = y := by
  obtain ⟨_, e, l, r⟩ := exists_frame F
  rw [← r x, ← r y]
  exact Finset.sum_congr rfl fun i _ => by rw [h (l i)]

theorem exists_conv_dual [FiniteDimensional ℝ F] {s : Sq F}
    (h : ∀ l : F →L[ℝ] ℝ, ∃ y, Conv (l s) y) : ∃ x, Conv s x := by
  obtain ⟨_, e, l, r⟩ := exists_frame F
  choose y hy using fun i => h (l i)
  refine ⟨∑ i, y i • e i, Conv.congr (s := ∑ i, l i s • e i) ?_ (r _)⟩
  exact tendsto_finsetSum _ fun i _ => (hy i).tendsto.smul tendsto_const_nhds

/-! ## Weak -/

variable {x : E} {s : Set E} {u v w : Sq (E → F)} {a b : E → F →L[ℝ] G}

section
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem Sm.weak {f : E → F} (h : Sm f x) : Weak f x :=
  ⟨h.reps, univ, univ_mem, fun _ _ => ⟨_, .const _⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pair_const (f : E → F) (a : E → F →L[ℝ] G) :
    pair f a = eval f a :=
  (Conv.const _).sqlim_eq

theorem Weak.zero : Weak (F := F) 0 x := Sm.zero.weak

theorem Weak.eventually (h : Weak u x) : ∀ᶠ y in 𝓝 x, Weak u y := by
  obtain ⟨r, s, hs, hs'⟩ := h
  exact (r.eventually.and (eventually_eventually_nhds.mpr hs)).mono fun _ hy =>
    ⟨hy.1, s, hy.2, hs'⟩

theorem Weak.congr (h : Weak u x) (e : ∀ᶠ y in 𝓝 x, ∀ [RIdx], v y = u y) : Weak v x := by
  obtain ⟨r, s, hs, hs'⟩ := h
  refine ⟨r.congr e, _, inter_mem hs e, fun a ha => ?_⟩
  obtain ⟨z, hz⟩ := hs' a (ha.mono inter_subset_left)
  exact ⟨z, hz.congr (eval_congr (fun _ hy => hy.2) ha).symm⟩

theorem Weak.neg (h : Weak u x) : Weak (-u) x := by
  obtain ⟨r, s, hs, hs'⟩ := h
  refine ⟨r.neg, s, hs, fun a ha => ?_⟩
  obtain ⟨z, hz⟩ := hs' a ha
  exact ⟨_, hz.neg.congr (neg_eval _ _).symm⟩

end

variable [FiniteDimensional ℝ E]

private theorem conv_real {a : E → F →L[ℝ] ℝ} (h : ∀ x ∈ s, Weak u x)
    (ha : Test a s) : ∃ z, Conv (eval u a) z := by
  refine ha.induction (P := fun a => ∃ z, Conv (eval u a) z) ?_ ?_ (fun x hx => (h x hx).localConv)
  · exact ⟨0, (Conv.const _).congr (eval_zero _).symm⟩
  · rintro f g hf hg ⟨_, h1⟩ ⟨_, h2⟩
    exact ⟨_, (h1.add h2).congr (eval_add (fun x hx => (h x hx).reps.sm) hf hg).symm⟩

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]

/-- Weak convergence applies to any test with values in `F →L G`. -/
theorem conv_pair (h : ∀ x ∈ s, Weak u x) (ha : Test a s) :
    Conv (eval u a) (pair u a) := by
  suffices ∃ z, Conv (eval u a) z by
    obtain ⟨z, hz⟩ := this
    rwa [show pair u a = z from hz.sqlim_eq]
  refine exists_conv_dual fun L => ?_
  obtain ⟨z, hz⟩ := conv_real h (ha.post L)
  exact ⟨z, hz.congr (eval_post (fun x hx => (h x hx).reps.sm) ha L)⟩

theorem pair_add (h : ∀ x ∈ s, Weak u x) (ha : Test a s) (hb : Test b s) :
    pair u (a + b) = pair u a + pair u b :=
  ((conv_pair h ha).add (conv_pair h hb)).congr
    (eval_add (fun x hx => (h x hx).reps.sm) ha hb).symm |>.sqlim_eq

theorem pair_smul (h : ∀ x ∈ s, Weak u x) (ha : Test a s) (c : ℝ) :
    pair u (c • a) = c • pair u a :=
  ((conv_pair h ha).map (f := (c • ·)) (continuousAt_const.smul continuousAt_id)).congr
    (eval_smul _ _ _).symm |>.sqlim_eq

theorem pair_post (h : ∀ x ∈ s, Weak u x) (ha : Test a s) (L : G →L[ℝ] H) :
    pair u (fun x => L.comp (a x)) = L (pair u a) :=
  ((conv_pair h ha).map L.continuous.continuousAt).congr
    (eval_post (fun x hx => (h x hx).reps.sm) ha L).symm |>.sqlim_eq

private theorem conv_add_pair (h : ∀ x ∈ s, Weak u x) (g : ∀ x ∈ s, Weak v x)
    (ha : Test a s) : Conv (eval (u + v) a) (pair u a + pair v a) :=
  ((conv_pair h ha).add (conv_pair g ha)).congr
    (add_eval (fun x hx => (h x hx).reps.sm) (fun x hx => (g x hx).reps.sm) ha).symm

theorem add_pair (h : ∀ x ∈ s, Weak u x) (g : ∀ x ∈ s, Weak v x) (ha : Test a s) :
    pair (u + v) a = pair u a + pair v a :=
  (conv_add_pair h g ha).sqlim_eq

theorem neg_pair (h : ∀ x ∈ s, Weak u x) (ha : Test a s) : pair (-u) a = -pair u a :=
  ((conv_pair h ha).neg.congr (neg_eval _ _).symm).sqlim_eq

theorem sub_pair (h : ∀ x ∈ s, Weak u x) (g : ∀ x ∈ s, Weak v x) (ha : Test a s) :
    pair (u - v) a = pair u a - pair v a :=
  ((conv_pair h ha).sub (conv_pair g ha)).congr
    (sub_eval (fun x hx => (h x hx).reps.sm) (fun x hx => (g x hx).reps.sm) ha).symm |>.sqlim_eq

theorem Weak.add (h : Weak u x) (g : Weak v x) : Weak (u + v) x :=
  ⟨h.reps.add g.reps, _, h.eventually.and g.eventually,
    fun _ ha => ⟨_, conv_add_pair (fun _ hy => hy.1) (fun _ hy => hy.2) ha⟩⟩

theorem Weak.sub (h : Weak u x) (g : Weak v x) : Weak (u - v) x := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

section
omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

theorem zero_pair (a : E → F →L[ℝ] G) : pair 0 a = 0 :=
  (pair_const _ _).trans (zero_eval a)

theorem pair_zero (u : Sq (E → F)) : pair (G := G) u 0 = 0 :=
  ((Conv.const 0).congr (eval_zero _).symm).sqlim_eq

theorem clm_apply_pair (u : Sq (E → F)) (L : E → F →L[ℝ] G)
    (b : E → G →L[ℝ] H) :
    pair (fun x => L x (u x)) b = pair u (fun x => (b x).comp (L x)) := rfl

end

omit [FiniteDimensional ℝ G] in
theorem Weak.clm_apply (h : Weak u x) {L : E → F →L[ℝ] G} (hL : Sm L x) :
    Weak (fun y => L y (u y)) x := by
  refine ⟨hL.reps.clm_apply h.reps, _, h.eventually.and hL.eventually, fun a ha => ?_⟩
  have hb := ha.clm_comp (g := L) fun _ hy => hy.2
  exact ⟨_, (conv_pair (u := u) (fun _ hy => hy.1) hb).congr
    (eval_clm_apply _ _ _).symm⟩

omit [FiniteDimensional ℝ G] in
theorem Weak.clm (h : Weak u x) (L : F →L[ℝ] G) :
    Weak (fun y => L (u y)) x := h.clm_apply (Sm.const L)

private theorem conv_fderiv_apply_pair (h : ∀ x ∈ s, Weak u x) (ha : Test a s) (v : E) :
    Conv (eval (fun x => fderiv ℝ u x v) a) (-pair u (fun x => fderiv ℝ a x v)) :=
  (conv_pair h (ha.fderiv.clm_apply fun _ _ => Sm.const v)).neg.congr
    (fderiv_apply_eval (fun x hx => (h x hx).reps.sm) ha v).symm

theorem fderiv_apply_pair (h : ∀ x ∈ s, Weak u x) (ha : Test a s) (v : E) :
    pair (fun x => fderiv ℝ u x v) a = -pair u (fun x => fderiv ℝ a x v) :=
  (conv_fderiv_apply_pair h ha v).sqlim_eq

theorem Weak.fderiv_apply (h : Weak u x) (v : E) :
    Weak (fun y => fderiv ℝ u y v) x :=
  ⟨h.reps.fderiv.clm_apply (Sm.const v).reps, _, h.eventually,
    fun _ ha => ⟨_, conv_fderiv_apply_pair (fun _ => id) ha v⟩⟩

/-! ## Equality modulo distribution -/

variable {u' v' : Sq (E → F)}

section
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E]

theorem Same.eventually (h : u =ᵈ[x] v) : ∀ᶠ y in 𝓝 x, u =ᵈ[y] v := by
  obtain ⟨r, s, hs, hs'⟩ := h
  exact (r.eventually.and (eventually_eventually_nhds.mpr hs)).mono fun _ hy =>
    ⟨hy.1, s, hy.2, hs'⟩

theorem Same.weak_sub (h : u =ᵈ[x] v) : Weak (u - v) x := by
  obtain ⟨r, s, hs, hs'⟩ := h
  exact ⟨r, s, hs, fun a ha => ⟨0, hs' a ha⟩⟩

theorem Same.congr_sub (h : u =ᵈ[x] v)
    (e : ∀ᶠ y in 𝓝 x, ∀ [RIdx], u' y - v' y = u y - v y) : u' =ᵈ[x] v' := by
  obtain ⟨r, s, hs, hs'⟩ := h
  exact ⟨r.congr e, _, inter_mem hs e, fun a ha =>
    (hs' a (ha.mono inter_subset_left)).congr (eval_congr (fun _ hy => hy.2) ha).symm⟩

theorem same_iff_sub : u =ᵈ[x] v ↔ u - v =ᵈ[x] 0 :=
  ⟨fun h => h.congr_sub (.of_forall fun _ _ => sub_zero _),
   fun h => h.congr_sub (.of_forall fun _ _ => (sub_zero _).symm)⟩

alias ⟨Same.sub_null, Same.of_sub⟩ := same_iff_sub

theorem same_zero_iff : u =ᵈ[x] 0 ↔ Reps u x ∧
    ∃ s ∈ 𝓝 x, ∀ a : E → F →L[ℝ] ℝ, Test a s → Conv (eval u a) 0 := by
  have e : u =ᵈ[x] 0 ↔ Reps (u - 0) x ∧
      ∃ s ∈ 𝓝 x, ∀ a : E → F →L[ℝ] ℝ, Test a s → Conv (eval (u - 0) a) 0 :=
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  simpa only [sub_zero] using e

@[refl] theorem Same.refl (u : Sq (E → F)) : u =ᵈ[x] u := by
  rw [same_iff_sub, same_zero_iff]
  simp only [sub_self]
  exact ⟨.zero, univ, univ_mem, fun _ _ => (Conv.const 0).congr (zero_eval _).symm⟩

theorem Same.rfl : u =ᵈ[x] u := .refl u

theorem Same.of_eq (e : ∀ᶠ y in 𝓝 x, ∀ [RIdx], u y = v y) : u =ᵈ[x] v :=
  (Same.refl v).congr_sub (e.mono fun _ h _ => congrArg (· - _) h)

theorem Same.of_forall (e : ∀ [RIdx], ∀ y, u y = v y) : u =ᵈ[x] v :=
  .of_eq (.of_forall fun y _ => e y)

@[symm] theorem Same.symm (h : u =ᵈ[x] v) : v =ᵈ[x] u := by
  obtain ⟨r, s, hs, hs'⟩ := h
  suffices -(u - v) =ᵈ[x] 0 from this.congr_sub (.of_forall fun y _ => by
    change _ = -(u y - v y) - 0
    rw [sub_zero, neg_sub])
  rw [same_zero_iff]
  refine ⟨r.neg, s, hs, fun a ha => ?_⟩
  have hc := (hs' a ha).neg
  rw [neg_zero] at hc
  exact hc.congr (neg_eval _ _).symm

theorem Same.neg (h : u =ᵈ[x] v) : -u =ᵈ[x] -v :=
  h.symm.congr_sub (.of_forall fun y _ => neg_sub_neg (u y) (v y))

theorem Same.reps (h : u =ᵈ[x] v) (g : Reps v x) : Reps u x :=
  (h.reps_sub.add g).congr (.of_forall fun y _ => (sub_add_cancel (u y) _).symm)

end

private theorem sub_pair_zero_real {a : E → F →L[ℝ] ℝ}
    (h : ∀ x ∈ s, u =ᵈ[x] v) (ha : Test a s) : pair (u - v) a = 0 := by
  refine ha.induction (P := fun a => pair (u - v) a = 0) (pair_zero _) ?_ ?_
  · intro f g hf hg pf pg
    rw [pair_add (fun x hx => (h x hx).weak_sub) hf hg, pf, pg, add_zero]
  · intro x hx
    obtain ⟨t, ht, ht'⟩ := (h x hx).localConv
    exact ⟨t, ht, fun a ha => (ht' a ha).sqlim_eq⟩

theorem sub_pair_zero (h : ∀ x ∈ s, u =ᵈ[x] v) (ha : Test a s) : pair (u - v) a = 0 :=
  ext_dual fun L => by
    rw [map_zero, ← pair_post (fun x hx => (h x hx).weak_sub) ha L]
    exact sub_pair_zero_real h (ha.post L)

theorem Same.weak (h : u =ᵈ[x] v) (g : Weak v x) : Weak u x :=
  (h.weak_sub.add g).congr (.of_forall fun y _ => (sub_add_cancel (u y) _).symm)

theorem Same.weak_zero (h : u =ᵈ[x] 0) : Weak u x :=
  h.weak .zero

theorem pair_congr (h : ∀ x ∈ s, u =ᵈ[x] v) (g : ∀ x ∈ s, Weak v x)
    (ha : Test a s) : pair u a = pair v a := by
  rw [← sub_eq_zero, ← sub_pair (fun x hx => (h x hx).weak (g x hx)) g ha]
  exact sub_pair_zero h ha

theorem pair_eq_zero (h : ∀ x ∈ s, u =ᵈ[x] 0) (ha : Test a s) : pair u a = 0 :=
  (pair_congr h (fun _ _ => .zero) ha).trans (zero_pair a)

theorem Same.of_pair_eq_zero (hs : s ∈ 𝓝 x) (h : Weak u x)
    (eq : ∀ a : E → F →L[ℝ] ℝ, Test a s → pair u a = 0) : u =ᵈ[x] 0 := by
  refine same_zero_iff.mpr ⟨h.reps, _, inter_mem hs h.eventually, fun a ha => ?_⟩
  rw [← eq a (ha.mono inter_subset_left)]
  exact conv_pair (fun _ hy => hy.2) ha

theorem Same.of_pair (hs : s ∈ 𝓝 x) (h : Weak u x) (g : Weak v x)
    (eq : ∀ a : E → F →L[ℝ] ℝ, Test a s → pair u a = pair v a) : u =ᵈ[x] v := by
  apply Same.of_sub
  refine .of_pair_eq_zero (inter_mem hs (inter_mem h.eventually g.eventually)) (h.sub g) ?_
  intro a ha
  rw [sub_pair (fun _ hy => hy.2.1) (fun _ hy => hy.2.2) ha,
    eq a (ha.mono inter_subset_left), sub_self]

theorem Same.add (h : u =ᵈ[x] v) (g : u' =ᵈ[x] v') :
    u + u' =ᵈ[x] v + v' := by
  suffices u - v + (u' - v') =ᵈ[x] 0 from this.congr_sub (.of_forall fun y _ => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero]
    exact add_sub_add_comm ..)
  refine .of_pair_eq_zero (inter_mem h.eventually g.eventually) (h.weak_sub.add g.weak_sub) ?_
  intro a ha
  rw [add_pair (fun _ hy => hy.1.weak_sub) (fun _ hy => hy.2.weak_sub) ha,
    sub_pair_zero (fun _ hy => hy.1) ha, sub_pair_zero (fun _ hy => hy.2) ha, add_zero]

theorem Same.sub (h : u =ᵈ[x] v) (g : u' =ᵈ[x] v') :
    u - u' =ᵈ[x] v - v' := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem Same.trans (h : u =ᵈ[x] v) (g : v =ᵈ[x] w) : u =ᵈ[x] w :=
  (h.add g).congr_sub (.of_forall fun y _ => by
    rw [Pi.add_apply, Pi.add_apply, add_comm (v y) (w y), add_sub_add_right_eq_sub])

instance : Trans (Same (F := F) x) (Same x) (Same x) := ⟨Same.trans⟩

omit [FiniteDimensional ℝ G] in
theorem Same.clm_apply (h : u =ᵈ[x] v) {L : E → F →L[ℝ] G} (hL : Sm L x) :
    (fun y => L y (u y)) =ᵈ[x] (fun y => L y (v y)) := by
  suffices (fun y => L y ((u - v) y)) =ᵈ[x] 0 from
    this.congr_sub (.of_forall fun y _ => by rw [Pi.zero_apply, sub_zero, Pi.sub_apply, map_sub])
  refine .of_pair_eq_zero (inter_mem h.eventually hL.eventually) (h.weak_sub.clm_apply hL) ?_
  intro a ha
  rw [clm_apply_pair]
  exact sub_pair_zero (fun _ hy => hy.1) (ha.clm_comp fun _ hy => hy.2)

omit [FiniteDimensional ℝ G] in
theorem Same.clm (h : u =ᵈ[x] v) (L : F →L[ℝ] G) :
    (fun y => L (u y)) =ᵈ[x] (fun y => L (v y)) :=
  h.clm_apply (.const L)

theorem Same.fderiv_apply (h : u =ᵈ[x] v) (g : Reps v x) (e : E) :
    (fun y => fderiv ℝ u y e) =ᵈ[x] (fun y => fderiv ℝ v y e) := by
  suffices (fun y => fderiv ℝ (u - v) y e) =ᵈ[x] 0 by
    apply this.congr_sub
    filter_upwards [h.reps g, g] with y hu hv i
    rw [Pi.zero_apply, sub_zero, fderiv_sub (hu.differentiableAt (by simp))
      (hv.differentiableAt (by simp))]
    rfl
  refine .of_pair_eq_zero h.eventually (h.weak_sub.fderiv_apply e) ?_
  intro a ha
  rw [fderiv_apply_pair (fun _ hy => hy.weak_sub) ha,
    sub_pair_zero (fun _ hy => hy) (ha.fderiv.clm_apply fun _ _ => Sm.const e), neg_zero]

/-! ## Finite components -/

variable {ι : Type} {ijs : Finset ι}

theorem Weak.sum {f : Sq (ι → E → F)} (hf : ∀ i ∈ ijs, Weak (f i) x) :
    Weak (fun y => ∑ i ∈ ijs, f i y) x := by
  classical
  induction ijs using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Weak.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))

theorem Same.sum {f g : Sq (ι → E → F)} (h : ∀ i ∈ ijs, f i =ᵈ[x] g i) :
    (fun y => ∑ i ∈ ijs, f i y) =ᵈ[x] (fun y => ∑ i ∈ ijs, g i y) := by
  classical
  induction ijs using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Same.rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi)))

theorem clm_frame (G F : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ (n : ℕ) (e : Fin n → G) (C : Fin n → F →L[ℝ] G →L[ℝ] F),
      ∀ f : G →L[ℝ] F, ∑ i, C i (f (e i)) = f := by
  obtain ⟨n, e, l, r⟩ := exists_frame G
  refine ⟨n, e, fun i => ContinuousLinearMap.smulRightL ℝ G F (l i), fun f => ?_⟩
  ext x
  rw [sum_apply]
  change ∑ i, l i x • f (e i) = _
  simp_rw [← map_smul f]
  rw [← map_sum, r]

theorem Weak.of_apply {u : Sq (E → G →L[ℝ] F)}
    (h : ∀ y, Weak (fun z => u z y) x) : Weak u x := by
  obtain ⟨n, e, C, r⟩ := clm_frame G F
  have hw : Weak (fun z => ∑ i, C i (u z (e i))) x :=
    Weak.sum (f := fun i z => C i (u z (e i))) (fun i _ => (h (e i)).clm (C i))
  exact hw.congr (.of_forall fun _ _ => (r _).symm)

theorem Same.of_apply {u v : Sq (E → G →L[ℝ] F)}
    (h : ∀ y, (fun z => u z y) =ᵈ[x] (fun z => v z y)) : u =ᵈ[x] v := by
  obtain ⟨n, e, C, r⟩ := clm_frame G F
  have hw : (fun z => ∑ i, C i (u z (e i))) =ᵈ[x] (fun z => ∑ i, C i (v z (e i))) :=
    Same.sum (f := fun i z => C i (u z (e i))) (g := fun i z => C i (v z (e i)))
      (fun i _ => (h (e i)).clm (C i))
  simpa only [r] using hw

theorem Weak.fderiv (h : Weak u x) : Weak (fderiv ℝ u) x :=
  Weak.of_apply h.fderiv_apply

theorem Same.fderiv (h : u =ᵈ[x] v) (g : Reps v x) :
    fderiv ℝ u =ᵈ[x] fderiv ℝ v :=
  Same.of_apply (h.fderiv_apply g)

theorem Weak.of_dual [FiniteDimensional ℝ F] (h : ∀ l : F →L[ℝ] ℝ,
    Weak (fun z => l (u z)) x) : Weak u x := by
  obtain ⟨n, e, l, r⟩ := exists_frame F
  have hw : Weak (fun z => ∑ i, l i (u z) • e i) x :=
    Weak.sum (f := fun i z => l i (u z) • e i)
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  exact hw.congr (.of_forall fun _ _ => (r _).symm)

theorem Same.of_dual [FiniteDimensional ℝ F] (h : ∀ l : F →L[ℝ] ℝ,
    (fun z => l (u z)) =ᵈ[x] (fun z => l (v z))) : u =ᵈ[x] v := by
  obtain ⟨n, e, l, r⟩ := exists_frame F
  have hw : (fun z => ∑ i, l i (u z) • e i) =ᵈ[x] (fun z => ∑ i, l i (v z) • e i) :=
    Same.sum (f := fun i z => l i (u z) • e i) (g := fun i z => l i (v z) • e i)
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [r] using hw

/-! ## Smooth distributions and value -/

section

private theorem eq_zero_scalar {f : E → ℝ} (h : f =ᵈ[x] 0) : f x = 0 := by
  let s := {y | f =ᵈ[y] 0}
  have hf (y) (hy : y ∈ s) : Sm f y := by
    let : RIdx := default
    exact (Same.weak_zero hy).reps.sm
  obtain ⟨c, hc, ec⟩ := exists_bump (show s ∈ 𝓝 x from h.eventually)
  have hb : Test (fun y => (c y * c y) * f y) s :=
    (hc.mul_smooth hc.cd).smul_right hf
  let a (y : E) : ℝ →L[ℝ] ℝ := ((c y * c y) * f y) • 1
  have ha : Test a s := hb.smul_right (fun _ _ => Sm.const 1)
  have ht := ha.clm_apply hf
  have he : (∫ y, a y (f y)) = 0 := by
    change eval f a = 0
    rw [← pair_const]
    exact pair_eq_zero (fun _ => id) ha
  by_contra hn
  refine ne_of_gt (integral_pos_of_integrable_nonneg_nonzero (x := x)
    ht.cd.continuous ht.integrable ?_ ?_) he
  · intro y
    change 0 ≤ ((c y * c y) * f y) * f y
    rw [mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · change ((c x * c x) * f x) * f x ≠ 0
    rw [ec.self_of_nhds, Pi.one_apply, one_mul, one_mul]
    exact mul_ne_zero hn hn

theorem Same.eq [FiniteDimensional ℝ F] {f g : E → F} (h : f =ᵈ[x] g) : f x = g x :=
  ext_dual fun l =>
    let e := eq_zero_scalar (h.clm l).sub_null
    sub_eq_zero.mp e

theorem same_const_iff [FiniteDimensional ℝ F] {f g : E → F} :
    f =ᵈ[x] g ↔ f =ᶠ[𝓝 x] g :=
  ⟨fun h => h.eventually.mono fun _ hy => hy.eq,
   fun h => .of_eq (h.mono fun _ hy _ => hy)⟩

theorem Smooth.weak (h : Smooth u x) : Weak u x := by
  obtain ⟨_, hf, e⟩ := h
  exact e.weak hf.weak

theorem Same.smooth (h : u =ᵈ[x] v) (g : Smooth v x) : Smooth u x := by
  obtain ⟨f, hf, e⟩ := g
  exact ⟨f, hf, h.trans e⟩

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem Smooth.eventually (h : Smooth u x) : ∀ᶠ y in 𝓝 x, Smooth u y := by
  obtain ⟨f, hf, e⟩ := h
  exact (hf.eventually.and e.eventually).mono fun _ hy => ⟨f, hy⟩

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem Sm.smooth {f : E → F} (h : Sm f x) : Smooth f x :=
  ⟨f, h, .rfl⟩

section Value

variable [FiniteDimensional ℝ F] {f : E → F}

theorem Same.value_eq (h : u =ᵈ[x] f) (hf : Sm f x) : value u x = f x := by
  have he := Classical.epsilon_spec (show ∃ g, Sm g x ∧ u =ᵈ[x] g from ⟨f, hf, h⟩)
  unfold value
  exact (he.2.symm.trans h).eq

theorem Same.value_eventuallyEq (h : u =ᵈ[x] f) (hf : Sm f x) :
    value u =ᶠ[𝓝 x] f :=
  (h.eventually.and hf.eventually).mono fun _ hy => hy.1.value_eq hy.2

theorem Smooth.sm_value (h : Smooth u x) : Sm (value u) x := by
  obtain ⟨_, hf, e⟩ := h
  exact hf.congr (e.value_eventuallyEq hf)

theorem Smooth.same (h : Smooth u x) : u =ᵈ[x] value u := by
  obtain ⟨_, hf, e⟩ := h
  exact e.trans (same_const_iff.mpr (e.value_eventuallyEq hf).symm)

theorem Same.value_congr (h : u =ᵈ[x] v) (g : Smooth v x) : value u x = value v x :=
  (h.trans g.same).value_eq g.sm_value

theorem Sm.value_eq (h : Sm f x) : value f x = f x :=
  Same.rfl.value_eq h

end Value

theorem Smooth.add (h : Smooth u x) (g : Smooth v x) : Smooth (u + v) x := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, d⟩ := g
  exact ⟨_, hf.add hg, e.add d⟩

theorem Smooth.sub (h : Smooth u x) (g : Smooth v x) : Smooth (u - v) x := by
  obtain ⟨_, hf, e⟩ := h
  obtain ⟨_, hg, d⟩ := g
  exact ⟨_, hf.sub hg, e.sub d⟩

omit [FiniteDimensional ℝ G] in
theorem Smooth.clm_apply (h : Smooth u x) {L : E → F →L[ℝ] G} (hL : Sm L x) :
    Smooth (fun y => L y (u y)) x := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hL.clm_apply hf, e.clm_apply hL⟩

theorem Smooth.fderiv (h : Smooth u x) : Smooth (fderiv ℝ u) x := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.fderiv, e.fderiv hf.reps⟩

end

/-! ## Dot pairing -/

section Dot

/-- Identify component vector as dual via dot product. -/
def dotDual {I : Type} [Fintype I] :
    (I → ℝ) ≃L[ℝ] ((I → ℝ) →L[ℝ] ℝ) := by
  classical
  apply LinearEquiv.toContinuousLinearEquiv
  exact {
    toFun := fun v => LinearMap.toContinuousLinearMap {
      toFun := fun x => v ⬝ᵥ x
      map_add' := dotProduct_add v
      map_smul' := fun r x => dotProduct_smul r v x }
    map_add' := fun v w => ContinuousLinearMap.ext fun _ => add_dotProduct v w _
    map_smul' := fun r v => ContinuousLinearMap.ext fun _ => smul_dotProduct r v _
    invFun := fun l i => l (Pi.single i 1)
    left_inv := fun v => funext fun i => dotProduct_single_one v i
    right_inv := fun l => ContinuousLinearMap.ext fun x => by
      change ∑ i, l (Pi.single i 1) * x i = l x
      calc
        _ = ∑ i, l (Pi.single i (x i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, ← smul_eq_mul, ← map_smul]
          congr 1
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [h]
        _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  }

variable {I : Type} [Fintype I]

theorem dotDual_apply (v x : I → ℝ) : dotDual v x = v ⬝ᵥ x := rfl

variable {d : E → I → ℝ} {w₁ w₂ : Sq (E → I → ℝ)}

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

theorem dotPair_eq (w : Sq (E → I → ℝ)) (d : E → I → ℝ) :
    dotPair w d = pair w (fun x => dotDual (d x)) := rfl

theorem dotPair_undual (w : Sq (E → I → ℝ)) (a : E → (I → ℝ) →L[ℝ] ℝ) :
    dotPair w (fun x => dotDual.symm (a x)) = pair w a := by
  rw [dotPair_eq]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

end

section
omit [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

theorem Test.dual (h : Test d s) : Test (fun x => dotDual (d x)) s :=
  h.clm dotDual.toContinuousLinearMap

theorem Test.undual {a : E → (I → ℝ) →L[ℝ] ℝ} (h : Test a s) :
    Test (fun x => dotDual.symm (a x)) s :=
  h.clm dotDual.symm.toContinuousLinearMap

end

theorem conv_dotPair (h : ∀ x ∈ s, Weak w₁ x) (hd : Test d s) :
    Conv (∫ x, d x ⬝ᵥ w₁ x) (dotPair w₁ d) := by
  rw [dotPair_eq]
  have h' := conv_pair h hd.dual
  exact h'

theorem dotPair_congr (h : ∀ x ∈ s, w₁ =ᵈ[x] w₂) (g : ∀ x ∈ s, Weak w₂ x) (hd : Test d s) :
    dotPair w₁ d = dotPair w₂ d := by
  rw [dotPair_eq, dotPair_eq]
  exact pair_congr h g hd.dual

theorem dotPair_eq_zero (h : ∀ x ∈ s, w₁ =ᵈ[x] 0) (hd : Test d s) :
    dotPair w₁ d = 0 := by
  rw [dotPair_eq]
  exact pair_eq_zero h hd.dual

theorem Same.of_dotPair (hs : s ∈ 𝓝 x) (h : Weak w₁ x) (g : Weak w₂ x)
    (eq : ∀ d, Test d s → dotPair w₁ d = dotPair w₂ d) :
    w₁ =ᵈ[x] w₂ :=
  .of_pair hs h g fun a ha => by
    rw [← dotPair_undual, ← dotPair_undual]
    exact eq _ ha.undual

theorem Same.of_dotPair_eq_zero (hs : s ∈ 𝓝 x) (h : Weak w₁ x)
    (eq : ∀ d, Test d s → dotPair w₁ d = 0) : w₁ =ᵈ[x] 0 :=
  .of_pair_eq_zero hs h fun a ha => by
    rw [← dotPair_undual]
    exact eq _ ha.undual

theorem sub_dotPair (h : ∀ x ∈ s, Weak w₁ x) (g : ∀ x ∈ s, Weak w₂ x) (hd : Test d s) :
    dotPair (w₁ - w₂) d = dotPair w₁ d - dotPair w₂ d := by
  rw [dotPair_eq, dotPair_eq, dotPair_eq]
  exact sub_pair h g hd.dual

end Dot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
