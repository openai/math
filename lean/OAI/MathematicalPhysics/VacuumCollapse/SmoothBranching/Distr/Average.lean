module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Fourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration and slicing

The remaining results of `Calculus` and the provider theorem.

Boundary slices are accessible by pullback. In the smooth case we estimate
a pairing against the average by one of two contributions: a bulk pairing,
or a slice pairing near the boundary. This gives the boundedness and wave
front criteria. Transfer to distributions uses mollification; in particular,
in the `HAverageable` criterion we don't need internal transversality on a
standard neighborhood of the boundary.

Average can have empty wave front, giving a smooth convergence theorem.
We apply this also for slice pairings, to get smooth dependence on the slice
variable. This gives the slicing formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
open Ultra.Extensions
open scoped Ultra.Grow

open Ultra Stab.Laser
open scoped FastComplex

/-! Optional finite-dimensional shortcuts for elaboration performance. -/
namespace FastFD

variable (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

scoped instance (priority := 1001) : FiniteDimensional ℝ (X × Y) := by infer_instance
scoped instance (priority := 1001) : FiniteDimensional ℝ (X →L[ℝ] Y) := by infer_instance
scoped instance (priority := 1001) : FiniteDimensional ℝ ℝ := by infer_instance
scoped instance (priority := 1001) : CompleteSpace X := by infer_instance

section
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

scoped instance (priority := 1001) : BorelSpace (X × Y) := by infer_instance

end

scoped instance (priority := 1001)
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    Measure.IsAddHaarMeasure (volume : Measure (X × Y)) := by infer_instance

end FastFD
open scoped FastFD

variable {E F G D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : Set D} {x : E}

section
/-! ## Smooth averages -/

section
variable [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

theorem sm_avg {u : E × D → F} (hs : IsCompact s) (h : ∀ t ∈ s, Sm u (x,t)) :
    Sm (avg s u) x := by
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ s, ContDiffAt ℝ ∞ u (y,t) :=
    hs.eventually_forall_of_forall_eventually h
  exact e.mono fun _ h => contDiffAt_setIntegral_compact hs h (by simp)

theorem integrable_slice {u : E × D → F} (hs : IsCompact s) (h : ∀ t ∈ s, Sm u (x,t)) :
    IntegrableOn (fun t => u (x,t)) s :=
  ContinuousOn.integrableOn_compact hs fun t ht =>
    ((h t ht).cd.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem reps_avg {u : Sq (E × D → F)} (hs : IsCompact s)
    (h : ∀ t ∈ s, Reps u (x,t)) :
    Reps (avg s u) x := by
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ s, Reps u (y,t) :=
    hs.eventually_forall_of_forall_eventually fun t ht => (h t ht).eventually
  exact e.mono fun _ h _ => (sm_avg hs fun t ht => (h t ht).sm).cd

theorem hsm_avg {u : Hy (E × D → F)} (hs : IsCompact s)
    (h : ∀ t ∈ s, HSm u (x,t)) :
    HSm (avg s u) x := by
  refine .of_ev fun y hy => ?_
  suffices Ev (∀ t ∈ s, Sm u (y,t)) from this.mono (sm_avg hs)
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨t, ht, ht'⟩ := hs.exists_near ht
  exact (h t ht).ev (hy.prodMk ht')

end

theorem Test.box {a : E → F} {χ : D → ℝ} {U} (ha : Test a U) (hχ : Test χ s) :
    Test (fun p => χ p.2 • a p.1) (U ×ˢ s) := by
  refine Test.mono (Test.of_compact (ha.compact.prod hχ.compact) ?_ ?_)
    (prod_mono ha.support hχ.support)
  · intro p hp
    obtain ⟨h, g⟩ := smul_ne_zero_iff.mp hp
    exact ⟨subset_tsupport _ g, subset_tsupport _ h⟩
  · exact fun _ _ => ((hχ.cd.comp contDiff_snd).smul (ha.cd.comp contDiff_fst)).contDiffAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

theorem BTest.box {a : Hy (E → F)} {χ : Hy (D → ℝ)} {U} (ha : BTest a U) (hχ : BTest χ s) :
    BTest (fun p => χ p.2 • a p.1) (U ×ˢ s) := by
  obtain ⟨K, hc, hs, ha⟩ := ha.compact
  obtain ⟨J, jc, js, hχ⟩ := hχ.compact
  refine BTest.mono (.of_compact (hc.prod jc) ?_ ?_) (prod_mono hs js)
  · filter_upwards [ha.ev, hχ.ev] with _ ha hχ
    exact (subset_tsupport _).trans (ha.box hχ).support
  · intro p hp
    have f : Sm Prod.fst p := .of_forall fun _ => contDiff_fst.contDiffAt
    have g : Sm Prod.snd p := .of_forall fun _ => contDiff_snd.contDiffAt
    simpa only [one_mul, Function.comp_apply] using ((hχ.cb _).comp g.cnear).smul ((ha.cb _).comp f.cnear)

section
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

theorem eval_slice {u : E × D → F} {a : E × D → F →L[ℝ] G} {K} (ha : Test a K)
    (h : ∀ p ∈ K, Sm u p) :
    eval u a = ∫ t, eval (fun x => u (x,t)) (fun x => a (x,t)) :=
  integral_prod_symm _ (ha.clm_apply h).integrable
end

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem eval_tsupp [MeasureSpace E] (f : E → F) (a : E → F →L[ℝ] G) :
    eval f a = ∫ y in tsupport a, a y (f y) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [show a y = 0 from by_contra fun h => hy (subset_tsupport _ h)]
  rfl

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

section
variable {u : E × D → F} {a : E → F →L[ℝ] G} {U : Set E} {χ : D → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem cd_eval_slice {t} (ha : Test a U) (h : ∀ y ∈ U, Sm u (y,t)) :
    ContDiffAt ℝ ∞ (fun t => eval (fun x => u (x,t)) a) t := by
  simp only [eval_tsupp]
  refine contDiffAt_setIntegral_compact ha.compact (fun y hy => ?_) (by simp)
  exact ((ha.cd.comp contDiff_snd).contDiffAt).clm_apply
    ((h y (ha.support hy)).cd.comp (t,y) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))

theorem eval_box (ha : Test a U) (h : ∀ p ∈ U ×ˢ s, Sm u p) (hχ : Test χ s) :
    eval u (fun p => χ p.2 • a p.1) = ∫ t in s, χ t • eval (fun x => u (x,t)) a := by
  rw [eval_slice (ha.box hχ) h]
  simp only [← eval_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  change eval _ (χ t • a) = 0
  rw [show χ t = 0 from by_contra fun g => ht (hχ.support (subset_tsupport _ g)), zero_smul, eval_zero]

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem eval_avg (hs : IsCompact s) (ha : Test a U) (h : ∀ p ∈ U ×ˢ s, Sm u p) :
    eval (avg s u) a = ∫ t in s, eval (fun x => u (x,t)) a := by
  simp only [eval_tsupp, avg]
  trans ∫ y in tsupport a, ∫ t in s, a y (u (y,t))
  · exact setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun y hy =>
      ((a y).integral_comp_comm (integrable_slice hs fun t ht => h _ ⟨ha.support hy, ht⟩)).symm
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine ContinuousOn.integrableOn_compact (ha.compact.prod hs) ?_
  exact (ha.cd.continuous.comp continuous_fst).continuousOn.clm_apply fun p hp =>
    (h p ⟨ha.support hp.1, hp.2⟩).cd.continuousAt.continuousWithinAt

/-- Split into a bulk term and a boundary shell term. -/
theorem eval_split (hs : IsCompact s) (ha : Test a U) (h : ∀ p ∈ U ×ˢ s, Sm u p)
    (hχ : Test χ s) :
    eval (avg s u) a = eval u (fun p => χ p.2 • a p.1) +
      ∫ t in s, (1 - χ t) • eval (fun x => u (x,t)) a := by
  have c : ContinuousOn (fun t => eval (fun x => u (x,t)) a) s := fun t ht =>
    (cd_eval_slice ha fun x hx => h _ ⟨hx, ht⟩).continuousAt.continuousWithinAt
  rw [eval_avg hs ha h, eval_box ha h hχ]
  simp only [sub_smul, one_smul]
  rw [integral_sub, add_sub_cancel]
  · exact c.integrableOn_compact hs
  · exact (hχ.cd.continuous.continuousOn.smul c).integrableOn_compact hs

end

theorem peak_error {X : Type} [Nonempty X] [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hs : MeasurableSet S) (hc : μ S ≠ ⊤) {A B : Hy F} {g : Hy (X → F)}
    (e : Ev (A = B + ∫ t in S, g t ∂μ)) (hne : ¬‖A‖ ≲ ‖B‖) :
    ∃ t : Hy X, Ev (t ∈ S) ∧ Ev (g t ≠ 0) ∧ ‖A‖ ≲ ‖g t‖ := by
  have h : ‖A‖ ≲ ‖B‖ + ‖∫ t in S, g t ∂μ‖ :=
    Bound.of_le (.of_forall (norm_nonneg _)) (by
      filter_upwards [e] with _ e; rw [e]; exact norm_add_le ..)
  have c : ‖A‖ ≲ ‖∫ t in S, g t ∂μ‖ := by
    rcases bound_total ‖B‖ ‖∫ t in S, g t ∂μ‖ with p | p
    · ugrow [h, p]
    · exact (hne (by ugrow [h, p])).elim
  obtain ⟨t, h⟩ := peak_integral (μ := μ.restrict S) (fun _ => zero_lt_one)
    (integrableOn_const hc) (S.indicator g)
  simp only [setIntegral_indicator hs, inter_self, one_mul] at h
  have b := c.trans h
  have n : Ev (S.indicator g t ≠ 0) := by
    by_contra hn
    have z : ‖S.indicator g t‖ ≲ 0 :=
      Bound.of_le (.of_forall (norm_nonneg _)) ((ev_not.mpr hn).mono fun z =>
        (norm_eq_zero.mpr (not_not.mp z)).le)
    exact hne (by ugrow [b, z])
  have m : Ev (t ∈ S) := n.mono fun h => by_contra fun ht => h (indicator_of_notMem ht _)
  refine ⟨t, m, ?_, b.trans (Bound.of_le (.of_forall (norm_nonneg _)) ?_)⟩
  · filter_upwards [n, m] with _ n m
    rwa [indicator_of_mem m] at n
  · filter_upwards [m] with _ m
    rw [indicator_of_mem m]

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- Either the test pairing after averaging is dominated by a compactly
supported bulk pairing, or it's dominated by one slice pairing near
the boundary. -/
theorem eval_avg_estimate {u : Hy (E × D → F)} {a : Hy (E → F →L[ℝ] G)} {J}
    (hs : IsCompact s) (hc : IsCompact J)
    (h : ∀ p ∈ J ×ˢ s, HSm u p) (ha : Ev (Test a J)) {P : D → Prop}
    (hP : ∀ t ∈ frontier s, ∀ᶠ t in 𝓝 t, P t) :
    (∃ χ, Test χ s ∧ ‖eval (avg s u) a‖ ≲ ‖eval u (fun p => (χ p.2 : ℝ) • a p.1)‖) ∨
    (∃ t ∈ s, P t ∧ ∃ z : Hy D, Near (𝓝 t) z ∧ Ev (z ∈ s) ∧
      ‖eval (avg s u) a‖ ≲ ‖eval (fun x => u (x,z)) a‖) := by
  obtain ⟨χ, hχ, he⟩ := exists_cutoff (s := s)
    (hs.diff (isOpen_interior (s := {t | P t}))) (by
      rintro t ⟨ht, hn⟩
      exact mem_interior_iff_mem_nhds.mp (by_contra fun g =>
        hn (mem_interior_iff_mem_nhds.mpr (hP _ ⟨subset_closure ht, g⟩))))
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have eq : Ev (eval (avg s u) a = eval u (fun p => χ p.2 • a p.1) +
      ∫ z in s, (1 - χ z) • eval (fun x => u (x,z)) a) := by
    filter_upwards [ha, HSm.compact (hc.prod hs) h] with _ ha h using eval_split hs ha h hχ
  obtain ⟨z, hz, hne, b⟩ := peak_error hs.measurableSet hs.measure_lt_top.ne eq
    (fun b => hn ⟨χ, hχ, b⟩)
  obtain ⟨t, ht, hz'⟩ := hs.exists_near hz
  refine ⟨t, ht, ?_, z, hz', hz, ?_⟩
  · by_contra hp
    obtain ⟨_, ne, eq⟩ := (hne.and (hz'.ev (he t ⟨ht, fun g => hp (interior_subset g)⟩))).exists
    exact (smul_ne_zero_iff.mp ne).1 (sub_eq_zero.mpr eq.symm)
  · simp only [norm_smul] at b
    have c := bound_near (hz'.map
      ((continuous_const.sub hχ.cd.continuous).norm.continuousAt (f := fun z => ‖1 - χ z‖)))
    ugrow [b, c]

end

/-! ## Cone geometry for averaging -/

/-- Vertical regularity (away from zero) for slicing. -/
def SliceOK (p : E × D → (E × D →L[ℝ] ℝ) → Prop) (z : E × D) : Prop :=
  ∀ η : E × D →L[ℝ] ℝ, η ≠ 0 → η.comp (.inl ℝ E D) = 0 → p z η

/-- Required horizontal regularity for averaging. -/
structure Horiz (p : E × D → (E × D →L[ℝ] ℝ) → Prop) (s : Set D)
    (x : E) (ξ : E →L[ℝ] ℝ) : Prop where
  ne : ξ ≠ 0
  bulk : ∀ t ∈ s, p (x,t) (ξ.comp (.fst ..))
  boundary : ∀ t ∈ frontier s, ∀ η : E × D →L[ℝ] ℝ, η.comp (.inl ℝ E D) = ξ → p (x,t) η

theorem fderiv_slice (x : E) (t : D) :
    fderiv ℝ (fun y => (y,t)) x = ContinuousLinearMap.inl ℝ E D :=
  ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ..)).fderiv

theorem dual_decomp (η : E × D →L[ℝ] F) :
    η = (η.comp (.inl ..)).coprod (η.comp (.inr ..)) := by
  refine ContinuousLinearMap.ext fun p => ?_
  change η p = η (p.1, 0) + η (0,p.2)
  rw [← map_add]
  simp

theorem dual_coprod_zero (ξ : E →L[ℝ] F) :
    ξ.coprod 0 = ξ.comp (.fst ℝ E D) :=
  ContinuousLinearMap.ext fun p => add_zero (ξ p.1)

theorem compact_frontier {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    (hs : IsCompact s) : IsCompact (frontier s) :=
  hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset

variable {ξ : E →L[ℝ] ℝ}

section
variable {p : E × D → (E × D →L[ℝ] ℝ) → Prop} {z : E × D}

theorem slice_iff :
    SliceOK p z ↔ ∀ η : D →L[ℝ] ℝ, η ≠ 0 → p z ((0 : E →L[ℝ] ℝ).coprod η) := by
  constructor
  · refine fun h η hn => h _ ?_ (ContinuousLinearMap.coprod_comp_inl ..)
    intro eq
    apply hn
    rw [← ContinuousLinearMap.coprod_comp_inr (0 : E →L[ℝ] ℝ) η, eq]
    rfl
  · intro h η hn he
    rw [dual_decomp η, he]
    refine h _ fun eq => hn ?_
    rw [dual_decomp η, he, eq, dual_coprod_zero]
    rfl

theorem Horiz.of_coprod (hn : ξ ≠ 0) (h : ∀ t ∈ s, p (x,t) (ξ.coprod 0))
    (g : ∀ t ∈ frontier s, ∀ η, p (x,t) (ξ.coprod η)) :
    Horiz p s x ξ := by
  simp only [dual_coprod_zero] at h
  refine ⟨hn, h, fun t ht η he => ?_⟩
  rw [dual_decomp η, he]
  exact g t ht _

theorem Horiz.map (h : Horiz p s x ξ)
    {q : E × D → (E × D →L[ℝ] ℝ) → Prop} (g : ∀ z η, p z η → q z η) :
    Horiz q s x ξ :=
  ⟨h.ne, fun _ ht => g _ _ (h.bulk _ ht), fun _ ht _ he => g _ _ (h.boundary _ ht _ he)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]

theorem SliceOK.eventually (h : SliceOK p z) (hp : Conic p) :
    ∀ᶠ z in 𝓝 z, SliceOK p z :=
  hp.vertical continuousAt_id continuousAt_const h

theorem Horiz.eventually (h : Horiz p s x ξ) (hp : Conic p) (hs : IsCompact s)
    (v : ∀ t ∈ frontier s, SliceOK p (x,t)) :
    ∀ᶠ z in 𝓝 (x,ξ), Horiz p s z.1 z.2 := by
  have b : ∀ᶠ z in 𝓝 (x,ξ), ∀ t ∈ s, p (z.1,t) (z.2.comp (.fst ..)) :=
    hs.eventually_forall_of_forall_eventually fun t ht =>
      ((continuousAt_fst.fst.prodMk_nhds continuousAt_snd).prodMk_nhds
        (continuousAt_fst.snd.clm_comp continuousAt_const)).eventually (hp.nhds (h.bulk t ht))
  have e : ∀ᶠ z in 𝓝 (x,ξ), ∀ t ∈ frontier s, ∀ η : E × D →L[ℝ] ℝ,
      η.comp (.inl ℝ E D) = z.2 → p (z.1,t) η :=
    (compact_frontier hs).eventually_forall_of_forall_eventually fun t ht =>
      hp.horizontal (continuousAt_fst.fst.prodMk_nhds continuousAt_snd)
        continuousAt_const continuousAt_fst.snd (v t ht) (h.boundary t ht)
  filter_upwards [continuousAt_snd.eventually_ne h.ne, b, e] with _ hn b e using ⟨hn, b, e⟩

end

theorem cnear_slice {t : D} {z : Hy D} (hz : Near (𝓝 t) z) :
    CNear (fun y => (y,z)) (fun y => (y,t)) x :=
  cnear_id.prodMk (.const hz)

theorem near_norm_zero {X : Type*} [SeminormedAddCommGroup X] {v : Hy X} :
    Near (𝓝 0) v ↔ ‖v‖ ≺ 1 := by
  rw [← near_zero_iff]
  exact tendsto_zero_iff_norm_tendsto_zero

private theorem strip {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set Y}
    {x : X} (hs : IsCompact s) {p : X × Y → Prop}
    (h : ∀ t ∈ s, ∀ᶠ z in 𝓝 (x,t), p z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ s, p (y,t) :=
  hs.eventually_forall_of_forall_eventually h

private theorem v_strip {p : E × D → (E × D →L[ℝ] ℝ) → Prop}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (hp : Conic p) (hs : IsCompact s) (v : ∀ t ∈ frontier s, SliceOK p (x,t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ frontier s, SliceOK p (y,t) :=
  strip (compact_frontier hs) fun _ ht => (v _ ht).eventually hp

/-! ## Wave estimates on smooth averages -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

structure RawAvg (u : Hy (E × D → F)) (s : Set D) (x : E) : Prop where
  compact : IsCompact s
  sm : ∀ t ∈ s, HSm u (x,t)
  db : ∀ t ∈ s, DB .base u (x,t) 1
  vert : ∀ t ∈ frontier s, SliceOK (HClean u) (x,t)

namespace RawAvg
variable {u v : Hy (E × D → F)} (h : RawAvg u s x)
include h

theorem eventually : ∀ᶠ y in 𝓝 x, RawAvg u s y := by
  filter_upwards [strip h.compact (fun _ ht => (h.sm _ ht).eventually),
    strip h.compact (fun _ ht => (h.db _ ht).eventually),
    v_strip hclean_conic h.compact h.vert] with _ b c d using ⟨h.compact, b, c, d⟩

private theorem shell (t) (ht : t ∈ frontier s) :
    ∀ᶠ t in 𝓝 t, SliceOK (HClean u) (x,t) :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually
    ((h.vert t ht).eventually hclean_conic)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem slice {t} (ht : t ∈ s) (p : SliceOK (HClean u) (x,t))
    {z : Hy D} (hz : Near (𝓝 t) z) :
    RawTransverse u (fun y => (y,z)) (fun y => (y,t)) x := by
  refine ⟨h.sm _ ht, cnear_slice hz, h.db _ ht, ?_⟩
  rw [fderiv_slice]
  exact p

variable [FiniteDimensional ℝ F]

theorem avg_db : DB .base (avg s u) x 1 := by
  obtain ⟨J, ⟨hn, hc⟩, hj⟩ := (compact_basis_nhds x).mem_iff.mp h.eventually
  refine .of_eval .base (hsm_avg h.compact h.sm) fun a ha => ?_
  rcases eval_avg_estimate h.compact hc (fun _ hp => (hj hp.1).sm _ hp.2)
    (ha.support _ hn) h.shell with ⟨χ, hχ, b⟩|⟨t, ht, p, z, hz, -, b⟩
  · have c := DB.pair_btest (fun _ hp => (hj hp.1).db _ hp.2) ((ha.btest hn).box hχ.btest)
    simp only [pair_const] at c
    exact (Budget.bound_base.mpr b).trans c
  · exact (Budget.bound_base.mpr b).trans ((h.slice ht p hz).pull_db.eval_halo ha)

theorem avg_pclean (g : Horiz (HClean u) s x ξ) :
    PClean (avg s u) x ξ := by
  have e := g.eventually hclean_conic h.compact h.vert
  obtain ⟨J, ⟨hn, hc⟩, hj⟩ := (compact_basis_nhds x).mem_iff.mp (h.eventually.and
    ((continuousAt_id.prodMk_nhds continuousAt_const).eventually e))
  have sh (t) (ht : t ∈ frontier s) : ∀ᶠ t in 𝓝 t, SliceOK (HClean u) (x,t) ∧
      ∀ η : E × D →L[ℝ] ℝ, η.comp (.inl ℝ E D) = ξ → HClean u (x,t) η :=
    (h.shell _ ht).and (hclean_conic.horizontal (continuousAt_const.prodMk continuousAt_id)
      continuousAt_const continuousAt_const (h.vert _ ht) (g.boundary _ ht))
  refine .of_modulated h.avg_db g.ne fun σ η hη a ha => ?_
  simp only [pair_const]
  have test : Ev (Test (modu σ.K η a) J) := by
    filter_upwards [ha.support _ hn] with _ ha
    exact ha.modulate _ fun _ _ => .of_forall fun _ => η.contDiff.contDiffAt
  rcases eval_avg_estimate h.compact hc (fun _ hp => (hj hp.1).1.sm _ hp.2)
    test sh with ⟨χ, hχ, b⟩|⟨t, ht, ⟨p, g'⟩, z, hz, -, b⟩
  · refine Rapid.of_bound ?_ (σ.poly.of_bound b)
    have c := PClean.btest (fun _ hp => ((hj hp.1).2.bulk _ hp.2).pclean) σ
      (hη.map (continuousAt_id.clm_comp continuousAt_const))
      ((ha.btest hn).box hχ.btest)
    have eq [UIdx] : (fun p => χ p.2 • modu σ.K η a p.1) =
        modu σ.K (η.comp (.fst ..)) (fun p => χ p.2 • a p.1) :=
      funext fun _ => smul_comm _ _ _
    simp only [eq]
    simp only [pair_const] at c
    exact c
  · refine Rapid.of_bound ?_ (σ.poly.of_bound b)
    have c := ((h.slice ht p hz).pull_pclean g.ne (by rwa [fderiv_slice])).modulated σ hη ha
    simp only [pair_const] at c
    exact c

theorem compare (g : RawAvg v s x) (e : ∀ t ∈ s, u ≈ᵈ[.base, (x,t)] v) :
    avg s u ≈ᵈ[.base, x] avg s v := by
  obtain ⟨J, ⟨hn, hc⟩, hj⟩ := (compact_basis_nhds x).mem_iff.mp (h.eventually.and
    (g.eventually.and (strip h.compact fun _ ht => (e _ ht).eventually)))
  have sh (t) (ht : t ∈ frontier s) : ∀ᶠ t in 𝓝 t, ∀ y ∈ J,
      SliceOK (HClean u) (y,t) ∧ SliceOK (HClean v) (y,t) :=
    hc.eventually_forall_of_forall_eventually fun y hy =>
      ((continuousAt_snd (p := (t,y))).prodMk_nhds continuousAt_fst).eventually
        ((((hj hy).1.vert _ ht).eventually hclean_conic).and
          (((hj hy).2.1.vert _ ht).eventually hclean_conic))
  have sm (p) (hp : p ∈ J ×ˢ s) : HSm (u - v) p :=
    .of_cd fun _ hy => ((((hj hp.1).1.sm _ hp.2).cd hy).and
      (((hj hp.1).2.1.sm _ hp.2).cd hy)).mono fun q => q.1.sub q.2
  refine DNear.of_eval (f := avg s u) (g := avg s v) hn (h.avg_db.sub g.avg_db) fun a ha => ?_
  have eq : Ev (eval (avg s u - avg s v) a = eval (avg s (u - v)) a) := by
    filter_upwards [HSm.compact (hc.prod h.compact) (fun _ hp => (hj hp.1).1.sm _ hp.2),
      HSm.compact (hc.prod h.compact) (fun _ hp => (hj hp.1).2.1.sm _ hp.2)] with _ hu hv
    refine eval_congr (fun y hy => ?_) ha
    exact (integral_sub (integrable_slice h.compact fun _ ht => hu _ ⟨hy, ht⟩)
      (integrable_slice h.compact fun _ ht => hv _ ⟨hy, ht⟩)).symm
  refine Near.congr ?_ (eq.mono fun h => h.symm)
  rw [near_norm_zero]
  rcases eval_avg_estimate h.compact hc sm (ev_const.mpr ha) sh
    with ⟨χ, hχ, b⟩|⟨t, ht, p, z, hz, -, b⟩
  · exact b.trans_strict (near_norm_zero.mp (DNear.eval_sub (fun _ hp => (hj hp.1).2.2 _ hp.2)
      (ha.box hχ).btest))
  · exact b.trans_strict (near_norm_zero.mp (DNear.eval_sub
      (fun y hy => ((hj hy).1.slice ht (p y hy).1 hz).compare
        ((hj hy).2.1.slice ht (p y hy).2 hz) ((hj hy).2.2 _ ht))
      ha.btest))

end RawAvg

/-! ## Transfer to distributions -/

namespace Averageable
variable {u v : Sq (E × D → F)} (h : Averageable u s x)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem slice : ∀ t ∈ frontier s, SliceOK (RF u) (x,t) :=
  fun _ ht => slice_iff.mpr (h.vertical _ ht)

variable [FiniteDimensional ℝ F]

theorem eventually : ∀ᶠ y in 𝓝 x, Averageable u s y := by
  filter_upwards [strip h.compact (fun _ ht => (h.weak _ ht).eventually),
    v_strip rf_conic h.compact h.slice] with _ w g using
    ⟨h.compact, w, fun _ ht => slice_iff.mp (g _ ht)⟩

theorem raw (i : Hy RIdx) : RawAvg (sample u i) s x :=
  ⟨h.compact, fun _ ht => (h.weak _ ht).reps.sample_hsm i,
    fun _ ht => (h.weak _ ht).sample_db i,
    fun _ ht _ hn he => (h.slice _ ht _ hn he).sample_hclean i⟩

theorem avg_weak_aux : Weak (avg s u) x := by
  apply Weak.of_samples (reps_avg h.compact fun _ ht => (h.weak _ ht).reps)
  filter_upwards [h.eventually] with _ h i j hi hj
  exact (h.raw i).compare (h.raw j) fun t ht =>
    ((h.weak t ht).sample_dnear hi).trans ((h.weak t ht).sample_dnear hj).symm

theorem avg_same_aux (g : Averageable v s x) (e : ∀ t ∈ s, u =ᵈ[(x,t)] v) :
    avg s u =ᵈ[x] avg s v := by
  apply Same.of_samples (h.avg_weak_aux.reps.sub g.avg_weak_aux.reps)
  filter_upwards [h.eventually, g.eventually, strip h.compact (fun _ ht => (e _ ht).eventually)]
    with _ h g e i hi
  exact (h.raw i).compare (g.raw i) fun _ ht => (e _ ht).sample_dnear hi

theorem avg_rf_aux (p : Horiz (RF u) s x ξ) : RF (avg s u) x ξ := by
  apply RF.of_samples h.avg_weak_aux
  filter_upwards [continuousAt_fst.eventually h.eventually, p.eventually rf_conic h.compact h.slice]
    with _ h p i
  exact (h.raw i).avg_pclean (p.map fun _ _ g => g.sample_hclean i)

theorem moll_avg : Averageable (moll u) s x :=
  ⟨h.compact, fun _ ht => (h.weak _ ht).moll_same.weak (h.weak _ ht),
    fun _ ht _ hn => (h.vertical _ ht _ hn).clean.moll_rf⟩

theorem same_moll : avg s u =ᵈ[x] avg s (moll u) :=
  h.avg_same_aux h.moll_avg fun _ ht => (h.weak _ ht).moll_same.symm

theorem avg_clean_aux (p : Horiz (Clean u) s x ξ) : Clean (avg s u) x ξ :=
  h.same_moll.clean (h.moll_avg.avg_rf_aux (p.map fun _ _ g => g.moll_rf)).clean

end Averageable

namespace HAverageable
variable {u : Hy (Sq (E × D → F))} (h : HAverageable u s x)
include h

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

theorem ev {y : Hy E} (hy : Near (𝓝 x) y) : Ev (Averageable u s y) :=
  local_ev h.loc hy

theorem compact : IsCompact s :=
  ev_const.mp ((h.ev (y := x) tendsto_const_nhds).mono Averageable.compact)

theorem slice : ∀ t ∈ frontier s, SliceOK (HClean u) (x,t) :=
  fun _ ht => slice_iff.mpr (h.vertical _ ht)

end

theorem eventually : ∀ᶠ y in 𝓝 x, HAverageable u s y := by
  obtain ⟨U, hU, e⟩ := h.loc
  filter_upwards [strip h.compact (fun _ ht => (h.db _ ht).eventually),
    v_strip hclean_conic h.compact h.slice, eventually_mem_nhds_iff.mpr hU]
    with _ b g u using ⟨⟨U, u, e⟩, b, fun _ ht => slice_iff.mp (g _ ht)⟩

variable [FiniteDimensional ℝ F]

theorem same_moll : HSame x (avg s u) (avg s (moll u)) :=
  .of_ev fun _ hy => (h.ev hy).mono fun g => g.same_moll

private theorem moll_weak : HWeak (avg s (moll u)) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun g => g.moll_avg.avg_weak_aux

theorem raw {i : Hy RIdx} (hi : Near tail i) : RawAvg (sample (moll u) i) s x :=
  ⟨h.compact, fun _ _ => hsm_moll i, fun _ ht => (h.db _ ht).moll_sample hi,
    fun _ ht _ hn he => (h.slice _ ht _ hn he).moll_sample hi⟩

theorem avg_db_aux : DB .base (avg s u) x 1 :=
  h.same_moll.db (.of_samples .base h.moll_weak fun _ hi => (h.raw hi).avg_db)

theorem avg_hclean_aux (p : Horiz (HClean u) s x ξ) : HClean (avg s u) x ξ := by
  apply h.same_moll.hclean
  apply HClean.of_samples h.moll_weak
  filter_upwards [continuousAt_fst.eventually h.eventually,
    p.eventually hclean_conic h.compact h.slice] with _ h p i hi
  exact (h.raw hi).avg_pclean (p.map fun _ _ g => g.moll_sample hi)

end HAverageable

variable [FiniteDimensional ℝ F]

theorem Averageable.clm {u : Sq (E × D → F)} (h : Averageable u s x) (L : F →L[ℝ] G) :
    Averageable (fun p => L (u p)) s x :=
  ⟨h.compact, fun _ ht => (h.weak _ ht).clm L, fun _ ht _ hn => (h.vertical _ ht _ hn).clm L⟩

theorem Averageable.const_smul {u : Sq (E × D → F)} (h : Averageable u s x) (c : ℝ) :
    Averageable (c • u) s x :=
  h.clm (.lsmul ℝ ℝ c)

/-- If zero near boundary one can work with arbitrary budgets. -/
theorem avg_db_interior_aux {u : Hy (Sq (E × D → F))} {b} {r : Hy ℝ}
    (hs : IsCompact s) (h : ∀ t ∈ s, DB b u (x,t) r)
    (hz : ∀ t ∈ frontier s, ∃ U ∈ 𝓝 (x,t), Ev (∀ [RIdx], ∀ p ∈ U, u p = 0)) :
    DB b (avg s u) x r := by
  obtain ⟨d, hd, g⟩ := DB.base_compact (hs.image (continuous_const (y := x) |>.prodMk continuous_id))
    (by rintro _ ⟨t, ht, rfl⟩; exact h _ ht)
  have he (y : Hy E) (hy : Near (𝓝 x) y) : Ev (Averageable u s y) := by
    have hw : Ev (∀ t ∈ s, Weak u (y,t)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨t, ht, ht'⟩ := hs.exists_near ht
      exact (h t ht).hweak.ev (hy.prodMk ht')
    have hv : Ev (∀ t ∈ frontier s, SliceOK (RF u) (y,t)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨t, ht, ht'⟩ := (compact_frontier hs).exists_near ht
      obtain ⟨U, hU, e⟩ := hz t ht
      filter_upwards [(hy.prodMk ht').ev (eventually_mem_nhds_iff.mpr hU), e] with _ hU e
      exact fun _ hn _ => (RF.zero hn).congr (mem_of_superset hU fun _ hp _ => e _ hp)
    filter_upwards [hw, hv] with _ hw hv using ⟨hs, hw, fun _ ht => slice_iff.mp (hv _ ht)⟩
  have a : HAverageable (d⁻¹ • u) s x := by
    refine ⟨exists_set_of_near _ (fun y hy => (he y hy).mono fun p => p.const_smul _),
      fun t ht => (g _ ⟨t, ht, rfl⟩).normalized, fun t ht => slice_iff.mp ?_⟩
    have eq : HSame (x,t) (d⁻¹ • u) 0 := by
      obtain ⟨U, hU, e⟩ := hz t ht
      refine .of_eq fun _ hy => ?_
      filter_upwards [hy.mem hU, e] with _ hy e _
      rw [Pi.smul_apply, e _ hy, smul_zero, Pi.zero_apply]
    exact fun _ hn _ => eq.hclean (.zero hn)
  have e : HSame x (avg s u) (d • avg s (d⁻¹ • u)) := by
    refine .of_ev fun y hy => ?_
    have e : Ev (∀ t ∈ s, u =ᵈ[(y,t)] d • (d⁻¹ • u)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨t, ht, ht'⟩ := hs.exists_near ht
      exact (g _ ⟨t, ht, rfl⟩).same_normalized.ev (hy.prodMk ht')
    filter_upwards [he y hy, a.ev hy, e] with _ h a e
    exact (h.avg_same_aux (a.const_smul d) e).trans (.of_forall fun y =>
      integral_smul d (fun t => d⁻¹ • u (y,t)))
  exact e.db ((a.avg_db_aux.mono_budget (Budget.base_le b)).const_smul hd).mul_one

/-! ## Smooth limits

For a family whose average will be smooth: rule out wavefront *horizontal*
to the fibers, and require no wavefront at all on the fiber boundary.

Also use this argument to slice: by transversality an integrand supported in
the transverse locus of slicing has a smooth limit upon integration over the slice.
This includes that the representatives converge smoothly after slicing and testing.
-/

theorem tends_sqlim {u : Sq (E → F)} (hw : Weak u x)
    (h : ∀ ξ, ξ ≠ 0 → RF u x ξ) :
    TendsCAt ∞ tail @u (fun y => sqlim (u y)) x := by
  apply (empty_rf hw h).2.congr (.of_forall fun _ => rfl)
  filter_upwards [hw.eventually, rf_conic.eventually_all h] with _ hw h
  exact (Conv.sqlim_eq ((empty_rf hw h).2.tendsto_apply tendsto_const_nhds)).symm

theorem tends_avg {u : Sq (E × D → F)} (hs : IsCompact s)
    (h : ∀ t ∈ s, Weak u (x,t) ∧ ∀ η : E × D →L[ℝ] ℝ, η ≠ 0 →
      (η.comp (.inr ..) = 0 ∨ t ∈ frontier s) → RF u (x,t) η) :
    TendsCAt ∞ tail (fun i => avg s (@u i)) (fun y => sqlim (avg s u y)) x := by
  have ha : Averageable u s x :=
    ⟨hs, fun _ ht => (h _ ht).1, fun _ ht => slice_iff.mp fun η hn _ =>
      (h _ (hs.isClosed.frontier_subset ht)).2 η hn (.inr ht)⟩
  refine tends_sqlim ha.avg_weak_aux fun ξ hn => ha.avg_rf_aux ?_
  have ne (η : D →L[ℝ] ℝ) : ξ.coprod η ≠ 0 := by
    intro e
    apply hn
    rw [← ContinuousLinearMap.coprod_comp_inl ξ η, e]
    rfl
  exact Horiz.of_coprod hn
    (fun _ ht => (h _ ht).2 _ (ne _) (.inl (ContinuousLinearMap.coprod_comp_inr ..)))
    (fun _ ht _ => (h _ (hs.isClosed.frontier_subset ht)).2 _ (ne _) (.inr ht))

section
variable {u : Sq (E × D → F)} {t : D}

theorem slice_swap (h : Transverse u (fun y => (y,t)) x) :
    Weak (u ∘ Prod.swap) (t,x) ∧ ∀ η : D × E →L[ℝ] ℝ, η ≠ 0 →
      η.comp (.inr ..) = 0 → RF (u ∘ Prod.swap) (t,x) η := by
  let L := (ContinuousLinearEquiv.prodComm ℝ D E).toContinuousLinearMap
  have e : fderiv ℝ Prod.swap (t,x) = L := L.fderiv
  have key (ζ : E × D →L[ℝ] ℝ) (hn : ζ ≠ 0)
      (g : (ζ.comp L).comp (.inr ..) = 0) : RF u (x,t) ζ := by
    refine h.vertical ζ hn ?_
    rw [fderiv_slice]
    exact g
  have ht : Transverse u Prod.swap (t,x) := by
    refine ⟨.of_forall (fun _ => L.contDiff.contDiffAt), h.weak,
      fun ζ hn he => key _ hn ?_⟩
    rw [← e, he]
    rfl
  exact ⟨ht.pull_weak_aux, fun η hn g => ht.pull_rf_aux hn fun ζ he =>
    key ζ (by rintro rfl; exact hn he.symm) (by rw [← e, he]; exact g)⟩

variable [FiniteDimensional ℝ G]

theorem tends_slice {a : E × D → F →L[ℝ] G} {K : Set E} (hc : IsCompact K)
    (ha : ContDiff ℝ ∞ a) (hs : ∀ p ∈ tsupport a, p.1 ∈ K)
    (h : ∀ x, (x,t) ∈ tsupport a → Transverse u (fun y => (y,t)) x) :
    TendsCAt ∞ tail (fun i z => eval (fun x => @u i (x,z)) (fun x => a (x,z)))
      (fun z => pair (fun x => u (x,z)) (fun x => a (x,z))) t := by
  obtain ⟨J, hj, he⟩ := exists_compact_superset hc
  have eq (w : E × D → F) (z) : eval (fun x => w (x,z)) (fun x => a (x,z)) =
      avg J (fun p : D × E => a p.swap (w p.swap)) z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    change a (x,z) _ = 0
    rw [show a (x,z) = 0 from by_contra fun h =>
      hx (interior_subset (he (hs _ (subset_tsupport _ h))))]
    rfl
  simp only [pair, eq]
  refine tends_avg hj fun x _ => ?_
  by_cases hx : (x,t) ∈ tsupport a
  · obtain ⟨w, g⟩ := slice_swap (h x hx)
    have b : Sm (a ∘ Prod.swap) (t,x) := .of_forall fun _ =>
      (ha.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    exact ⟨w.clm_apply b, fun η hn hg =>
      (g η hn (hg.resolve_right fun f => f.2 (he (hs _ hx)))).clm_apply b⟩
  · have g : ∀ᶠ p in 𝓝 (t,x), ∀ [RIdx], a p.swap (u p.swap) = 0 := by
      have c : ContinuousAt Prod.swap (t,x) := continuousAt_snd.prodMk continuousAt_fst
      filter_upwards [c.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with p h _
      rw [h]
      rfl
    exact ⟨Weak.zero.congr g, fun η hn _ => (RF.zero hn).congr g⟩

theorem tends_slice_const {a : E → F →L[ℝ] G} {U} (ha : Test a U)
    (h : ∀ x ∈ U, Transverse u (fun y => (y,t)) x) :
    TendsCAt ∞ tail (fun i z => eval (fun x => @u i (x,z)) a)
      (fun z => pair (fun x => u (x,z)) a) t := by
  have s : ∀ p : E × D, p ∈ tsupport (a ∘ Prod.fst) → p.1 ∈ tsupport a :=
    fun _ hp => by_contra fun hn => (notMem_tsupport_iff_eventuallyEq.mpr
      (continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hn))) hp
  exact tends_slice ha.compact (ha.cd.comp contDiff_fst) s fun _ hx => h _ (ha.support (s _ hx))

end

/-! ## Slice formulas -/

omit [FiniteDimensional ℝ D] in
theorem conv_integral_tends {v : RIdx → D → G} {g : D → G} (hs : IsCompact s)
    (h : ∀ t ∈ s, TendsCAt ∞ tail v g t) :
    ContinuousOn g s ∧ Conv (fun [i : RIdx] => ∫ t in s, v i t) (∫ t in s, g t) := by
  have c : ContinuousOn g s := fun _ ht =>
    (h _ ht).contDiffAt.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn c
  have e : ∀ᶠ i in tail, ∀ t ∈ s, ContinuousAt (v i) t ∧ ‖v i t‖ ≤ C + 1 := by
    refine eventually_iff_near.mpr fun i hi => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨t, ht, hz⟩ := hs.exists_near hz
    have p : Near (tail ×ˢ 𝓝 t) (i,z) := hi.tendsto.prodMk hz.tendsto
    filter_upwards [p.ev ((h t ht).eventually_contDiffAt (k := 0) (by simp) (by simp)),
      (p.map (h t ht).tendsto.norm).mem (ge_mem_nhds ((hC _ ht).trans_lt (lt_add_one _)))]
      with _ h b using ⟨h.continuousAt, b⟩
  refine ⟨c, tendsto_integral_filter_of_dominated_convergence (fun _ => C+1) ?_ ?_
    (integrableOn_const hs.measure_lt_top.ne)
    ((ae_restrict_mem hs.measurableSet).mono fun _ ht =>
      (h _ ht).tendsto_apply tendsto_const_nhds)⟩
  · filter_upwards [e] with i h
    exact (ContinuousOn.integrableOn_compact hs
      (fun t ht => (h t ht).1.continuousWithinAt)).1
  · exact e.mono fun _ h => (ae_restrict_mem hs.measurableSet).mono fun t ht => (h t ht).2

section
variable [FiniteDimensional ℝ G] {u : Sq (E × D → F)}

theorem pair_slice_aux {a : E × D → F →L[ℝ] G} {K}
    (ha : Test a K) (h : ∀ p ∈ K, Transverse u (fun x => (x,p.2)) p.1) :
    Continuous (fun t => pair (fun x => u (x,t)) (fun x => a (x,t))) ∧
    pair u a = ∫ t, pair (fun x => u (x,t)) (fun x => a (x,t)) := by
  have tc (t : D) := tends_slice (t := t) (ha.compact.image continuous_fst) ha.cd
    (fun _ hp => mem_image_of_mem _ hp) (fun _ hx => h _ (ha.support hx))
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (tc t).contDiffAt.continuousAt), ?_⟩
  let s := Prod.snd '' tsupport a
  have z (t) (ht : t ∉ s) : (fun x => a (x,t)) = 0 :=
    funext fun _ => by_contra fun g => ht (mem_image_of_mem _ (subset_tsupport _ g))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)]
  · have c := (conv_integral_tends (ha.compact.image continuous_snd) (fun t _ => tc t)).2
    refine (c.congr (t := eval u a) ?_).sqlim_eq
    intro i
    rw [eval_slice ha (fun p hp => (h p hp).weak.reps.sm)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [z t ht, eval_zero]
  · exact fun t ht => by rw [z t ht, pair_zero]

theorem pair_avg_slice_aux {a : E → F →L[ℝ] G} {U} (hs : IsCompact s) (ha : Test a U)
    (h : ∀ x ∈ U, ∀ t ∈ s, Transverse u (fun y => (y,t)) x) :
    ContinuousOn (fun t => pair (fun x => u (x,t)) a) s ∧
    pair (avg s u) a = ∫ t in s, pair (fun x => u (x,t)) a := by
  obtain ⟨c, g⟩ := conv_integral_tends hs (fun _ ht => tends_slice_const ha
    (fun _ hx => h _ hx _ ht))
  exact ⟨c, (g.congr (eval_avg hs ha fun _ hp => (h _ hp.1 _ hp.2).weak.reps.sm).symm).sqlim_eq⟩

end

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] [FiniteDimensional ℝ F] in
theorem Averageable.of_slice {u : Sq (E × D → F)} (hs : IsCompact s)
    (h : ∀ t ∈ s, Transverse u (fun y => (y,t)) x) :
    Averageable u s x :=
  ⟨hs, fun _ ht => (h _ ht).weak, fun _ ht => slice_iff.mp fun η hn he =>
    (h _ (hs.isClosed.frontier_subset ht)).vertical η hn (by rwa [fderiv_slice])⟩

theorem bound_integral_set {X : Type} [Nonempty X] [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {b} {r : Hy ℝ} (hs : MeasurableSet s) (hc : μ s ≠ ⊤)
    {A : Hy G} {g : Hy (X → G)}
    (e : Ev (A = ∫ t in s, g t ∂μ))
    (h : ∀ t : Hy X, Ev (t ∈ s) → ‖g t‖ ≲[b] r) :
    ‖A‖ ≲[b] r := by
  by_cases n : ‖A‖ ≲ ‖(0 : G)‖
  · simp only [norm_zero] at n
    ugrow [n]
  obtain ⟨t, ht, -, c⟩ := peak_error hs hc (by simpa only [zero_add] using e) n (g := g)
  exact (b.of_bound c).trans (h _ ht)

theorem avg_db_slice_aux {u : Hy (Sq (E × D → F))} {b} {r : Hy ℝ}
    (hb : DCountable b) (hs : IsCompact s)
    (loc : ∃ U ∈ 𝓝 x, Ev (∀ y ∈ U, ∀ t ∈ s, Transverse u (fun z => (z,t)) y))
    (h : ∀ t : Hy D, Ev (t ∈ s) → DB b (fun y => u (y,t)) x r) :
    DB b (avg s u) x r := by
  obtain ⟨U, hU, e⟩ := loc
  refine .of_halo hb
    ⟨U, hU, e.mono fun g y hy => (Averageable.of_slice hs (g y hy)).avg_weak_aux⟩ fun a ha => ?_
  refine bound_integral_set (μ := volume) hs.measurableSet hs.measure_lt_top.ne
    (g := fun t => pair (fun y => u (y,t)) a) ?_ (fun _ ht => (h _ ht).halo ha)
  filter_upwards [e, ha.support _ hU] with _ e ha using (pair_avg_slice_aux hs ha e).2

/-- Also used as one field of `Operations`. -/
theorem hasDerivAt_pair_slice_aux [FiniteDimensional ℝ G]
    {u : Sq (E × ℝ → F)} {a : E → F →L[ℝ] G} {t s} (ha : Test a s)
    (h : ∀ x ∈ s, Transverse u (fun y => (y,t)) x) :
    HasDerivAt (fun z => pair (fun x => u (x,z)) a)
      (pair (fun x => fderiv ℝ u (x,t) (0,1)) a) t := by
  have c := tends_slice_const ha h
  let g z := pair (fun x => u (x,z)) a
  have v : Conv (deriv (fun z => eval (fun x => u (x,z)) a) t) (deriv g t) :=
    ((ContinuousLinearMap.apply ℝ G (1 : ℝ)).continuous.tendsto _).comp
      ((c.fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds)
  suffices pair (fun x => fderiv ℝ u (x,t) (0,1)) a = deriv g t by
    rw [this]; exact (c.contDiffAt.differentiableAt (by simp)).hasDerivAt
  refine (v.congr (t := eval (fun x => fderiv ℝ u (x,t) (0,1)) a) ?_).sqlim_eq
  intro i
  simp only [eval_tsupp]
  have cd (x) (hx : x ∈ tsupport a) : ContDiffAt ℝ ∞ u (x,t) := (h x (ha.support hx)).weak.reps.cd
  rw [(hasDerivAt_setIntegral_compact ha.compact _).deriv]
  · refine setIntegral_congr_fun ha.compact.measurableSet fun x hx =>
      ((a x).hasFDerivAt.comp_hasDerivAt t
        (((cd x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt))).deriv
  · exact fun x hx => (((ha.cd.comp contDiff_snd).contDiffAt).clm_apply
      ((cd x hx).comp (t,x) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))).of_le
        (by simp)

/-! ## Provider -/

/-- The distribution and microlocal calculus. -/
theorem calculus_thm : Calculus where
  realizes := realizes_aux
  dotRealizes := dotRealizes_aux
  glue := glue_aux
  reg_cd := fun u => (reg_spec u).1
  reg_same := (reg_spec _).2.1 _
  reg_rf := (reg_spec _).2.2 _ _
  smooth_of_clean := empty_clean
  tends_of_rf := fun h g => (empty_rf h g).2
  value_cb := empty_hclean
  pull_weak := Transverse.pull_weak_aux
  pull_same := Transverse.pull_same_aux
  pull_rf := Transverse.pull_rf_aux
  pull_clean := Transverse.pull_clean_aux
  pull_db := HTransverse.pull_db_aux
  pull_hclean := HTransverse.pull_hclean_aux
  pull_submersion := pull_submersion_aux
  avg_weak := fun h => h.avg_weak_aux
  avg_same := fun h => h.avg_same_aux
  avg_rf := fun h n f g => h.avg_rf_aux (.of_coprod n f g)
  avg_clean := fun h n f g => h.avg_clean_aux (.of_coprod n f g)
  avg_db := fun h => h.avg_db_aux
  avg_hclean := fun h n f g => h.avg_hclean_aux (.of_coprod n f g)
  pair_slice := pair_slice_aux
  pair_avg_slice := pair_avg_slice_aux
  avg_db_slice := avg_db_slice_aux
  avg_db_interior := avg_db_interior_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Distr.calculus_thm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
