module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Convenience for uniform analytic estimates

Specializations and variations of `AEst`, for our `AAll` shorthand.
Name variants so as not to clash with `AEst` dot notation.
Use with standard finite-dimensional spaces only; see `FastBox`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll

open Set Filter Metric
open scoped Topology ContDiff FastNormed FastBox FastBoxCLM

set_option maxSynthPendingDepth 3

variable {E F G H : Type} [FastBox E] [FastBox F] [FastBox G] [FastBox H]
variable {s : Set E} {w v : ℕ → ℝ} {f f' : ℕ → E → F}

theorem via (h : AAll s f w) (h' : ∀ i x, f' i x = f i x) : AAll s f' w :=
  (funext fun i => funext (h' i)) ▸ h

theorem plus (h : AAll s f w) (h' : AAll s f' w) :
    AAll s (fun i x => f i x + f' i x) w :=
  h.add h'

theorem minus (h : AAll s f w) (h' : AAll s f' w) :
    AAll s (fun i x => f i x - f' i x) w :=
  h.sub h'

theorem opp (h : AAll s f w) : AAll s (fun i x => -f i x) w := h.neg

theorem pair {g : ℕ → E → G} (h : AAll s f w) (h' : AAll s g w) :
    AAll s (fun i x => (f i x, g i x)) w :=
  h.prodMk h'

theorem oneProj {f : ℕ → E → F × G} (h : AAll s f w) :
    AAll s (fun i x => (f i x).1) w :=
  h.fst

theorem twoProj {f : ℕ → E → F × G} (h : AAll s f w) :
    AAll s (fun i x => (f i x).2) w :=
  h.snd

theorem derivMap (h : AAll s f w) :
    AAll s (fun i => fderiv ℝ (f i)) w := by
  have hh := h.fderiv
  simp only [div_one] at hh
  exact hh

theorem biline {g : ℕ → E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : AAll s f w) (hg : AAll s g v) :
    AAll s (fun i x => B (f i x) (g i x)) (w * v) :=
  hf.bilin B hg

theorem applyL {g : ℕ → E → F →L[ℝ] G} (hg : AAll s g w) (hf : AAll s f v) :
    AAll s (fun i x => g i x (f i x)) (w * v) :=
  hg.clm_apply hf

theorem times {f g : ℕ → E → ℝ} (hf : AAll s f w) (hg : AAll s g v) :
    AAll s (fun i x => f i x * g i x) (w * v) :=
  hf.mul hg

theorem scale {g : ℕ → E → ℝ} (hg : AAll s g w) (hf : AAll s f v) :
    AAll s (fun i x => g i x • f i x) (w * v) :=
  hg.smul hf

theorem switch (h : AAll s f w) (hw : w = v) : AAll s f v :=
  hw ▸ h

theorem relax (h : AAll s f w) (hw : ∀ i, |w i| ≤ v i) : AAll s f v :=
  h.mono (Asymptotics.isBigO_of_le _ (fun _ => (hw _).trans (le_abs_self _)))

theorem null : AAll s (fun _ _ => (0 : F)) w :=
  AEst.zero (Eventually.of_forall fun _ => one_pos)

theorem constant (c : F) : AAll s (fun _ _ => c) 1 :=
  AEst.const (Eventually.of_forall fun _ => one_pos)
    (Asymptotics.isBigO_const_one ℝ c _)

theorem of_fixed {f : E → F} (hs : IsCompact s) (hf : AnalyticOnNhd ℝ f s) :
    AAll s (fun _ => f) 1 :=
  AEst.fixed_compact hs hf
    ((tendsto_principal.mpr wide_mem).mono_right principal_le_nhdsSet)

theorem ident (hs : IsCompact s) : AAll s (fun _ x => x) 1 :=
  of_fixed hs fun _ _ => analyticAt_id

theorem rebase {ι : Type*} {l : Filter ι} (h : AAll s f w) (n : ι → ℕ) {x : ι → E}
    (hx : ∀ᶠ i in l, x i ∈ s) :
    AEst l x 1 (fun i => f (n i)) (fun i => w (n i)) := by
  refine h.reindex (a := fun i => (n i, x i)) ?_
  intro u hu
  have hu' := eventually_top.mp (eventually_wide.mp hu)
  exact hx.mono fun i hi => hu' (n i) (x i) hi

theorem subdomain (h : AAll s f w) {t} (ht : t ⊆ s) : AAll t f w :=
  h.rebase _ (wide_mem.mono fun _ hx => ht hx)

theorem pre {t : Set F} {g : ℕ → F → G} (hg : AAll t g w) (hf : AAll s f 1)
    (ht : ∀ i, MapsTo (f i) s t) :
    AAll s (fun i x => g i (f i x)) w :=
  AEst.comp (f := fun z => f z.1)
    (hg.rebase _ (wide_mem.mono fun _ hx => ht _ hx)) hf

theorem compact_image (h : AAll s f 1) :
    ∃ K, IsCompact K ∧ ∀ i, MapsTo (f i) s K := by
  obtain ⟨C, _, he⟩ := h.isBigO.exists_pos
  refine ⟨_, isCompact_closedBall 0 C, fun i x hx => ?_⟩
  have he' := eventually_top.mp (eventually_wide.mp he.bound) i x hx
  rw [mem_closedBall_zero_iff]
  simpa only [Pi.one_apply, norm_one, mul_one] using he'

theorem follow {g : F → G} (h : AAll s f 1) (hg : ContDiff ℝ ω g) :
    AAll s (fun i x => g (f i x)) 1 := by
  obtain ⟨_, hk, hm⟩ := h.compact_image
  exact (of_fixed hk fun _ _ => hg.contDiffAt.analyticAt).pre h hm

theorem follow_sub {g : F → G} (h : AAll s f 1) (h' : AAll s f' 1)
    (hd : AAll s (fun i x => f i x - f' i x) w) (hg : ContDiff ℝ ω g) :
    AAll s (fun i x => g (f i x) - g (f' i x)) w := by
  have hslope : ContDiff ℝ ω (fun p : F × F => secantL g p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffAt_secantL (fun _ _ => hg.contDiffAt) le_top
  refine ((((h'.pair h).follow hslope).applyL hd).switch (one_mul _)).via fun _ _ =>
    (secantL_apply (fun _ _ => hg.contDiffAt) (by decide)).symm

/-- If the analytic radii are uniformly large, we can transfer the estimate
using equality of germs on the set. -/
theorem via_germ (h : AAll s f w) (h' : AAll s f' v)
    (he : ∀ i, ∀ x ∈ s, f' i =ᶠ[𝓝 x] f i) :
    AAll s f' w := by
  obtain ⟨r, hr, _, _, hh⟩ := AEst.bound h
  obtain ⟨r', hr', _, _, hh'⟩ := AEst.bound h'
  refine h.congr (eventually_near.mpr ⟨min r r', lt_min hr hr', ?_⟩)
  filter_upwards [hh, hh', wide_mem] with z hf hf' hz x hx
  simp only [mul_one] at hf hf' hx
  exact (hf'.analytic.mono (ball_subset_ball (min_le_right _ _))).eqOn_of_preconnected_of_eventuallyEq
    (hf.analytic.mono (ball_subset_ball (min_le_left _ _))) (convex_ball _ _).isPreconnected
    (mem_ball_self (lt_min hr hr')) (he _ _ hz) hx

theorem integrate {f : ℕ → E × ℝ → F} {a b : ℝ} (h : AAll (s ×ˢ uIcc a b) f w) :
    AAll s (fun i x => ∫ t in a..b, f i (x, t)) w :=
  aEst_intervalIntegral (fun _ ht => h.rebase _ (wide_mem.mono fun _ hx => ⟨hx, ht⟩))

theorem analytic_on (h : AAll s f w) (i) : AnalyticOnNhd ℝ (f i) s := by
  obtain ⟨r, hr, _, _, hh⟩ := AEst.bound h
  exact fun x hx => (eventually_top.mp (eventually_wide.mp hh) i x hx).analytic _
    (mem_ball_self (mul_pos hr one_pos))

theorem postL (B : F →L[ℝ] G) (h : AAll s f w) : AAll s (fun i x => B (f i x)) w :=
  h.clm B

/-! ## Radial integration on the second factor -/

variable {f : ℕ → E × F → G} {s : Set (E × F)}

@[expose] noncomputable def d₂ (f : E × F → G) (x : E × F) : F →L[ℝ] G :=
  (fderiv ℝ f x).comp (.inr ℝ _ _)

theorem secondD (h : AAll s f w) : AAll s (fun i => d₂ (f i)) w :=
  h.derivMap.postL ((ContinuousLinearMap.compL ℝ F (E × F) G).flip (.inr ℝ _ _))

private noncomputable def arc (z : F) (x : E × F) (u : ℝ) : E × F :=
  (x.1, u • (x.2 - z) + z)

private theorem arc_integral {f : E × F → G} {z : F} {x : E × F}
    (hf : ∀ u ∈ uIcc 0 1, AnalyticAt ℝ f (arc z x u)) :
    f x - f (x.1, z) = ∫ u in (0:ℝ)..1, d₂ f (arc z x u) (x.2 - z) := by
  have da u : HasDerivAt (arc z x) (0, x.2 - z) u := by
    have hh := (hasDerivAt_id' u).smul_const (x.2 - z)
    rw [one_smul] at hh
    exact (hasDerivAt_const u x.1).prodMk (hh.add_const z)
  have hi : ContinuousOn (fun u => fderiv ℝ f (arc z x u) (0, x.2 - z)) (uIcc 0 1) :=
    fun u hu => (((hf u hu).fderiv.continuousAt.comp
      (da u).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => (hf u hu).differentiableAt.hasFDerivAt.comp_hasDerivAt u (da u))
    hi.intervalIntegrable
  simp only [Function.comp_apply, arc, one_smul, zero_smul, sub_add_cancel, zero_add] at he
  exact he.symm

/-- Improved estimate in terms of second-variable derivatives after
subtracting at a seed value. -/
theorem radial {k : Set E} {t : Set F} (hs : IsCompact (k ×ˢ t))
    (hc : Convex ℝ t) {z : F} (hz : z ∈ t)
    (h : AAll (k ×ˢ t) f w) (h' : AAll (k ×ˢ t) (fun i => d₂ (f i)) v) :
    AAll (k ×ˢ t) (fun i x => f i x - f i (x.1, z)) v := by
  have hweak := h.minus (h.pre ((ident hs).oneProj.pair (.constant z)) (fun _ _ hx => ⟨hx.1, hz⟩))
  have hd := ident (hs.prod (isCompact_uIcc (a := (0:ℝ)) (b := 1)))
  have hv := hd.oneProj.twoProj.minus (.constant z)
  have ha : AAll ((k ×ˢ t) ×ˢ uIcc 0 1) (fun _ x => arc z x.1 x.2) 1 :=
    hd.oneProj.oneProj.pair (((hd.twoProj.scale hv).switch (one_mul _)).plus (.constant z))
  have hm x (hx : x ∈ k ×ˢ t) u (hu : u ∈ uIcc 0 1) : arc z x u ∈ k ×ˢ t := by
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨hx.1, ?_⟩
    simpa only [arc, add_comm z] using hc.add_smul_sub_mem hz hx.2 hu
  have hda := h'.pre ha (fun _ _ hx => hm _ hx.1 _ hx.2)
  refine ((hda.applyL hv).switch (mul_one _)).integrate.via_germ hweak fun i x hx => ?_
  have hf : ∀ᶠ y in 𝓝 x, ∀ u ∈ uIcc 0 1, AnalyticAt ℝ (f i) (arc z y u) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun u hu =>
      (ha.analytic_on i (x, u) ⟨hx, hu⟩).continuousAt.eventually
        (h.analytic_on i _ (hm x hx u hu)).eventually_analyticAt
  exact hf.mono fun _ hy => arc_integral hy

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Filter Set

/-! ## Unpacking uniform analytic estimates -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : ℕ → E → F}

lemma aAll_iff {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    AAll S f w ↔ ∃ r > 0, ∃ M > 0, ∀ i x, x ∈ S → ABound r (f i) x (M * w i) := by
  have clear r M i x : HolBound (r * 1) (Cplx.extend (f i)) (Cplx.ofReal x) (M * |w i|) ↔
      ABound r (f i) x (M * w i) := by
    rw [mul_one, abs_of_nonneg (hw i), ABound]
  constructor
  · intro h
    obtain ⟨-, r, hr, M, hM, b⟩ := h
    exact ⟨r, hr, M, hM, fun i x hx =>
      (clear ..).mp (eventually_top.mp (eventually_wide.mp b) i x hx)⟩
  · rintro ⟨r, hr, M, hM, b⟩
    exact ⟨Eventually.of_forall (fun _ => zero_lt_one), r, hr, M, hM,
      wide_mem.mono fun z hz => (clear ..).mpr (b _ _ hz)⟩

lemma aAll_one :
    AAll S f 1 ↔ ∃ r > 0, ∃ M > 0, ∀ i x, x ∈ S → ABound r (f i) x M := by
  rw [aAll_iff (w := 1) (fun _ => zero_le_one)]
  simp only [Pi.one_apply, mul_one]

lemma AAll.bound {w : ℕ → ℝ} (h : AAll S f w) (hw : ∀ i, 0 ≤ w i) :
    ∃ r > 0, ∃ M > 0, ∀ i, ∀ x ∈ S, ABound r (f i) x (M * w i) :=
  (aAll_iff hw).mp h

lemma AAll.one (h : AAll S f 1) :
    ∃ r > 0, ∃ M > 0, ∀ i, ∀ x ∈ S, ABound r (f i) x M :=
  aAll_one.mp h

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
