module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.PulseJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl

/-!
# Regular division at the boosted rim

Take a regular quotient at the rim Ω=0, for Ω the depth in tag
coordinates. The estimates use higher jets on a radial segment from
the rim up to depth. When solving in the layer we take this segment
at fixed late time; the same choice also works for the incident and
layer backgrounds. The bounds therefore use numerator estimates
**only on the desired side** of the rim, not through it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Tag after changing to specified depth, fixing angle and late time. -/
def slide (z : V 4 × ℝ) : V 4 :=
  label (z.1 0 - depth z.1 + z.2) z.2 (angle z.1)

@[simp] lemma slide_depth (t : V 4) : slide (t, depth t) = t := by
  rw [slide, sub_add_cancel, label_depth]

/-- Segment to the rim. -/
def cut (t : V 4) (s : ℝ) := slide (t, s * depth t)

variable {t : V 4} {s d : ℝ} {n : ℕ∞ω}

lemma depth_slide (ht : 0 < radius t) (hd : 0 < 1 + d) :
    depth (slide (t, d)) = d := depth_label hd (rad_angle ht)

lemma cut_zero (ht : 0 < radius t) : depth (cut t 0) = 0 := by
  rw [cut, zero_mul, depth_slide ht (by simp)]

lemma Plan.slide_mem {L : Plan} (ht : t ∈ L.chamber) (hd : d ∈ Icc 0 (depth t)) :
    slide (t,d) ∈ L.chamber := by
  have hr := radius_of_nonneg ht.1
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hd.1
  have hθ : angle (slide (t,d)) = angle t := angle_label hp (rad_angle hr)
  have hu : slide (t,d) 0 = t 0 - depth t + d := rfl
  have htime : L.lateTime (slide (t,d)) = L.lateTime t := by
    rw [lateTime, hu, depth_slide hr hp, add_sub_right_comm,
      add_sub_cancel_right, sub_right_comm, lateTime]
  refine ⟨by rw [depth_slide hr hp]; exact hd.1, by rw [htime]; exact ht.2.1, ?_⟩
  rw [low, htime, hu, hθ]
  exact (add_le_add_left (show _ ≤ t 0 by rarith [hd.2]) _).trans ht.2.2

lemma mul_depth_mem (ht : 0 ≤ depth t) (hs : s ∈ Icc 0 1) :
    s * depth t ∈ Icc 0 (depth t) :=
  ⟨mul_nonneg hs.1 ht, mul_le_of_le_one_left ht hs.2⟩

lemma Plan.cut_mem {L : Plan} (ht : t ∈ L.chamber) (hs : s ∈ Icc 0 1) :
    cut t s ∈ L.chamber :=
  slide_mem ht (mul_depth_mem ht.1 hs)

lemma depth_cut_mem (ht : 0 ≤ depth t) (hs : s ∈ Icc 0 1) :
    depth (cut t s) ∈ Icc 0 (depth t) := by
  have h := mul_depth_mem ht hs
  rw [cut, depth_slide (radius_of_nonneg ht) (add_pos_of_pos_of_nonneg zero_lt_one h.1)]
  exact h

lemma cd_slide (ht : 0 < radius t) : ContDiffAt ℝ n slide (t,d) := by
  have hu := (cd_zero (k := n)).comp_contDiffAt (t,d) contDiffAt_fst
  have hd := (cd_depth (k := n) ht).comp (t,d) contDiffAt_fst
  have ha := (cd_angle (k := n) ht).comp (t,d) contDiffAt_fst
  exact ((hu.sub hd).add contDiffAt_snd).tx ((contDiffAt_const.add contDiffAt_snd).smul ha)

lemma fderiv_depth_ne (ht : 0 < radius t) : fderiv ℝ depth t ≠ 0 := by
  intro h
  have e := fderiv_depth ht (tx 0 (angle t))
  rw [h, sp_tx, rad_eq_one.mp (rad_angle ht)] at e
  exact zero_ne_one e

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ## One point controlling the jet -/

private lemma control [CompleteSpace F] (ht : 0 < radius t) {f : V 4 → F}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (k+1 : ℕ) (f ∘ slide) (t, s * depth t))
    (he : ∀ᶠ y in 𝓝 (cut t 0), depth y = 0 → f y = 0) :
    ContDiffAt ℝ k (Division.quot depth f) t ∧
    ∃ s ∈ Icc (0 : ℝ) 1, jnorm k (Division.quot depth f) t ≤
      k.factorial * jnorm (k+1) (f ∘ slide) (t, s * depth t) * max 1 (jnorm k depth t) ^ k := by
  have hm : ContinuousOn
      (fun s => jnorm (k+1) (f ∘ slide) (t, s * depth t)) (Icc (0 : ℝ) 1) :=
    fun s hs => ((hc s hs).continuousAt_jnorm.comp (f := fun s => (t, s * depth t))
      (continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const))).continuousWithinAt
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hm
  have hg : ∀ᶠ y in 𝓝 t, f y = (f ∘ slide) (y, depth y) - (f ∘ slide) (y, 0) := by
    rw [cut, zero_mul] at he
    have hct : ContinuousAt (fun y => slide (y, 0)) t :=
      (cd_slide (n := 0) ht).continuousAt.comp (f := fun y => (y,0))
        (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hct.eventually he, near_radius ht] with y hy hr
    rw [Function.comp_apply, Function.comp_apply, slide_depth, hy (depth_slide hr (by simp)), sub_zero]
  have h := Division.jnorm_quot (cd_depth ht) (fderiv_depth_ne ht) hg hc (fun _ hh => hm hh)
  exact ⟨h.1, s, hs, h.2⟩

variable {x : Hy (V 4)} {x₀ : V 4}

lemma slide_jet (hx : ExteriorTag x x₀) {s : Hy ℝ} {s₀ : ℝ} (hs : Near (𝓝 s₀) s) :
    NearJet k slide slide (x, s * depth x) (x₀, s₀ * depth x₀) :=
  (cd_slide hx.pos₀).nearJet (hx.near.prodMk (hs.mul hx.near_depth))

lemma ExteriorTag.reduce (hx : ExteriorTag x x₀) {s : Hy ℝ} {s₀ : ℝ}
    (hs : Near (𝓝 s₀) s) (hi : Ev (s ∈ Icc 0 1)) :
    ExteriorTag (cut x s) (cut x₀ s₀) where
  near := (slide_jet (k := 0) hx hs).near
  nonneg := (hx.nonneg.and hi).mono (fun h => (depth_cut_mem h.1 h.2).1)

lemma IncidentTag.reduce (hx : IncidentTag x x₀) {s : Hy ℝ} {s₀ : ℝ}
    (hs : Near (𝓝 s₀) s) (hi : Ev (s ∈ Icc 0 1)) :
    IncidentTag (cut x s) (cut x₀ s₀) where
  toExteriorTag := hx.toExteriorTag.reduce hs hi
  upper := by
    filter_upwards [hx.nonneg, hi, hx.upper] with i hx hi hu using (depth_cut_mem hx hi).2.trans hu

section
variable [CompleteSpace F] {f : Hy (V 4 → F)}

private lemma pull_div (hx : ExteriorTag x x₀)
    (hc : ∀ (s : Hy ℝ) (s₀ : ℝ), Near (𝓝 s₀) s → Ev (s ∈ Icc 0 1) →
      Ev (ContDiffAt ℝ (k+1 : ℕ) f (cut x s)))
    (he : Ev (∀ᶠ y in 𝓝 (cut x 0), depth y = 0 → f y = 0)) :
    ∃ (s : Hy ℝ) (s₀ : ℝ), Near (𝓝 s₀) s ∧ Ev (s ∈ Icc 0 1) ∧
      ∀ (b : Budget) (A : Hy ℝ), JetAt b (k+1) A f (cut x s) →
        JetAt b k A (Division.quot depth f) x := by
  have hc' : Ev (∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (k+1 : ℕ) (f ∘ slide) (x, s * depth x)) := by
    rw [ev_forall]
    intro s
    rw [ev_imp]
    intro hi
    obtain ⟨s₀, -, hs⟩ := near_of_isCompact isCompact_Icc hi
    filter_upwards [hc s s₀ hs hi, hx.pos] with i h hr using h.comp (f := slide) _ (cd_slide hr)
  have ha := ((hx.pos.and hc').and he).mono (fun h => control h.1.1 h.1.2 h.2)
  obtain ⟨s, hs⟩ := ev_exists.mp ha.right
  obtain ⟨s₀, -, hs₀⟩ := near_of_isCompact isCompact_Icc hs.left
  refine ⟨s, s₀, hs₀, hs.left, fun b A hj => ?_⟩
  have hp := ((jet_of_near (slide_jet hx hs₀)).comp_left hj (.const _)).bound
  have hm := Budget.PowClosed.const k
    (Budget.Bound.max (.refl _) (jet_of_near (b := b) (k := k) hx.jet_depth).bound)
  exact JetAt.of_bound (((Budget.Bound.const (k.factorial : ℝ)).mul_left hp).mul_right hm)
    (ha.left.and hs.right)

lemma jet_div {b : Budget} {A : Hy ℝ}
    (hx : ExteriorTag x x₀)
    (hf : ∀ (s : Hy ℝ) (s₀ : ℝ), Near (𝓝 s₀) s → Ev (s ∈ Icc 0 1) →
      JetAt b (k+1) A f (cut x s))
    (he : Ev (∀ᶠ y in 𝓝 (cut x 0), depth y = 0 → f y = 0)) :
    JetAt b k A (Division.quot depth f) x := by
  obtain ⟨s, s₀, hs, hi, h⟩ := pull_div hx (fun _ _ hs hi => (hf _ _ hs hi).cd) he
  exact h b A (hf _ _ hs hi)

lemma near_zero_div (hx : ExteriorTag x x₀)
    (hf : ∀ (s : Hy ℝ) (s₀ : ℝ), Near (𝓝 s₀) s → Ev (s ∈ Icc 0 1) →
      NearJet (k+1) f (fun _ => 0) (cut x s) (cut x₀ s₀))
    (he : Ev (∀ᶠ y in 𝓝 (cut x 0), depth y = 0 → f y = 0)) :
    NearJet k (Division.quot depth f) (fun _ => 0) x x₀ := by
  obtain ⟨s, s₀, hs, hi, h⟩ := pull_div hx (fun _ _ hs hi => (hf _ _ hs hi).cd) he
  specialize hf s s₀ hs hi
  refine near_of_jet (h .base _ ⟨hf.cd, .refl _⟩) ?_ hx.near
  rw [Budget.strict_base, ← near_zero_iff]
  simpa only [jnorm_const, norm_zero] using hf.jnorm

end

/-! ## Real regularity -/

namespace Boost
variable {b : Boost} {f : V 4 → F}

/-- Divide by Ω, including across simple zeros. -/
def divide (b : Boost) (f : V 4 → F) := Division.quot depth (b.atTag f) ∘ b.tag

/-- Germ of vanishing at the rim. -/
def Vanishes (b : Boost) (f : V 4 → F) (t : V 4) :=
  ∀ᶠ q in 𝓝 (b.cast t), b.Ω q = 0 → f q = 0

namespace Site
variable (h : b.Site t)
include h

lemma divide_cast :
    b.divide f (b.cast t) = Division.quot depth (b.atTag f) t :=
  congrArg (Division.quot depth (b.atTag f)) h.source.tag_cast

lemma atTag_divide :
    b.atTag (b.divide f) =ᶠ[𝓝 t] Division.quot depth (b.atTag f) :=
  h.eventually.mono (fun _ hy => hy.divide_cast)

omit [NormedSpace ℝ F] in
lemma vanishes (he : b.Vanishes f t) :
    ∀ᶠ y in 𝓝 t, depth y = 0 → b.atTag f y = 0 := by
  filter_upwards [h.cast_iff.mp he, h.eventually] with y he hy hd using he (hy.omega.trans hd)

lemma divide_eq :
    ∀ᶠ q in 𝓝 (b.cast t), b.Ω q ≠ 0 →
      b.divide f q = (b.Ω q)⁻¹ • f q := by
  rw [h.cast_iff]
  filter_upwards [h.eventually] with y hy
  rw [hy.omega, hy.divide_cast, Division.quot]
  exact fun hn => ite_eq_right hn

lemma divide_cd [CompleteSpace F] (he : b.Vanishes f t) (hn : n ≤ ∞)
    (hf : ContDiffAt ℝ (n+1) f (b.cast t)) :
    ContDiffAt ℝ n (b.divide f) (b.cast t) := by
  apply h.source.cd_iff.mp
  have hc : ContDiffAt ℝ n (Division.quot depth (b.atTag f)) t :=
    Division.contDiffAt_quot hn (cd_depth h.source.pos) (hf.comp t h.cd_cast)
      (fderiv_depth_ne h.source.pos) (h.vanishes he)
  exact hc.congr_of_eventuallyEq h.atTag_divide

lemma divide_regular [CompleteSpace F] (he : b.Vanishes f t) (hn : n ≤ ∞)
    (hf : ∀ᶠ q in 𝓝 (b.cast t), ContDiffAt ℝ (n+1) f q) :
    ∀ᶠ q in 𝓝 (b.cast t), ContDiffAt ℝ n (b.divide f) q := by
  rw [h.cast_iff]
  filter_upwards [h.eventually, h.cast_iff.mp he.eventually_nhds, h.cast_iff.mp hf]
    with y hy he hf using hy.divide_cd he hn hf

end Site
end Boost

/-! ## Background division -/

variable [Request] [Design] [Scene] [Sparse]

namespace Plan
variable {L : Plan} {G : Hy Rep}

private lemma incident (ho : L.Ok k) (hg : L.IncBase G) : L.IncRef G where
  toIncBase := hg
  divisor := by
    refine ⟨L.inc.divide (Coord.weyl G), ?_, ?_⟩
    · intro x x₀ hx
      filter_upwards [(hx.home ho).site, hg.sound _ _ hx, hg.edge _ _ hx]
        with i hs hm he
      have hc : ∀ᶠ q in 𝓝 (L.inc.cast x), ContDiffAt ℝ (∞+1) (Coord.weyl G) q :=
        (Sound.eventually hm).mono (fun _ hy => hy.metric.weyl_contDiffAt (by decide))
      filter_upwards [hs.divide_regular he le_rfl hc, hs.divide_eq (f := Coord.weyl G)]
        with q hc he
      exact ⟨hc, fun h => he h.ne'⟩
    · intro x x₀ hx j
      have hz := hx.reduce (Near.const 0)
        (.of_forall (left_mem_Icc.mpr zero_le_one))
      have he := ((hz.home ho).site.and (hg.edge _ _ hz)).mono (fun h => h.1.vanishes h.2)
      exact (jet_div hx.toExteriorTag
        (fun _ _ hs hi => hg.metric.weyl ho (hx.reduce hs hi) (j+1)) he).congr
        ((hx.home ho).site.mono (fun h => h.atTag_divide))

private lemma layer (hg : L.LayerBase G) : L.LayerLimit G where
  sound := hg.sound
  shows x x₀ hx j := by
    refine ⟨(hg.estimate _ _ hx j).1, fun hd => ?_⟩
    let f : Hy (V 4 → T4 4) := fun q => (m ^ 2)⁻¹ • Coord.weyl G q
    have hz := hx.reduce (Near.const 0)
      (.of_forall (left_mem_Icc.mpr zero_le_one))
    have he : Ev (∀ᶠ y in 𝓝 (cut x 0), depth y = 0 → L.ref.atTag f y = 0) := by
      filter_upwards [hz.source_ref L, hg.edge _ _ hz] with i hs he
      apply Boost.Site.vanishes hs
      filter_upwards [he] with q he hq
      simp only [f, he hq, smul_zero]
    refine (near_zero_div hx (fun _ _ hs hi =>
      (hg.estimate _ _ (hx.reduce hs hi) (j+1)).2) he).congr ?_ .rfl
    filter_upwards [hd, hx.source_ref L] with i hd hs
    filter_upwards [continuous_depth.continuousAt.eventually (lt_mem_nhds hd),
      Boost.Site.eventually hs] with y hd hy
    rw [Division.quot, ite_eq_right hd.ne']
    simp only [Boost.atTag, Boost.divided, hy.omega]
    rw [smul_comm]

end Plan

lemma giveDivision : DivisionAPI where
  inc ho _ hg := Plan.incident ho hg
  layer _ _ hg := Plan.layer hg

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.giveDivision

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
