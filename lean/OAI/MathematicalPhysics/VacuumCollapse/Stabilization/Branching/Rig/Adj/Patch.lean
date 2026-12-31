module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
public import Mathlib.MeasureTheory.Group.Integral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Spatial patches for the adjoint test

Masks, recentered data and weight extension.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Cyl SmoothBranching.Rig.Adj.Mode MeasureTheory SmoothBranching.Render SmoothBranching.Micro

section

/-! ## Spatial masks

The torus variable is a recentered spatial (i.e. spacetime) point,
extended periodically. Our masks are nested strictly within the working
annulus of both Spaces and Exit. -/

/-- Closed annulus. -/
def ring (l u : ℝ) : Set X4 := {x | rad x ∈ Icc l u}

abbrev ann := ring (1/128) (1/5)
abbrev heart := ring (1/64) (1/8)
abbrev middle := ring 0.013 0.14
abbrev shell := ring 0.011 0.16
abbrev outer := ring 0.009 0.18

variable {l u a b' : ℝ} {x : X4}

lemma mem_ring : x ∈ ring l u ↔ rad x ∈ Icc l u := Iff.rfl

lemma ring_mono (hl : l ≤ a) (hu : b' ≤ u) : ring a b' ⊆ ring l u :=
  fun _ h => Icc_subset_Icc hl hu h

lemma ring_inner (hl : l < a) (hu : b' < u) : ring a b' ⊆ interior (ring l u) := by
  have h := (isOpen_Ioo.preimage continuous_rad).subset_interior_iff.mpr
    (show rad ⁻¹' Ioo l u ⊆ ring l u from fun _ h => Ioo_subset_Icc_self h)
  exact fun _ e => h ⟨hl.trans_le e.1, e.2.trans_lt hu⟩

lemma ring_compact (l u : ℝ) : IsCompact (ring l u) :=
  (isCompact_rad_le u).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ e => e.2)

lemma heart_inside : heart ⊆ middle := ring_mono (by norm_num) (by norm_num)
lemma middle_inside : middle ⊆ shell := ring_mono (by norm_num) (by norm_num)
lemma shell_inside : shell ⊆ outer := ring_mono (by norm_num) (by norm_num)
lemma outer_ann : outer ⊆ ann := ring_mono (by norm_num) (by norm_num)
lemma shell_ann : shell ⊆ ann := shell_inside.trans outer_ann
lemma middle_ann : middle ⊆ ann := middle_inside.trans shell_ann
lemma heart_ann : heart ⊆ ann := heart_inside.trans middle_ann

lemma ann_norm (hx : x ∈ ann) : ‖x‖ < 1/4 :=
  ((norm_le_rad x).trans hx.2).trans_lt (by norm_num)

lemma ann_wrap (hx : x ∈ ann) : wrap x = x := wrap_eq ((ann_norm hx).trans (by norm_num))

lemma ann_rad (hx : x ∈ ann) : 0 < rad x := lt_of_lt_of_le (by norm_num) hx.1

lemma ann_ne (hx : x ∈ ann) : x ≠ 0 := by
  rintro rfl
  simpa using ann_rad hx

def rise (l u : ℝ) (x : X4) : ℝ := Real.smoothTransition ((rad x - l)/(u-l))

lemma rise_bounds (l u : ℝ) (x : X4) : rise l u x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma rise_low (h : l < u) (hx : rad x < l) :
    rise l u =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_nonneg.mpr h.le))

lemma rise_high (h : l < u) (hx : u < rad x) :
    rise l u =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div₀ (sub_pos.mpr h)).mpr (sub_le_sub_right hy.le _))

lemma rise_cd (hp : 0 < l) (h : l < u) : ContDiff ℝ ∞ (rise l u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (rise_low h (by simpa))
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    (((contDiffAt_rad hx).sub contDiffAt_const).div_const _)

/-- Stellar mask with inner and outer transition bands. -/
def mask (l a c u : ℝ) (x : X4) := rise l a x - rise c u x

structure Cut (s t : Set X4) (η : X4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  bounds (x : X4) : η x ∈ Icc 0 1
  on_ {x : X4} : x ∈ s → η =ᶠ[𝓝 x] fun _ => 1
  off {x : X4} : x ∉ t → η =ᶠ[𝓝 x] fun _ => 0
  away : t ⊆ interior ann

lemma cut {p q : ℝ} (h : 1/128 < l ∧ l < a ∧ a < p ∧ p ≤ q ∧ q < b' ∧ b' < u ∧ u < 1/5) :
    Cut (ring p q) (ring l u) (mask l a b' u) := by
  obtain ⟨h, hl, hp, hpq, hq, hu, g⟩ := h
  have hab := hp.trans (hpq.trans_lt hq)
  have pl : 0 < l := lt_trans (by norm_num) h
  refine ⟨(rise_cd pl hl).sub (rise_cd ((pl.trans hl).trans hab) hu),
    fun x => ?_, fun {x} hx => ?_, fun {x} hx => ?_, ring_inner h g⟩
  · obtain ⟨hl0, hl1⟩ := rise_bounds l a x
    obtain ⟨hu0, hu1⟩ := rise_bounds b' u x
    rw [mem_Icc, mask]
    refine ⟨?_, sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg hl1 hu0)⟩
    rcases lt_or_ge (rad x) b' with e|e
    · rw [(rise_low hu e).eq_of_nhds, sub_zero]; exact hl0
    · rw [(rise_high hl (hab.trans_le e)).eq_of_nhds]; exact sub_nonneg.mpr hu1
  · simpa only [sub_zero] using! (rise_high hl (hp.trans_le hx.1)).fun_sub (rise_low hu (hx.2.trans_lt hq))
  · rw [mem_ring, mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with e|e
    · simpa only [sub_self] using! (rise_low hl e).fun_sub (rise_low hu ((e.trans hl).trans hab))
    · simpa only [sub_self] using! (rise_high hl ((hab.trans hu).trans e)).fun_sub (rise_high hu e)

/-- Spatial cutoff, the difference of one radial step at two dyadic scales. -/
def part := mask 0.020 0.026 0.080 0.104

def innerMask := mask 0.013 0.014 0.13 0.14
def outerMask := mask 0.011 0.012 0.15 0.16
def farMask := mask 0.009 0.010 0.17 0.18

abbrev plateau := ring 0.029 0.070

theorem part_cut : Cut plateau heart part := by
  have h : Cut plateau (ring 0.020 0.104) part := cut (by norm_num)
  have hs : ring 0.020 0.104 ⊆ heart := ring_mono (by norm_num) (by norm_num)
  exact ⟨h.smooth, h.bounds, h.on_, fun hx => h.off (fun e => hx (hs e)), ring_inner (by norm_num) (by norm_num)⟩

theorem inner_cut : Cut heart middle innerMask := cut (by norm_num)
theorem outer_cut : Cut middle shell outerMask := cut (by norm_num)
theorem far_cut : Cut shell outer farMask := cut (by norm_num)

variable {s t : Set X4} {η : X4 → ℝ}

theorem Cut.ts (h : Cut s t η) : tsupport η ⊆ t :=
  fun _ hx => by_contra fun e => (notMem_tsupport_iff_eventuallyEq.mpr (h.off e)) hx

theorem Cut.testMask (h : Cut s t η) : TestMask η where
  smooth := h.smooth
  compact := ⟨ann, ring_compact _ _, fun _ hx => ⟨ann_ne hx, ann_norm hx⟩,
    (subset_tsupport η).trans (h.ts.trans (h.away.trans interior_subset))⟩
  supp := h.ts.trans h.away

/-! ## Recentered data

An Atlas holds the physical data and escapes for one of the two
tests. Profile is data already recentered. -/

structure Profile where
  B : BlockField
  ref : Tensor
  g : Tensor
  w : X4 → ℝ
  a : X4 → ℝ
  f : Exit.Symbol

structure Atlas extends Setup where
  c : Adj.Mode
  w : Hy (X4 → ℝ)
  a : Hy (X4 → ℝ)
  f : Hy Exit.Symbol

def Atlas.metField (a : Atlas) : Hy Tensor :=
  match a.c with
  | .mild => a.ref
  | .wild => a.g

def Atlas.atIndex (a : Atlas) : Hy (ℤ → Profile) :=
  fun j => ⟨recenter j a.B, recenter j a.ref, recenter j a.metField, recenter j a.w,
    recenter j a.a, Exit.F j a.f⟩

variable [Zoom] [Depth]

structure Valid (d : Atlas) : Prop extends World d.toSetup where
  cert : Exit.Certificate d.c.coarse d.c.δ d.p d.metField d.w d.a d.f
  mild_one : d.c = .mild → Ev (d.w = fun _ => 1)
  thin : d.c = .wild → Exit.Thin (d.metField - d.ref) d.w

theorem World.has_atlas {d : Setup} (h : World d) (c : Adj.Mode) :
    ∃ a : Atlas, a.toSetup = d ∧ a.c = c ∧ Valid a := by
  cases c
  · obtain ⟨a, f, hc⟩ := h.mild
    exact ⟨⟨d, .mild, fun _ => 1, a, f⟩, rfl, rfl, h, hc, fun _ => .of_forall rfl, fun e => by cases e⟩
  · obtain ⟨w, a, f, hc, ht⟩ := h.wild
    exact ⟨⟨d, .wild, w, a, f⟩, rfl, rfl, h, hc, fun e => (by cases e), fun _ => ht⟩

/-- The recentered data are valid (at one annulus). -/
structure Sound (c : Adj.Mode) (d : Hy Profile) : Prop extends
    Exit.Patch c.coarse c.δ d.g d.w d.a d.f where
  escape : ∃ p : Hy ℕ, Ev (Damping.Escape d.g p Exit.rate d.a d.f)
  refBound (n : ℕ) : d.ref ≲g[mac, cdGauge n] 1
  metricCd : Ev (IsCd 2 d.g)
  base : GoodMetric (met d.ref)
  block : GoodBlock d.B
  mild : c = .mild → Ev (d.g = d.ref ∧ d.w = fun _ => 1)
  wild : c = .wild → ∀ x : Hy X4, Ev (x ∈ ann) →
    JetAt subp 300 (Mode.wild.eps (d.w x)) (fun y => (d.g - d.ref) (x + r • y)) 0

theorem Valid.sound {a : Atlas} (h : Valid a) (j : Hy ℤ) : Sound a.c (a.atIndex j) where
  toPatch := h.cert.patch j
  escape := ⟨_, h.cert.local_escape.mono fun g => g j⟩
  refBound n := (h.refBound n).map (.of_forall fun _ g => CdBall.recenter g j)
  metricCd := by
    obtain ⟨_,g,_⟩ := h.refBound 2
    filter_upwards [g,h.metricCd] with _ g f
    apply IsCd.recenter
    unfold Atlas.metField; cases a.c
    · exact g.isCd
    · exact f
  base :=
    { bound := fun n => (h.base.bound n).map (.of_forall fun _ g => CdBall.recenter g j)
      range := by
        obtain ⟨K, hK, h⟩ := h.base.range
        exact ⟨K, hK, h.mono fun g => ⟨g.1, g.2.1, fun x hx => g.2.2 (dy j x) (by simpa)⟩⟩ }
  block :=
    { bound := fun n => (h.block.bound n).map (.of_forall fun _ g => CdBall.recenter g j)
      range := by
        obtain ⟨K, hK, h⟩ := h.block.range
        exact ⟨K, hK, h.mono fun g => ⟨g.1, g.2.1, fun x hx => g.2.2 (dy j x) (by simpa)⟩⟩ }
  mild hc := by
    filter_upwards [h.mild_one hc] with _ g
    simp only [Atlas.atIndex, Atlas.metField, hc, g]
    exact ⟨trivial, rfl⟩
  wild hc x hx := h.thin hc j x hx

/-! ## Extending to torus -/

/-- The weight on the torus. -/
def Profile.W (d : Profile) : X4 → ℝ :=
  wrapFun fun y => 1 + farMask y * (d.w y - 1)

variable {c : Adj.Mode} {d : Hy Profile} {x : Hy X4}

omit [Zoom] [Depth] in
theorem W_eq {d : Profile} {x : X4} (hx : x ∈ shell) :
    d.W =ᶠ[𝓝 x] d.w := by
  filter_upwards [far_cut.on_ hx, continuous_norm.continuousAt.eventually
    (gt_mem_nhds ((ann_norm (shell_ann hx)).trans (by norm_num : (1:ℝ)/4 < 1/2)))] with y e hy
  rw [Profile.W, wrapFun_eq _ hy, e, one_mul, add_sub_cancel]

omit [Zoom] [Depth] in
theorem W_far {d : Profile} {x : X4} (hx : wrap x ∉ outer) :
    d.W x = 1 := by
  rw [Profile.W, wrapFun, (far_cut.off hx).eq_of_nhds, zero_mul, add_zero]

namespace Sound

variable (h : Sound c d)
include h

lemma mild_W (hc : c = .mild) : Ev (d.W = fun _ => 1) := by
  filter_upwards [h.mild hc] with _ g
  ext x; simp [Profile.W, wrapFun, g.2]

lemma W_one (x : Hy X4) : Ev (1 ≤ d.W x) := by
  filter_upwards [h.one] with _ g
  by_cases e : wrap x ∈ outer
  · exact le_add_of_nonneg_right (mul_nonneg (far_cut.bounds _).1 (sub_nonneg.mpr (g _ (outer_ann e))))
  · exact ge_of_eq (W_far e)

lemma Wpos (x : Hy X4) : Ev (0 < d.W x) := (h.W_one x).mono (lt_of_lt_of_le one_pos)

lemma W_same (hx : Ev (wrap x ∈ ann)) :
    d.W x ≐ 1 + farMask (wrap x) * d.w (wrap x) := by
  have h0 : Ev (d.W x = 1 + farMask (wrap x) * d.w (wrap x) - farMask (wrap x)) :=
    .of_forall (by intro; rw [Profile.W, wrapFun, mul_sub, mul_one, add_sub_assoc])
  have he : Ev (1 ≤ d.w (wrap x)) := by
    filter_upwards [hx, h.one] with _ hx g using g _ hx
  have hg : Ev (0 ≤ farMask (wrap x) ∧ farMask (wrap x) ≤ 1) := .of_forall (far_cut.bounds _)
  ugrow [he, hg, h0, h.W_one x]

variable [Early] [Slow]

lemma Wsmall (x : Hy X4) : c.δ * d.W x ≲[subp] 1 := by
  by_cases hx : Ev (wrap x ∈ outer)
  · have hx := hx.mono fun e => outer_ann e
    have hg : Ev (0 ≤ farMask (wrap x) ∧ farMask (wrap x) ≤ 1) := .of_forall (far_cut.bounds _)
    ugrow [hg, h.W_same hx, h.size hx, c.δpos, c.δsmall]
  · have e : Ev (d.W x = 1) := (ev_not.mpr hx).mono W_far
    ugrow [e, c.δsmall, c.δpos]

end Sound

omit [Zoom] [Depth] in
lemma wrap_add {x y : X4} (h : ‖wrap x + y‖ < 1/2) :
    wrap (x + y) = wrap x + y := by
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [← wrap_grid (x+y) j, add_right_comm, hj, wrap_eq h]

omit [Zoom] [Depth] in
lemma far_lip (x y : Hy X4) :
    farMask (wrap x) - farMask (wrap y) ≲ ‖wrap x - wrap y‖ := by
  obtain ⟨K, hK⟩ := far_cut.smooth.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : X4) (1/2)) (isCompact_closedBall ..)
  have h (x : X4) : wrap x ∈ Metric.closedBall (0 : X4) (1/2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_wrap x
  have g : Ev (|farMask (wrap x) - farMask (wrap y)| ≤ K * ‖wrap x - wrap y‖) :=
    .of_forall (by intro; rw [← Real.dist_eq, ← dist_eq_norm_sub]; exact hK.dist_le_mul _ (h _) _ (h _))
  ugrow [g]

namespace Sound

variable (h : Sound c d)
include h
variable [Early] [Slow]

lemma W_temper (x y : Hy X4) :
    d.W x ≲[subp] d.W y * (1 + ‖y-x‖ / c.δ)^10 := by
  by_cases hx : Ev (wrap x ∈ outer)
  swap
  · have e : Ev (d.W x = 1) := (ev_not.mpr hx).mono W_far
    ugrow [e, h.W_one y, c.δpos]
  have hx := hx.mono fun e => outer_ann e
  by_cases hy : Ev (‖y-x‖ < 1/4)
  swap
  · ugrow [hy, h.Wsmall x, h.W_one y, c.δpos]
  have e : Ev (‖wrap y - wrap x‖ = ‖y-x‖) := by
    filter_upwards [hx, hy] with _ hx hy
    have g := wrap_add (lt_of_le_of_lt (norm_add_le ..)
      ((add_lt_add (ann_norm hx) hy).trans_eq (by norm_num)))
    rw [add_sub_cancel] at g
    rw [g, add_sub_cancel_left]
  have lip : farMask (wrap y) - farMask (wrap x) ≲ ‖y-x‖ := by ugrow [e, far_lip y x]
  by_cases he : Ev (wrap y ∈ outer)
  swap
  · have g : Ev (farMask (wrap y) = 0) := (ev_not.mpr he).mono fun e => (far_cut.off e).eq_of_nhds
    ugrow [g, lip, h.W_same hx, h.size hx, h.W_one y, c.δpos]
  have he := he.mono fun e => outer_ann e
  have hy1 : Ev (1 ≤ d.w (wrap y)) := by
    filter_upwards [he, h.one] with _ he g using g _ he
  have hy0 : Ev (0 ≤ farMask (wrap y)) := .of_forall (far_cut.bounds _).1
  ugrow [h.tempered he hx, h.size hx, e, c.δpos, h.W_same hx, h.W_same he, lip, hy1, hy0]

omit [Slow]

lemma w_sj (hx : Ev (x ∈ ann)) (n : ℕ) : SJ subp n (sc c.δ) x (d.w x) d.w :=
  (SJ.sc_jet (c.δpos.mono ne_of_gt)).mpr (h.Wjet hx n)

lemma W_cont : Ev (Continuous d.W) := by
  have g : Ev (∀ x ∈ ann, ContDiffAt ℝ 0 d.w x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h.w_sj hx 0).cd
  filter_upwards [g] with _ g
  have t : ContDiff ℝ 0 (fun x => farMask x * (d.w x - 1)) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases e : x ∈ outer
    · exact (far_cut.smooth.of_le (by decide)).contDiffAt.mul
        ((g x (outer_ann e)).sub contDiffAt_const)
    · apply contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [far_cut.off e] with y hy using by rw [hy, zero_mul]
  have s : Cyl.Short (fun x => farMask x * (d.w x - 1)) :=
    far_cut.testMask.toMask.short.smul_left (fun x => d.w x - 1)
  exact continuous_const.add (s.contDiff_wrap t).continuous

attribute [local instance] qvol_prob

lemma W_slice :
    sliceMax (fun x => √(d.W x)) ≲g[subp, Gauge.L2 qvol] 1 := by
  let f : Hy (ℝ → ℝ) := sliceMax (fun x => √(d.W x))
  have hi : Ev (Integrable (fun t => ‖f t‖ ^ 2) qvol) := h.W_cont.mono fun g =>
    ((continuous_sliceMax g.sqrt).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨_, hi.mono (fun g => Gauge.ball.lof_integrable_sq g), ?_⟩
  obtain ⟨w, hw, cost⟩ := h.cost
  have e : Ev (∫ t, ‖f t‖ ^ 2 ∂qvol ≤ 1 + ((∫ t, w t) + ∫ t, w t)) := by
    filter_upwards [h.W_cont, hi, hw, show Ev (∀ x, 1 ≤ d.W x) from ev_forall.mpr h.W_one, h.one] with _ hc hi hw h1 hw1
    obtain ⟨_, hj, hp, hb⟩ := hw
    have hj' := hj.comp_sub_right 1
    have i₁ : Integrable w qvol := hj.integrableOn
    have i₂ : Integrable (fun t => w (t - 1)) qvol := hj'.integrableOn
    have i₃ : Integrable (fun t => w t + w (t - 1)) qvol := i₁.add i₂
    calc
      _ ≤ ∫ t, 1 + (w t + w (t-1)) ∂qvol := ?_
      _ ≤ _ := by
        rw [integral_add (integrable_const _) i₃,
          integral_const, probReal_univ, one_smul, integral_add i₁ i₂]
        refine add_le_add le_rfl (add_le_add (setIntegral_le_integral hj (.of_forall hp)) ?_)
        rw [← integral_sub_right_eq_self w 1]
        exact setIntegral_le_integral hj' (.of_forall (fun _ => hp _))
    apply setIntegral_mono_on hi ((integrable_const _).add i₃) measurableSet_Icc
    rintro t ⟨tl, tu⟩
    obtain ⟨x, _, e⟩ := sliceMax_attains hc.sqrt t
    dsimp only [f]
    rw [← e, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (zero_le_one.trans (h1 _))]
    let y := wrap (tx t x)
    by_cases hy : y ∈ outer
    swap
    · rw [W_far hy]
      exact le_add_of_nonneg_right (add_nonneg (hp _) (hp _))
    have he : y 0 = t ∨ y 0 = t-1 := by
      rcases lt_or_ge t (1/2) with h|h
      · have eg : ⌊t + 1/2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        left; simp [y, wrap, grid, eg, -one_div]
      · have eg : ⌊t + 1/2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        right; simp [y, wrap, grid, eg, -one_div]
    rw [Profile.W, wrapFun]
    refine add_le_add le_rfl ((mul_le_of_le_one_left ?_ ?_).trans ?_)
    · exact sub_nonneg.mpr (hw1 _ (outer_ann hy))
    · exact (far_cut.bounds _).2
    · refine (sub_le_self _ zero_le_one).trans ((hb y (outer_ann hy)).trans ?_)
      rcases he with e|e
      · rw [e]; exact le_add_of_nonneg_right (hp _)
      · rw [e]; exact le_add_of_nonneg_left (hp _)
  ugrow [cost, e]

end Sound
end

/-! ## Macro compactness -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Having level-2 shadow in a prescribed set. -/
structure Ghost (x X : Hy E) : Prop where
  std : Std 2 X
  near : dist x X ≺[mac] 1

def Fits (x : Hy E) (p : Hy (E → Prop)) : Prop :=
  ∃ X : Hy E, Ghost x X ∧ Ev (p X)

variable {x X z : Hy E} {p : Hy (E → Prop)} {y Y : Hy F} {q : Hy (F → Prop)}

namespace Ghost
open SmoothBranching.Extensions

lemma prod (h : Ghost x X) (g : Ghost y Y) : Ghost (x, y) (X, Y) where
  std := by ustd [h.std, g.std]
  near := by
    simp only [Prod.dist_eq]
    have : Ev (max (dist x X) (dist y Y) = dist x X ∨ max (dist x X) (dist y Y) = dist y Y) :=
      .of_forall (max_choice ..)
    ugrow [this, h.near, g.near]

lemma pert (h : Ghost x X) (he : dist z x ≺[mac] 1) : Ghost z X where
  std := h.std
  near := by
    have : Ev (dist z X ≤ dist z x + dist x X) := .of_forall (dist_triangle ..)
    ugrow [this, h.near, he, show Ev (0 ≤ dist z X) from .of_forall dist_nonneg]

lemma nearAt (h : Ghost x X) : NearAt 2 (𝓝 X) x :=
  (nearAt_nhds_iff h.std).mpr h.near

lemma map (h : Ghost x X) {f : Hy (E → F)} (hs : Std 2 f) (hc : Ev (ContinuousAt f X)) :
    Ghost (f x) (f X) where
  std := by ustd [hs, h.std]
  near := (nearAt_nhds_iff (by ustd [hs, h.std])).mp (h.nearAt.map hs hc)

lemma bound (h : Ghost x X) : ‖x‖ ≲[mac] 1 := by
  have : Ev (‖x‖ ≤ dist x X + ‖X‖) := .of_forall (by intro; simpa using dist_triangle x X 0)
  ugrow [this, h.near, (h.std.map norm).level_bound]

lemma unique (h : Ghost x X) {Y : Hy E} (g : Ghost x Y) : Ev (X = Y) :=
  nearAt_unique h.std g.std h.nearAt g.nearAt

lemma jet [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Ghost x X)
    {f : Hy (E → F)} (hs : Std 2 f) {n : ℕ} (hc : Ev (ContDiffAt ℝ n f X)) :
    JetAt mac n 1 f x where
  cd := h.nearAt.ev (by ustd [hs]) (hc.mono fun g => g.eventually (by simp))
  bound := by
    have hc' : Ev (ContinuousAt (jnorm n f) X) := hc.mono fun g => g.continuousAt_jnorm
    have t := h.map (f := jnorm n f) (by ustd [hs]) hc'
    ugrow [t.bound]

end Ghost

namespace Fits

lemma compact {s : Hy (Set E)} (hs : Std 2 s) (hc : Ev (IsCompact s)) (hx : Ev (x ∈ s)) :
    Fits x (· ∈ s) := by
  obtain ⟨X, hX, he, hn⟩ := nearAt_of_isCompact hs hc hx
  exact ⟨X, ⟨hX, (nearAt_nhds_iff hX).mp hn⟩, he⟩

lemma mono (h : Fits x p) {q : Hy (E → Prop)}
    (he : ∀ X : Hy E, Ghost x X → Ev (p X) → Ev (q X)) :
    Fits x q := by
  obtain ⟨X, h, g⟩ := h
  exact ⟨X, h, he _ h g⟩

lemma pred (h : Fits x p) (g : Ghost x X) : Ev (p X) := by
  obtain ⟨Y, h, t⟩ := h
  filter_upwards [t, h.unique g] with _ t e using e ▸ t

lemma any [ProperSpace E] (hx : ‖x‖ ≲[mac] 1) : Fits x (fun _ => True) := by
  obtain ⟨C, hC, he⟩ := mac.bound_one.mp hx
  refine (compact (s := Metric.closedBall 0 C) (by ustd [hC])
    (.of_forall (fun [_] => isCompact_closedBall (0:E) C)) ?_).mono (fun _ _ _ => .of_forall trivial)
  exact he.mono fun h => by simpa using h

lemma bound (h : Fits x p) : ‖x‖ ≲[mac] 1 := by
  obtain ⟨_, h, _⟩ := h; exact h.bound

lemma pert (h : Fits x p) (he : dist z x ≺[mac] 1) : Fits z p := by
  obtain ⟨X, h, g⟩ := h; exact ⟨X, h.pert he, g⟩

lemma prod (h : Fits x p) (g : Fits y q) :
    Fits (x, y) (fun z => p z.1 ∧ q z.2) := by
  obtain ⟨X, h, h'⟩ := h
  obtain ⟨Y, g, g'⟩ := g
  exact ⟨_, h.prod g, h'.and g'⟩

lemma open_pred (h : Fits x p) {q : Hy (E → Prop)} (hs : Std 2 q)
    (hc : Ev (∀ X, p X → ∀ᶠ z in 𝓝 X, q z)) : Ev (q x) := by
  obtain ⟨X, h, g⟩ := h
  refine h.nearAt.ev hs ?_
  filter_upwards [hc, g] with _ hc g using hc X g

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma jet (h : Fits x p) {f : Hy (E → F)} (hs : Std 2 f) {n : ℕ}
    (hc : Ev (∀ X, p X → ContDiffAt ℝ n f X)) :
    JetAt mac n 1 f x := by
  obtain ⟨X, h, g⟩ := h
  refine h.jet hs ?_
  filter_upwards [hc, g] with _ hc g using hc _ g

lemma segment (h : Fits x p) (he : dist z x ≺[mac] 1) {y : Hy E} (hy : Ev (y ∈ segment ℝ z x)) :
    Fits y p := h.pert (by
      have hg : Ev (dist y x ≤ dist z x) := hy.mono fun e => (convex_closedBall x (dist z x)).segment_subset
        (Metric.mem_closedBall.mpr le_rfl) (by simp) e
      ugrow [hg, he, show Ev (0 ≤ dist y x) from .of_forall dist_nonneg])

end Fits

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {n : ℕ} {S : Hy (G ≃L[ℝ] G)} {u : Hy G} {A : Hy ℝ} {f g : Hy (G → E)}

lemma SJ.mac_diff [Zoom] [Early] [CompleteSpace F]
    (h : SJ subp n S u 1 f)
    (hd : SJ subp n S u A (fun y => g y - f y)) (hA : A ≺[subp] 1)
    (hf : Fits (f u) p) (a : Hy (E → F)) (hs : Std 2 a)
    (hc : Ev (∀ X, p X → ContDiffAt ℝ (n+1 : ℕ) a X)) :
    SJ subp n S u A (fun y => a (g y) - a (f y)) := by
  have hg : SJ subp n S u 1 g :=
    ((hd.mono (by ugrow [hA])).add h).congr (.of_forall (.of_forall fun _ => by simp))
  have he : dist (g u) (f u) ≺[mac] 1 := by
    simp only [dist_eq_norm_sub]; ugrow [hd.val, hA, mac_subp]
  refine (hd.jet.comp_sub (h := a) (B := 1) hg.jet h.jet ?_ ?_).mono (by ugrow [])
  · intro z hz
    simp only [map_zero, add_zero] at hz
    exact ((hf.segment he hz).jet hs hc).mono_budget mac_subp
  · exact .const _

namespace SJ
open SmoothBranching.Rig.Adj.SJ

variable {B : Budget}

lemma fst {f : Hy (G → E × F)} (h : SJ B n S u A f) :
    SJ B n S u A (fun y => (f y).1) := h.jet.fst

lemma snd {f : Hy (G → E × F)} (h : SJ B n S u A f) :
    SJ B n S u A (fun y => (f y).2) := h.jet.snd

lemma pi {ι : Type} [Fintype ι] {f : Hy (G → ι → E)}
    (h : ∀ i, SJ B n S u A (fun y => f y i)) : SJ B n S u A f :=
  JetAt.pi fun i => (h i).jet

lemma shift {t : Hy G} (h : SJ B n S (u+t) A f) :
    SJ B n S u A (fun y => f (y+t)) :=
  h.jet.congr (.of_forall (.of_forall fun _ => congrArg _ (add_right_comm ..)))

lemma congr_point {v : Hy G} (h : SJ B n S u A f) (he : Ev (u = v)) :
    SJ B n S v A f := h.jet.congr (he.mono fun e => by rw [e])

lemma add_to (h : SJ B n S u A f) (g : Hy (G → E))
    (hd : SJ B n S u A (fun y => g y - f y)) :
    SJ B n S u A g :=
  (hd.add h).congr (.of_forall (.of_forall fun _ => by simp))

end SJ

lemma SJ.of_period {B : Budget} {x : Hy X4} {S : Hy (X4 ≃L[ℝ] X4)}
    {f : Hy (X4 → E)} (hp : Ev (TPer f)) (h : SJ B n S (wrap x) A f) :
    SJ B n S x A f := by
  obtain ⟨j, hj⟩ := ev_exists.mp (show Ev (∃ j, x + grid j = wrap x) from .of_forall (exists_wrap_grid x))
  exact ((h.congr_point (hj.mono Eq.symm)).shift).congr
    (hp.mono fun g => .of_forall fun y => (g y j).symm)

end

variable {x : Hy X4}

lemma fits_ann (hx : Ev (x ∈ ann)) : Fits x (· ∈ ann) :=
  Fits.compact (.const _) (.of_forall (fun [_] => ring_compact ..)) hx

lemma ann_jet {B : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : Hy ℝ} {f : Hy (X4 → E)}
    (hx : Ev (x ∈ ann)) (h : f ≲g[B, cdGauge n] A) : JetAt B n A f x := by
  obtain ⟨t, h, ht⟩ := h
  constructor
  · filter_upwards [hx, h] with _ hx h using h.isCd.contDiffAt (ann_ne hx)
  · have he : Ev (jnorm n f x ≤ 128^n * t) := by
      filter_upwards [hx, h] with _ hx h
      have he : (rad x)⁻¹ ≤ 128 := by
        simpa only [one_div] using ((div_le_iff₀ (ann_rad hx)).mpr
          ((div_le_iff₀' (by norm_num : (0:ℝ) < 128)).mp hx.1))
      refine (jnorm_le_cnorm h.isCd (ann_ne hx)).trans
        (mul_le_mul ?_ (h.bound (ann_ne hx)) (cnorm_nonneg ..) (by positivity))
      gcongr
      exact max_le (by norm_num) he
    have hp : Ev (0 ≤ jnorm n f x) := .of_forall (jnorm_nonneg ..)
    ugrow [he, hp, ht]

open SmoothBranching.EAlg

def Lor (g : Ten ℝ) : Prop := Sliced (mat g)

theorem Lor.near {g} (h : Lor g) : ∀ᶠ y in 𝓝 g, Lor y :=
  (mat.continuous.continuousAt.eventually (Sliced.eventually_symm h)).mono
    fun y e => e (isSymm_mat y)

variable [Zoom] [Depth]
variable {c : Adj.Mode} {d : Hy Profile}

namespace Sound

variable (h : Sound c d) (hx : Ev (x ∈ ann))
include h hx

lemma ref_jet (n : ℕ) : JetAt mac n 1 d.ref x :=
  ann_jet hx (h.refBound n)

lemma block_jet (n : ℕ) : JetAt mac n 1 d.B x :=
  ann_jet hx (h.block.bound n)

lemma fits_block : Fits (d.B x) Block.Pos := by
  obtain ⟨K, hK, hB⟩ := h.block.range
  refine (Fits.compact hK (hB.mono And.left) ?_).mono fun Y _ hy => ?_
  · filter_upwards [hx, hB] with _ hx g using g.2.2 x (ann_ne hx)
  · filter_upwards [hy, hB] with _ hy g using g.2.1 Y hy

lemma fits_ref : Fits (d.ref x) Lor := by
  obtain ⟨K, hK, hB⟩ := h.base.range
  have hfit : Fits (mat (d.ref x)) Sliced := by
    refine (Fits.compact hK (hB.mono And.left) ?_).mono fun Y _ hy => ?_
    · filter_upwards [hx, hB] with _ hx g using g.2.2 x (ann_ne hx)
    · filter_upwards [hy, hB] with _ hy g using g.2.1 Y hy
  exact (Fits.any (h.ref_jet hx 0).val).mono fun Y hY _ =>
    hfit.pred (hY.map (.const (⇑EAlg.mat)) (.of_forall fun [_] => EAlg.mat.continuous.continuousAt))

lemma block_pos : Ev ((d.B x).Pos) := by
  obtain ⟨_, _, g⟩ := h.block.range
  filter_upwards [hx, g] with _ hx g using g.2.1 _ (g.2.2 x (ann_ne hx))

lemma wpos : Ev (0 < d.w x) := by
  filter_upwards [hx, h.one] with _ hx g using lt_of_lt_of_le one_pos (g x hx)

lemma wlarge : 1 ≲[subp] d.w x := by
  have : Ev (1 ≤ d.w x) := by
    filter_upwards [hx, h.one] with _ hx g using g _ hx
  ugrow [this]

end Sound

/-- Wild epsilon in either mode, the actual smallness of the metric
perturbation (zero perturbation in mild mode). -/
abbrev rate : Hy (ℝ → ℝ) := Mode.wild.eps

namespace Mode

variable [Early] {w : Hy ℝ}

lemma rate_small (hw : Ev (0 < w)) : rate w ≺[subp] 1 := by unfold rate; tempoB [wild_eps hw]

lemma rate_eps (c : Adj.Mode) (hw : Ev (0 < w)) : rate w ≲[subp] c.eps w := by
  cases c
  · exact (rate_small hw).bound
  · exact .refl _

lemma eps_small (c : Adj.Mode) (hw : Ev (0 < w)) : c.eps w ≲[subp] 1 := by
  cases c
  · exact .refl _
  · exact (rate_small hw).bound

lemma δne (c : Adj.Mode) : Ev (c.δ ≠ 0) := c.δpos.mono ne_of_gt

lemma δbound [Slow] (c : Adj.Mode) : c.δ ≲[mac] 1 := by ugrow [c.δsmall, c.δpos]

end Mode

variable [Early]

namespace Sound

variable (h : Sound c d) (hx : Ev (x ∈ ann))
include h hx

lemma diff_sj : SJ subp 300 (sc c.δ) x (rate (d.w x)) (fun y => d.g y - d.ref y) := by
  cases c
  · exact SJ.zero.congr ((h.mild rfl).mono fun g => .of_forall fun y => by simp only [g.1, sub_self])
  · exact (SJ.sc_jet Mode.wild.δne).mpr (h.wild rfl x hx)

lemma fits_g : Fits (d.g x) Lor :=
  (h.fits_ref hx).pert (by
    simp only [dist_eq_norm_sub]
    ugrow [(h.diff_sj hx).val, Mode.rate_small (h.wpos hx), mac_subp])

lemma lor_g : Ev (Lor (d.g x)) :=
  (h.fits_g hx).open_pred (.const _) (.of_forall fun _ h => h.near)

variable [Slow]

lemma ref_sj (n : ℕ) : SJ mac n (sc c.δ) x 1 d.ref :=
  SJ.sc_macro (h.ref_jet hx n) c.δne c.δbound

lemma block_sj (n : ℕ) : SJ mac n (sc c.δ) x 1 d.B :=
  SJ.sc_macro (h.block_jet hx n) c.δne c.δbound

lemma g_sj : SJ mac 300 (sc c.δ) x 1 d.g := by
  have hd := h.diff_sj hx
  exact (h.ref_sj hx 300).add_to _
    ⟨hd.jet.cd, by ugrow [hd.jet.bound, Mode.rate_small (h.wpos hx)]⟩

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
