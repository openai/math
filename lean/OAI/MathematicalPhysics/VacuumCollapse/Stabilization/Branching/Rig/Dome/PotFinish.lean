module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Kiln
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot.Primitive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Finishing the delay potentials

Mm2: smooth at the thickness scale (`wash`); integrate macro
contribution (`wide`); combine through the cutoff (`kiln`).
`fires` proves the estimates; for the sharp ones, the gradient
is well approximated by `line` (primitive gradient at the
basepoint); this matches radially there. Also family continuity
by integrals on compact sets, echo compatibility, and hence the
KilnAPI instance.
-/

set_option autoImplicit false

noncomputable section

section
namespace Pot
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter MeasureTheory
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)
local macro:max "Z" : term => `(V 4 × ℝ)

/-! ## Variable-radius smoothing

We normalize at one location. In the normalized coordinates, near zero
we can express the convolution on a fixed ball, freezing the input
samples and varying the kernel. Only values of the input (even up
to an affine function) need bounds. -/

local notation "μ₄" => MeasureTheory.volume (α := X)
def seed : ContDiffBump (0 : X) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def φ : X → ℝ := seed.normed μ₄
def brush (δ : X → ℝ) (f : Fabric) : Fabric :=
  fun z => ∫ w, φ w • f (z + δ z • w)
def bin : Set X := Metric.closedBall 0 4
def affine (y : X) (v : H) (L : X →L[ℝ] H) : Fabric := fun z => v + L (z - y)
def kernel (t : ℝ × X × X) := t.1⁻¹ ^ Module.finrank ℝ X * φ (t.1⁻¹ • (t.2.2 - t.2.1))
def window (δ : X → ℝ) (f : Fabric) (z w : X) := kernel (δ z, z, w) • f w

lemma bin_spec {w : X} : w ∈ bin ↔ ‖w‖ ≤ 4 := by simp [bin]
lemma compact : IsCompact bin := isCompact_closedBall _ _

lemma φ_loc {w : X} (h : φ w ≠ 0) : ‖w‖ < 1 := by
  have : w ∈ Function.support (seed.normed μ₄) := h
  change ‖w‖ < seed.rOut
  simpa only [seed.support_normed_eq, Metric.mem_ball, dist_zero_right] using this

lemma φ_cd : ContDiff ℝ ∞ φ := seed.contDiff_normed

lemma kernel_cd {t : ℝ × X × X} (h : t.1 ≠ 0) : ContDiffAt ℝ ∞ kernel t :=
  ((contDiffAt_fst.inv h).pow _).mul (φ_cd.contDiffAt.comp t
    ((contDiffAt_fst.inv h).smul (contDiffAt_snd.snd.sub contDiffAt_snd.fst)))

lemma brush_aff (δ : X → ℝ) (y : X) (v : H) (L : X →L[ℝ] H) (z : X) :
    brush δ (affine y v L) z = affine y v L z := by
  have zero : ∫ w, φ w • L (δ z • w) = 0 := by
    apply neg_eq_self.mp
    simpa only [φ, seed.normed_neg, smul_neg, map_neg, integral_neg]
      using integral_neg_eq_self (fun w => φ w • L (δ z • w)) μ₄
  have e (w : X) : affine y v L (z + δ z • w) = affine y v L z + L (δ z • w) := by
    simp [affine, add_sub_right_comm, add_assoc]
  simp only [brush, e, smul_add]
  rw [integral_add, zero, add_zero]
  · exact seed.integral_normed_smul μ₄ _
  · exact seed.integrable_normed.smul_const _
  · exact (φ_cd.continuous.smul (by fun_prop)).integrable_of_hasCompactSupport
      seed.hasCompactSupport_normed.smul_right

lemma brush_restrict (δ : X → ℝ) (f : Fabric) (z : X) :
    brush δ f z = ∫ w in bin, φ w • f (z + δ z • w) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => ?_)).symm
  have : φ w = 0 := by_contra fun h => hw (bin_spec.mpr ((φ_loc h).le.trans (by norm_num)))
  rw [this, zero_smul]

section
variable {δ : X → ℝ} {z : X}

lemma brush_fixed (f : Fabric) (hz : ‖z‖ < 1) (h : δ z ∈ Set.Ioo (0 : ℝ) 2) :
    brush δ f z = ∫ w in bin, window δ f z w := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold window kernel
    simp only [mul_smul, integral_smul, inv_pow]
    rw [← integral_add_left_eq_self _ z,
      ← Measure.integral_comp_smul_of_nonneg μ₄ (hR := h.1.le)]
    simp only [add_sub_cancel_left, inv_smul_smul₀ h.1.ne', brush]
  · intro w hw
    have : φ ((δ z)⁻¹ • (w - z)) = 0 := by
      by_contra ne
      have m := φ_loc ne
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h.1.le, inv_mul_lt_iff₀ h.1, mul_one] at m
      exact hw (bin_spec.mpr (by linarith [h.2, norm_sub_norm_le w z]))
    simp [window, kernel, this]

lemma window_int {f : Fabric} (c : ContinuousOn f bin) (h : δ z ≠ 0) :
    IntegrableOn (window δ f z) bin := by
  apply ContinuousOn.integrableOn_compact compact
  exact ContinuousOn.smul (Continuous.continuousOn (continuous_iff_continuousAt.mpr
    (fun _ => (kernel_cd h).continuousAt.comp (by fun_prop)))) c

lemma brush_diff {f m : Fabric} (c : ContinuousOn f bin) (d : ContinuousOn m bin)
    (a : ContinuousAt δ 0) (b : δ 0 = 1) :
    (fun z => brush δ f z - brush δ m z) =ᶠ[𝓝 0] fun z => ∫ w in bin, window δ (f - m) z w := by
  filter_upwards [Metric.ball_mem_nhds (0 : X) one_pos,
    a.eventually (Ioo_mem_nhds (by rw [b]; exact zero_lt_one)
      (by rw [b]; exact one_lt_two))] with z hz h
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [brush_fixed f hz h, brush_fixed m hz h,
    ← integral_sub (window_int c h.1.ne') (window_int d h.1.ne')]
  simp only [window, Pi.sub_apply, smul_sub]

lemma brush_normalize (f : Fabric) (y : X) {s : ℝ} (h : s ≠ 0) :
    (fun z => brush δ f (y + s • z)) =
      brush (fun z => δ (y + s • z) / s) (fun z => f (y + s • z)) := by
  funext z
  simp only [brush, smul_add, smul_smul, mul_div_cancel₀ _ h, add_assoc]

end

/-! ### Jet bounds -/

section
variable {p : Budget} {A : Hy ℝ}

lemma all_int {Y E T : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace T] [OpensMeasurableSpace T]
    {μ : Measure T} [IsFiniteMeasureOnCompacts μ] {K : Set T} {f : Hy (Y → T → E)}
    (k : IsCompact K)
    (c : ∀ t : Hy T, Ev (t ∈ K) → ∀ n : ℕ, Ev (ContDiffAt ℝ n (Function.uncurry f) (0, t)))
    (j : ∀ t : Hy T, Ev (t ∈ K) → AllJetAt p A (fun z => f z t) 0) :
    AllJetAt p A (fun z => ∫ t in K, f z t ∂μ) 0 :=
  fun n => (JetAt.setIntegral_compact' (.of_forall (fun [_] => k)) (fun t h => c t h n)
    (fun t h => j t h n)).mono (by ugrow [])

variable {δ : Hy (X → ℝ)} {f m : Hy Fabric}

def BinCD (f : Hy Fabric) := ∀ w : Hy X, Ev (w ∈ bin) → ∀ n : ℕ, Ev (ContDiffAt ℝ n f w)

lemma BinCD.cont (c : BinCD f) : Ev (ContinuousOn f bin) :=
  ev_forall.mpr fun w => ev_imp.mpr fun h =>
    (c w h 1).mono fun g => g.continuousAt.continuousWithinAt

lemma brush_unit (a : Ev (δ 0 = 1)) (j : AllJetAt p 1 δ 0)
    (c : BinCD f) (d : BinCD m) (b : ∀ w : Hy X, Ev (w ∈ bin) → ‖f w - m w‖ ≲[p] A) :
    AllJetAt p A (brush δ f - brush δ m) 0 := by
  refine (all_int (μ := μ₄) (f := window δ (f - m)) compact ?_ ?_).congr ?_
  · intro w h n
    filter_upwards [c w h n, d w h n, (j n).cd, a] with _ cf dm j a
    have arg := (j.comp (0, w) contDiffAt_fst).prodMk contDiffAt_id
    exact (((kernel_cd (by change δ 0 ≠ 0; rw [a]; exact one_ne_zero)).of_le
      (WithTop.coe_le_coe.mpr le_top)).comp _ arg).smul
      ((cf.sub dm).comp (f := Prod.snd) (0, w) contDiffAt_snd)
  · intro w h
    have k : AllJetAt p 1 kernel (1, 0, w) :=
      .of_compact ((isCompact_singleton (x := 1)).prod
        ((isCompact_singleton (x := 0)).prod compact))
        (fun _ ht => kernel_cd (ne_of_eq_of_ne ht.1 one_ne_zero))
        (h.mono fun h => ⟨rfl, rfl, h⟩)
    have jw := all_comp (g := fun z => (δ z, z, w)) k (by pjet [j, h.mono bin_spec.mp])
      (a.mono fun a => by rw [a])
    unfold window
    simp only [Pi.sub_apply]
    pjet [jw, b w h]
  · filter_upwards [c.cont, d.cont, (j 1).cd, a] with _ c d j a using brush_diff c d j.continuousAt a

end

/-! ### Through family limits

A variant of the argument for the interval. -/

section
open SmoothBranching.Extensions

local instance : CompactSpace bin := isCompact_iff_compactSpace.mp compact

open Classical in
def retract (w : X) : bin :=
  if h : w ∈ bin then ⟨w, h⟩ else ⟨0, bin_spec.mpr (by simp)⟩

lemma restrict_cont : ContinuousOn retract bin :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_id.congr (fun w => by change w = retract w; rw [retract, dite_eq_left w.2]))

def binIntegral : C(bin, H) →L[ℝ] H := by
  have hi (f : C(bin, H)) : IntegrableOn (fun w => f (retract w)) bin :=
    (f.continuous.comp_continuousOn restrict_cont).integrableOn_compact compact
  let L : C(bin, H) →ₗ[ℝ] H :=
    { toFun := fun f => ∫ w in bin, f (retract w)
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun t f => integral_smul t (fun w => f (retract w)) }
  refine L.mkContinuous ((μ₄).real bin) fun f => ?_
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const compact.measure_lt_top
    (fun w _ => f.norm_coe_le_norm (retract w))

lemma binIntegral_mk {f : X → H} (h : ContinuousOn f bin) :
    ∫ w in bin, f w = binIntegral (ContinuousMap.mkD (fun w : bin => f w) 0) := by
  rw [ContinuousMap.mkD_of_continuous (show Continuous (fun w : bin => f w) from h.domRestrict)]
  change _ = ∫ w in bin, f (retract w)
  refine setIntegral_congr_fun compact.measurableSet (fun w hw => ?_)
  rw [retract, dite_eq_left hw]

lemma bin_arr {K : Hy (Set Param)} {q : Hy Param} {y : Hy X} {f : Hy (Param → X × X → H)}
    (h : ∀ w : Hy X, Ev (w ∈ bin) → Arrives K f q (y, w)) :
    Arrives K (fun t z => ∫ w in bin, f t (z, w)) q y := by
  intro n
  have g : Ev (∀ w ∈ bin, TendsCAt n (𝓝[K] q) f (f q) (y, w)) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw => h w hw n
  filter_upwards [g] with _ g
  let γ : C(bin, X) := ⟨_, continuous_subtype_val⟩
  have sl {z : X} {t : Param} (c : ∀ w ∈ bin, ContinuousAt (f t) (z, w)) :
      ContinuousOn (fun w => f t (z, w)) bin :=
    fun w hw => ((c w hw).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine ((TendsCAt.mkD (γ := γ) (fun w => g _ w.2) (by simp)).clm binIntegral).congr ?_ ?_
  · have e : ∀ᶠ v in (𝓝[K] q) ×ˢ 𝓝 y, ∀ w ∈ bin, ContinuousAt (f v.1) (v.2, w) := by
      refine compact.eventually_all fun w hw => ?_
      have := (g w hw).eventually_continuousAt
      rw [nhds_prod_eq] at this
      exact tendsto_prodAssoc.eventually this
    exact e.mono fun _ h => (binIntegral_mk (sl h)).symm
  · have e : ∀ᶠ z in 𝓝 y, ∀ w ∈ bin, ContinuousAt (f q) (z, w) :=
      compact.eventually_forall_of_forall_eventually fun w h => (g w h).eventually_continuousAt₀
    exact e.mono fun _ h => (binIntegral_mk (sl h)).symm

lemma brush_arr {K : Hy (Set Param)} {q : Hy Param} {y : Hy X}
    {δ : Hy (X → ℝ)} {f : Hy (Param → Fabric)}
    (cd : ∀ n : ℕ, Ev (ContDiffAt ℝ n δ y))
    (h : ∀ w : Hy X, Ev (w ∈ bin) → Arrives K f q (y + δ y • w)) :
    Arrives K (fun t z => brush δ (f t) z) q y := by
  simp only [brush_restrict]
  refine bin_arr (f := fun t p => φ p.2 • f t (p.1 + δ p.1 • p.2)) fun w hw => ?_
  have a : Arrives K (fun _ (p : X × X) => p.1 + δ p.1 • p.2) q (y, w) :=
    .fixed fun n => (cd n).mono fun c => contDiffAt_fst.add
      ((c.comp (f := Prod.fst) (y, w) contDiffAt_fst).smul contDiffAt_snd)
  refine Arrives.smul ?_ (a.andThen (h w hw))
  exact .fixed fun _ => .of_forall ((φ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
    _ contDiffAt_snd)

end

/-! ## The kiln

Gauge cutoff in the ratio to the gate edge
`soft r (s h z) = b * ρ z`.
Mollify at the thickness scale only for pulse input.
Leave macro term un-smoothed (also for variations).
-/

variable [Zoom] [Depth] [Bench]

def stopcock : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def level : Hy (Half → X → ℝ) :=
  fun h z => (r ^ 2 + Pulse.s h z ^ 2) / (b * ρ z) ^ 2
def lid : Hy (Half → X → ℝ) :=
  fun h z => if 0 < ρ z then stopcock (level h z) else 0

def wash : Hy (Kit → Suite → Lift → Half → Fabric) :=
  fun d s i h => brush (Pulse.d r) (rawAll d s i h)

def wide : Hy (Kit → Lift → Half → Fabric → Fabric) :=
  fun d i h v => raw d i h (r⁻¹ • v)

def kiln : Hy (Kit → Suite → Kiln) :=
  fun d s v i h z => lid h z • (wide d i h v z + wash d s i h z)

variable [Early]
  {d : Hy Kit} {k : Hy Keys} {s : Hy Suite}
  {i : Hy Lift} {h : Hy Half} {x y : Hy X} {v : Hy (Nil H)}

local macro:max "z₀" : term => `(back d i x)
local macro:max "R₀" : term => `(age d i x)
local macro:max "d₀" : term => `(thin d i x)
local macro:max "eₓ" : term => `(aspect d i x)
local macro:max "q₀" : term => `(glint d i x)
local macro:max "M₀" : term => `(cost d i x)

omit [Bench] [Early] in
lemma level_prop [UIdx] {z : X} (hz : 0 < ρ z) (hb : 0 < b) (h : Half) :
    0 ≤ level h z ∧ (level h z ≤ 1 ↔ Gate h z) := by
  rw [level, ← soft_sq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity), sq_le_sq₀ (soft_nonneg ..) (mul_pos hb hz).le]
  rfl

omit [Bench] in
lemma lid_zero : Ev (∀ h z, ¬Gate h z → lid h z = 0) := by
  filter_upwards [b_tick.1] with _ hb h z no
  rw [lid]
  split
  · rename_i hz
    have g : 1 < level h z := lt_of_not_ge (mt (level_prop hz hb h).2.mp no)
    apply stopcock.zero_of_le_dist
    rw [Real.dist_0_eq_abs]; exact g.le.trans (le_abs_self _)
  · rfl

omit [Bench] in
lemma shut (no : ¬Ev (Gate h y)) : Ev (∀ᶠ z in 𝓝 y, lid h z = 0) := by
  filter_upwards [gate_closed h, ev_not.mpr no, lid_zero] with _ c n e
  filter_upwards [c.isOpen_compl.mem_nhds n] with _ n using e _ _ n

variable [Slow] [Brief]

namespace Patch

variable (p : Patch d i h x)
include p

omit [Slow] [Brief] in
lemma lid_mem : Ev (level h z₀ ∈ Set.Icc 0 1) := by
  filter_upwards [p.cone, p.gate, b_tick.1] with _ c g b
  have a := level_prop c.pos b h
  exact ⟨a.1, a.2.mpr g⟩

lemma dn : Ev (d₀ ≠ 0) := by ugrow [p.sight.rates]

lemma rn : Ev (R₀ ≠ 0) := by ugrow [p.sight.rates]

lemma level_jet : Solo subp ((eₓ / b) ^ 2) d₀ (level h) z₀ := by
  unfold level
  have a : Solo subp d₀ d₀ (Pulse.s h) z₀ := (thin_s subp r_pos p.cone).small r_pos
  have j : Solo subp R₀ d₀ ρ z₀ := ((reg_ρ subp r_pos p.cone).thin r_pos).small r_pos
  have e : Ev (ρ (z₀ + d₀ • (0 : X)) = ρ z₀) := .of_forall (by simp)
  pjet [a, j, e,
    cone_sizes r_pos p.cone, p.sight.rates, b_tick]

omit [Slow] [Brief] in
lemma ρ_nbhd : Ev (∀ᶠ z in 𝓝 z₀, 0 < ρ z) := by
  filter_upwards [p.cone] with _ c
  exact (smooth_ρ (n := 1) c.pos).continuousAt.eventually (Ioi_mem_nhds c.pos)

lemma lid_joint : Joint subp 1 d₀ (fun _ => lid h) z₀ := by
  have g : Ev (soft r (label d i h x) ≤ b * ρ z₀) := p.gate
  have j : Joint subp 1 d₀ (fun _ => level h) z₀ :=
    p.level_jet.joint.mono (by
      ugrow [soft_tick r (label d i h x), p.sight.soft_label p.cone, g, p.sight.rates,
        cone_sizes r_pos p.cone, b_tick])
  refine (j.then_left (g := stopcock) (.of_compact isCompact_Icc
    (fun _ _ => stopcock.contDiff.contDiffAt) p.lid_mem)).congr ?_
  exact p.ρ_nbhd.mono fun c => (continuousAt_snd.eventually c).mono fun z h => by
    rw [lid, ite_eq_left (show 0 < ρ z.2 from h)]

lemma lid_one (g : eₓ * q₀ ≺[poly] 1) : Ev (∀ᶠ z in 𝓝 z₀, lid h z = 1) := by
  have l : Ev (‖level h z₀‖ < 1 / 2) := by ugrow [p.level_jet.val, p.sight.rates, b_tick, g, subp_poly]
  filter_upwards [l, p.level_jet.cd p.dn 1, p.ρ_nbhd] with _ l cd r
  filter_upwards [cd.continuousAt.norm.eventually (Iio_mem_nhds l), r] with _ a b
  rw [lid, ite_eq_left b]
  apply stopcock.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt a

omit p [Bench] [Slow] [Brief] in
lemma radius_jet (x : Hy X) :
    Solo subp (Pulse.d r x) (Pulse.d r x) (Pulse.d r) x :=
  (thin_d _ r_pos x).small r_pos

omit p [Early] [Slow] [Brief] in
lemma sample {w : Hy X} (h : Ev (w ∈ bin)) : ‖(z₀ + d₀ • w) - z₀‖ ≲[subp] d₀ := by
  simp only [add_sub_cancel_left, norm_smul]
  ugrow [h.mono bin_spec.mp]

/-! ## Pulse mollification -/

local macro:max "F" : term => `(rawAll d s i h)
local macro:max "W" : term => `(wash d s i h)

variable (c : Choir d k s) (hw : weak = false)
include c hw

lemma bin_cd : BinCD (fun w => F (z₀ + d₀ • w)) := by
  intro w h n
  filter_upwards [(packet_well c hw (p.reach_y (sample h)).1).smooth n] with _ a
  change ContDiffAt _ _ F _ at a
  exact a.comp (f := fun w => z₀ + d₀ • w) w (by fun_prop)

lemma washed {β : Budget} (b : subp ≤ β) {A : Hy ℝ} {u : Hy H} {L : Hy (X →L[ℝ] H)}
    (t : ∀ y : Hy X, ‖y - z₀‖ ≲[subp] d₀ → ‖F y - affine z₀ u L y‖ ≲[β] A) :
    Solo β A d₀ (W - affine z₀ u L) z₀ := by
  let δ : Hy (X → ℝ) := fun w => Pulse.d r (z₀ + d₀ • w) / d₀
  have a : Ev (δ 0 = 1) := p.dn.mono fun h => by
    dsimp only [δ]; rw [smul_zero, add_zero]; exact div_self h
  have j₀ : Solo subp d₀ d₀ (Pulse.d r) z₀ := radius_jet z₀
  have j : AllJetAt subp 1 δ 0 := by unfold δ; pjet [j₀, p.dn]
  have cd : BinCD (fun w => affine z₀ u L (z₀ + d₀ • w)) :=
    fun _ _ _ => .of_forall (by intro; unfold affine; fun_prop)
  refine (brush_unit a (j.mono_budget b) (p.bin_cd c hw) cd
    (fun _ h => t _ (sample h))).congr ?_
  filter_upwards [p.dn] with _ h
  unfold δ
  rw [← brush_normalize F z₀ h, ← brush_normalize (affine z₀ u L) z₀ h]
  exact .of_forall fun _ => by rw [Pi.sub_apply, brush_aff]; rfl

lemma washed_zero {β : Budget} (b : subp ≤ β) {A : Hy ℝ}
    (t : ∀ y : Hy X, ‖y - z₀‖ ≲[subp] d₀ → ‖F y‖ ≲[β] A) :
    Solo β A d₀ W z₀ := by
  have e (z : X) : affine z 0 0 = 0 := by funext; simp [affine]
  simpa only [e, sub_zero] using p.washed c hw b (u := 0) (L := 0) (A := A)
    (by simpa only [e, Pi.zero_apply, sub_zero] using t)

variable [Deep] [PairAPI]

lemma base_wash : Solo subp 1 d₀ W z₀ :=
  p.washed_zero c hw le_rfl fun _ h => raw_base c hw (p.reach_y h).1

lemma size_wash : Solo poly R₀ d₀ W z₀ :=
  p.washed_zero c hw subp_poly fun _ h => by
    obtain ⟨l, e⟩ := p.reach_y h
    ugrow [raw_size c hw l, e, subp_poly]

lemma affine_wash (g : eₓ * q₀ ≺[poly] 1) :
    Solo poly (d₀ * (eₓ * M₀)) d₀ (W - affine z₀ (F z₀) (Pot.stylus d s i h z₀)) z₀ :=
  p.washed c hw subp_poly fun _ h => by
    simpa only [affine, ← sub_sub] using p.taylor c hw g h

end Patch

/-! ## The macro input integrates regularly -/

local macro:max "Wide" : term => `(fun u=>wide d i h (v u))

namespace Ray

variable (l : Ray d i h y) (hv : Canvas v) {t : Hy ℝ}
include l hv

local macro:max "χ" : term => `(path d i h)
local macro:max "xₜ" : term => `(χ (y,t))
local macro:max "Rᵢ" : term => `(age d i xₜ)
local macro:max "G" : term => `(fun u=>contents d i h (r⁻¹ • v u))

lemma bill (ht : Here t) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Hy (E → Z)) (e : Ev (a 0 = (y, t)))
    (j : AllJetAt subp (Rᵢ * rad xₜ) (fun z => χ (a z) - xₜ) 0)
    (k : AllJetAt subp (ρ y) (fun z => wall d i h (a z)) 0) :
    AllJetAt subp (ρ y) (fun p : V 2 × E => G p.1 (a p.2)) 0 := by
  have tj := l.sight ht
  have pr := (all_id₀ (β := subp) (E := V 2 × E))
  have jv := (hv xₜ tj.ne).plot (g := fun p => χ (a p.2)) (by ugrow [tj.ticks]) pr.fst
    (.of_forall rfl) ((all_comp j pr.snd (.of_forall rfl)).mono (by ugrow [tj.ticks]))
    (e.mono fun e => congrArg χ e)
  simp only [contents, Pi.smul_apply]
  pjet [jv, all_comp k pr.snd (.of_forall rfl)]

lemma bill_cd (ht : Here t) (n : ℕ) : Ev (ContDiffAt ℝ n (Function.uncurry G) (0, y, t)) := by
  have j : Cell subp Rᵢ (ρ y) G 0 (y, t) :=
    l.bill hv ht (fun z => (y, t) + Rᵢ • z) (.of_forall (by simp)) (l.band ht).1 (l.band ht).2
  exact j.cd (by ugrow [(l.sight ht).ticks]) n

lemma regular :
    Joint subp (ρ y) (ρ y) Wide y := by
  unfold Joint wide raw
  simp only [jar_set]
  apply all_int isCompact_Icc
  · intro t ht n
    filter_upwards [l.bill_cd hv ht n] with _ c
    exact ContDiffAt.comp (f := fun p : (V 2 × X) × ℝ => (p.1.1, y + ρ y • p.1.2, p.2))
      (g := Function.uncurry G) (0, t) (by simpa using c) (by fun_prop)
  · exact fun t ht => l.bill hv ht (fun z => (y + ρ y • z, t)) (.of_forall (by simp))
      (l.solo ht).1 (l.solo ht).2

lemma radial_wide : Ev (∀ᶠ u in 𝓝 0, fderiv ℝ (Wide u) y (ray (bearing h y)) =
    source d i h (r⁻¹ • v u) (χ (y, 1))) := by
  have g : Ev (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry G) (0, y, t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => by simpa using l.bill_cd hv ht 1
  filter_upwards [g, l.cone, l.tick.1] with _ g c s
  have e : ∀ᶠ u in 𝓝 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry G) (u, y, t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)).eventually
        ((g t ht).eventually (by simp))
  filter_upwards [e] with u e
  exact radial c.pos s.2.2.ne' fun t ht => (e t ht).comp (y, t) (contDiffAt_const.prodMk contDiffAt_id)

end Ray

/-! ## Firing the kiln -/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {A s t : Hy ℝ} {f : Hy (Nil E)}

lemma derive (j : Joint β A s f y) (h : Ev (0 < s)) :
    Joint β (A / s) s (fun u => fderiv ℝ (f u)) y :=
  Cell.fd j h

lemma slices (j : Joint β A s f y) (h : Ev (s ≠ 0)) :
    Ev (∀ᶠ p in 𝓝 (0, y), DifferentiableAt ℝ (f p.1) p.2) := by
  filter_upwards [j.cd h 1] with _ c
  filter_upwards [c.eventually (by simp)] with p c
  exact (c.differentiableAt (by simp)).comp (g := fun q => f q.1 q.2) (f := fun z => (p.1, z)) p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id)

lemma pinch [CompleteSpace E] (j : Joint β A s f y)
    (h : Ev (s ≠ 0)) (c : t ≲[β] s) :
    Joint β (A * (t / s)) t (fun u z => f u z - f u y) y := by
  let g : Hy (V 2 × X → V 2 × X) := fun p => (p.1, (t / s) • p.2)
  let a : Hy (V 2 × X → V 2 × X) := fun p => (p.1, 0)
  have d : AllJetAt β (t / s) (fun p => g p - a p) 0 := by
    simp only [g, a, Prod.mk_sub_mk, sub_self, sub_zero]
    exact .prodMk .zero ((all_id₀.snd.const_smul (.refl _)).mono (by ugrow []))
  refine (d.comp_sub (h := fun p => f p.1 (y + s • p.2)) (B := A)
    (by unfold g; pjet [c]) (.prodMk all_id₀.fst .zero) ?_).congr ?_
  · intro z hz
    apply AllJetAt.congr_point j
    filter_upwards [hz] with _ hz
    symm
    change z = (0, 0)
    simpa [a, g, segment_same] using hz
  · exact h.mono fun h => .of_forall fun p => by
      simp only [g, a, smul_smul, mul_div_cancel₀ _ h, smul_zero, add_zero]

end

local macro:max "P" : term => `(fun u=>kiln d s (v u) i h)
local macro:max "tip" : term => `(Pot.stylus d s i h z₀)
local macro:max "line" : term => `(fun u => fderiv ℝ (Wide u) z₀ + tip)
local macro:max "ray₀" : term => `(ray (bearing h z₀))
local macro:max "signal" : term => `(fun u=>stream s.h (v u) i)

section
variable (c : Choir d k s) (hw : weak = false) (hv : Canvas v)

namespace Patch

variable (p : Patch d i h x)
include p hv

lemma wide_jet : Joint subp R₀ R₀ Wide z₀ :=
  ((p.ray.regular hv).mono (by ugrow [p.ray.tick])).narrow
    (by ugrow [p.ray.tick]) (by ugrow [p.ray.tick])

lemma wide_der : Joint poly 1 R₀ (fun u => fderiv ℝ (Wide u)) z₀ :=
  ((derive (p.wide_jet hv) (by ugrow [p.sight.rates])).mono (by ugrow [])).mono_budget subp_poly

include c hw

lemma tuned : Ev (∀ᶠ u in 𝓝 0, line u ray₀ = source d i h (signal u) (center d i h x)) := by
  filter_upwards [stylus_ray c hw p.ray, p.ray.radial_wide hv] with _ a b
  filter_upwards [b] with u b
  rw [_root_.add_apply, a, b, endpoint]
  simp only [source, packet, stream, center, Pi.smul_apply, Pi.add_apply,
    zero_add, smul_add, Matrix.mulVec_add]

variable [Deep] [PairAPI]

lemma coarse :
    Joint subp 1 d₀ P z₀ ∧ Joint poly R₀ d₀ P z₀ := by
  have t := (p.wide_jet hv).narrow (t := d₀) p.rn (by ugrow [p.sight.rates])
  exact ⟨(p.lid_joint.smul ((t.mono (by ugrow [p.sight.rates])).add
      (p.base_wash c hw).joint)).mono (by ugrow []),
    ((p.lid_joint.mono_budget subp_poly).smul ((t.mono_budget subp_poly).add
      (p.size_wash c hw).joint)).mono (by ugrow [])⟩

variable (g : aspect d i x * glint d i x ≺[poly] 1)
include g

lemma line_jet : Joint poly q₀ d₀ (fun u _ => line u) z₀ :=
  (show Joint poly q₀ d₀ (fun u _ => fderiv ℝ (Wide u) z₀) z₀ from
    (all_comp (p.wide_der hv).axis all_id₀.fst (.of_forall rfl)).mono
      (by ugrow [p.sight.rates])).add (.const (p.stylus c hw g))

lemma gradient_diff :
    Joint poly (eₓ * M₀) d₀ (fun u z => fderiv ℝ (P u) z - line u) z₀ := by
  have t := p.sight.rates
  have j₁ := pinch (t := d₀) (p.wide_der hv) p.rn (by ugrow [t])
  have j₂ := derive (p.affine_wash c hw g).joint (by ugrow [t])
  refine ((j₁.mono (by ugrow [t, p.sight.cost_rate p.hd.venue])).add
    (j₂.mono (by ugrow [t]))).congr ?_
  filter_upwards [slices (p.wide_jet hv) p.rn, slices (p.size_wash c hw).joint p.dn,
    p.lid_one g] with _ a b l
  filter_upwards [a, b, continuousAt_snd.eventually l.eventually_nhds] with q a b l
  have e : P q.1 =ᶠ[𝓝 q.2] Wide q.1 + wash d s i h := by
    filter_upwards [l] with _ e
    dsimp only [kiln]
    rw [e, one_smul]; rfl
  have f (v : H) : HasFDerivAt (affine z₀ v tip) tip q.2 :=
    ((tip).hasFDerivAt.comp q.2 ((hasFDerivAt_id _).sub_const z₀)).const_add _
  rw [e.fderiv_eq, fderiv_add a b, (b.hasFDerivAt.sub (f _)).fderiv]
  abel

lemma fired : Fired d i h x P signal := by
  have j := p.gradient_diff c hw hv g
  have t := p.sight.rates
  obtain ⟨ja, jb⟩ := p.coarse c hw hv
  refine ⟨ja, jb, ?_, ?_, fun _ => ?_⟩
  · simpa only [sub_add_cancel] using (j.mono
      (by ugrow [t, p.sight.cost_rate p.hd.venue])).add (p.line_jet c hw hv g)
  · refine ((derive j (by ugrow [t])).mono (by ugrow [t])).congr ?_
    exact .of_forall (.of_forall fun _ => (fderiv_sub_const _).symm)
  · have l : Joint poly (eₓ * M₀) d₀ (fun u z => (fderiv ℝ (P u) z - line u) ray₀) z₀ :=
      (j.clm_apply_const (B := 1) (by ugrow [p.ray.ray_unit])).mono (by ugrow [])
    refine l.congr ?_
    filter_upwards [p.tuned c hw hv] with _ e
    filter_upwards [continuousAt_fst.eventually e] with _ e
    rw [_root_.sub_apply, e]; rfl

end Patch

variable [Deep] [PairAPI]
include c hw hv

lemma fires (hx : Ev (View d i x)) (hc : Ev (Cone d i h x)) :
    Fired d i h x P signal := by
  have l := c.venue.sight hx
  have t := l.rates
  by_cases g : eₓ * q₀ ≺[poly] 1
  · exact Patch.fired c hw hv ⟨c.hd, hx, l.gated hc (by ugrow [g, t])⟩ g
  obtain ⟨ja, jb⟩ : Joint subp 1 d₀ P z₀ ∧ Joint poly R₀ d₀ P z₀ := by
    by_cases a : Ev (Gate h z₀)
    · exact Patch.coarse c hw hv ⟨c.hd, hx, a⟩
    · have e : Ev (∀ᶠ p in 𝓝 (0, z₀), P p.1 p.2 = 0) :=
        (shut a).mono fun e => (continuousAt_snd.eventually e).mono fun _ e => by
          dsimp only [kiln]; rw [e, zero_smul]
      exact ⟨Joint.zero.congr e, Joint.zero.congr e⟩
  have dp : Ev (0 < d₀) := by ugrow [t]
  exact ⟨ja, jb, (derive jb dp).mono (by ugrow [t, g]),
    (derive (derive jb dp) dp).mono (by ugrow [t, g, l.cost_rate c.venue]), fun h => (g h).elim⟩

end

omit [Early] [Slow] [Brief] in
lemma echoes [UIdx] {d : Kit} {s : Suite} {i : Lift}
    (p : Repeat d i) (h₀ : OnBeat period s.h) (v : Fabric) (h : Half) :
    kiln d s v (bump i) h = kiln d s (recenter period v) i h := by
  have e (f : Fabric) : raw d (bump i) h f = raw d i h (recenter period f) := by
    refine congrArg jar (funext fun z => ?_)
    rw [contents_source, contents_source, path, p.ψ, Function.comp_apply, p.source_echo]
    rfl
  funext
  unfold kiln wide wash rawAll packet
  rw [e, e, stream_echo h₀]; rfl

lemma oven [Deep] [PairAPI] (c : Choir d k s) (hw : weak = false) :
    Oven d s (kiln d s) where
  gate := lid_zero.mono fun e _ _ _ _ h => by rw [kiln, e _ _ h, zero_smul]
  echo := by
    have g : Ev (∀ i, d.has i → Repeat d i) :=
      ev_forall.mpr fun _ => ev_imp.mpr c.venue.repeat_site
    filter_upwards [g, c.singer.voice.beat] with _ g e _ _ _ hi using echoes (g _ hi) e _ _
  fired := by intro _ hv _ _ _ hx hc; exact fires c hw hv hx hc

/-! ## Families -/

variable {a : Hy Lot} {songs : Hy Songs} {q : Hy Param}

lemma raw_arr (m : Listen a q i) (l : Ray (a.d q) i h y) {f : Hy (Param → Fabric)}
    (hf : ∀ x : Hy X, Ev (x ≠ 0) → Arrives a.K f q x) :
    Arrives a.K (fun u => raw (a.d u) i h (f u)) q y := by
  let G : Hy (Param → Z → H) := fun u => contents (a.d u) i h (f u)
  have j {t : Hy ℝ} (ht : Here t) : Arrives a.K G q (y, t) := by
    have c : Arrives a.K (fun _ => conePt h) q (y, t) :=
      .fixed fun _ => l.cone_cd.mono fun c => c.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have p := l.sight ht
    have s : Arrives a.K (fun _ (z : Z) => h.sign * span z.1) q (y, t) :=
      .fixed fun _ => l.cone.mono fun e => contDiffAt_const.mul
        (((smooth_ρ e.pos).comp (f := Prod.fst) (y, t) contDiffAt_fst).sub contDiffAt_const)
    refine (s.smul ((c.andThen (m.arr_ψ (l.mem ht))).andThen
      (m.arr_source p (l.central ht) (hf _ p.ne)))).congr m.hq ?_
    exact .of_forall (.of_forall fun _ => (contents_source ..).symm)
  intro n
  have g : Ev (∀ t ∈ Set.Icc (0 : ℝ) 1, TendsCAt n (𝓝[a.K] q) G (G q) (y, t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => j ht n
  exact g.mono fun g => TendsCAt.integral_unit g (by simp)

lemma forge [Deep] [PairAPI] (m : Tour a songs) (hw : weak = false) :
    Forge a songs (fun u => kiln (a.d u) (songs.row u)) where
  oven := fun hq => oven (m.choir hq) hw
  arrives := by
    intro v hv q hq i h x hx hc
    by_cases g : Ev (Gate h (back (a.d q) i x))
    swap
    · refine (Arrives.constant 0).congr hq ?_
      exact (shut g).mono fun e => (tendsto_snd.eventually e).mono fun _ e => by
        rw [kiln, e, zero_smul]
    have p : Patch (a.d q) i h x := ⟨(m.choir hq).hd, hx, g⟩
    have l : Listen a q i := ⟨m.sweep.stage, hq, p.sight.has⟩
    unfold kiln
    refine (.smul (.fixed (p.lid_joint.solo.cd p.dn)) (.add ?_ ?_))
    · apply raw_arr l p.ray
      exact fun _ hz => .smul (.constant _) (arrives_tracks hv.tracks hq hz)
    · refine brush_arr ((Patch.radius_jet _).cd p.dn) fun w hw => ?_
      apply raw_arr l (p.reach_y (Patch.sample hw)).1
      exact fun _ hz => .smul (.constant _) (.add (.constant _) ((m.arr_chorus hq hz).sub
        (m.arrives hq hz i)))

end Pot
end

section
open SmoothBranching SmoothBranching.Rig

public theorem kilnAPI [PairAPI] : KilnAPI where
  forge := by intros; exact ⟨_, Pot.forge ‹_› ‹_›⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Dome.kilnAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
