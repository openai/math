module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.FermiAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi.FermiShots
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Constructing the computable cylinder

* Build an actual witness chart around the geodesic (formula
  first, then analytic estimates on a thin tube).
* This supplies the remaining ingredient `Available` to `chart`
  in `FermiTest`; conclude with the workspace API.
-/

/-!
# Formula for the chart

From a `Spine` (geodesic axis + parallel frame + transverse germ),
define Fermi-like coordinates. Check the geodesic and parallel
equations in the search, modulo technical availability of the tube
(validity, estimates, non-overlap), granted here as `Ready` and
verified later when the tube is sufficiently narrow.

We also make the key calculations on the axis itself: linearization
and two-sided exponential bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section

open Search _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {δ ζ a D q : ℝ} {c : Cand} {z : V 3}

/-- Raw domain before squeezing. -/
abbrev Strip := ℝ × V 3

/-- Squeezing into `Strip` (`q` and a spatial argument `w`), so
that instead of requiring a fixed transverse disk of validity,
we need only the shrinking one `thin`. -/
def squeeze (D : ℝ) (x : V 4) : Strip :=
  (x 0, width D (x 0) • sp x)

def scale (D : ℝ) (y : V 5) := (y 0, squeeze D (sp y))

def thin (a D : ℝ) : Set Strip :=
  {b | b.1 ∈ spanQ a ∧ rep D b.2 b.1 ∈ disk}

namespace Spine

variable (s : Spine δ ζ a c)

/-- By definition of `s.Z`, `s.initial (0, w)` will shoot us to
the point on the data slice at displacement w from the launch
(provided w is small). At any q we take the parallel transport
along the axis of this initial velocity. -/
def initial (b : Strip) := s.P b.1 (s.Z b.2)

def load (u : ℝ × Strip) : Phase := (s.p u.2.1, u.1 • s.initial u.2)

/-- Whole shot map, at a variable t along the short geodesic. -/
def raw := shot δ c.g ∘ s.load

/-- Our coordinates, before performing the width rescaling. -/
def F (b : Strip) := s.raw (1, b)

/-- The shot map on the fixed domain (composition with `scale`).
This is what goes into the search. -/
def H (D : ℝ) := s.raw ∘ scale D

def energy (w : V 3) (b : Strip) : ℝ :=
  let v := fderiv ℝ s.F b (0, w)
  bil (c.g (s.F b)) v v

structure Ready (D : ℝ) : Prop where
  raw : ∀ u ∈ spanT ×ˢ thin a D, Fires δ c.g (s.load u) ∧
    ContDiffAt ℝ ∞ s.raw u ∧ s.raw u ∈ region ζ
  mark : ∀ w, (0, w) ∈ thin a D → s.F (0, w) = tx 0 (c.base + w)
  diff : ∀ b ∈ thin a D, Function.Injective (fderiv ℝ s.F b) ∧
    0 < fderiv ℝ s.F b (1, 0) 0
  inj : InjOn s.F (thin a D)
  growth : Growth a (s.H D)
  spatial : ∀ b ∈ thin a D, ∀ w, w ≠ 0 → 0 < s.energy w b

/-! ## Linearizing at axis points

* The differential of `F` at `(q, 0)` is given, up to scaling
  the q-direction, by parallel transport of that at launch.
* At launch it is already nonsingular by transversality.
* So at `(q, 0)` it is bounded below by an exponential.
-/

lemma raw_one (b : Strip) : s.F b = shot δ c.g (s.p b.1, s.initial b) := by
  rw [F, raw, Function.comp_apply, load, one_smul]

lemma initial_zero (q : ℝ) : s.initial (q, 0) = 0 := by rw [initial, s.Z0, map_zero]

lemma marked : ∀ᶠ w in 𝓝 (0 : V 3), s.F (0, w) = tx 0 (c.base + w) := by
  simpa only [raw_one, initial, s.P0, ContinuousLinearMap.id_apply] using s.mark

lemma middle [Lor.GeoCore] (hq : q ∈ spanQ a) : s.F (q, 0) = s.p q := by
  rw [raw_one, initial_zero]
  exact shot_zero s.buffer.reg₂ (s.here hq)

section Axis
variable [Lor.GeoAPI]

lemma diff_axis (hq : q ∈ spanQ a) : DifferentiableAt ℝ s.F (q, 0) := by
  have hn := open_spanQ.mem_nhds hq
  have hp := s.smooth.1.contDiffAt hn
  have hi : ContDiffAt ℝ ∞ s.initial (q, 0) :=
    ((s.smooth.2.2.contDiffAt hn).comp ((q, 0) : Strip) contDiffAt_fst).clm_apply
      (s.smooth_Z.self_of_nhds.comp ((q, 0) : Strip) contDiffAt_snd)
  have hf : Fires δ c.g (s.p q, s.initial ((q, 0) : Strip)) := by
    rw [initial_zero]
    exact c.gL.lives_zero_vec (s.here hq) 1
  rw [funext s.raw_one]
  exact ((hf.smooth s.buffer.reg).comp ((q, 0) : Strip)
    ((hp.comp ((q, 0) : Strip) contDiffAt_fst).prodMk hi)).differentiableAt (by decide)

lemma time_axis (hq : q ∈ spanQ a) : fderiv ℝ s.F (q, 0) (1, 0) = s.v q :=
  ((s.diff_axis hq).hasFDerivAt.comp_hasDerivAt q (f := fun t => (t, 0))
    ((hasDerivAt_id' q).prodMk (hasDerivAt_const q 0))).unique
    ((s.dp hq).congr_of_eventuallyEq
      ((open_spanQ.eventually_mem hq).mono fun _ h => s.middle h))

/-- Transverse derivative on axis. -/
lemma transverse (hq : q ∈ spanQ a) (w : V 3) :
    fderiv ℝ s.F (q, 0) (0, w) = s.P q (fderiv ℝ s.Z 0 w) := by
  have hf := (s.diff_axis hq).hasFDerivAt.comp 0
    ((hasFDerivAt_const q (0 : V 3)).prodMk (hasFDerivAt_id _))
  have hz := (s.P q).hasFDerivAt.comp 0
    (s.smooth_Z.self_of_nhds.differentiableAt (by decide)).hasFDerivAt
  have hv : HasFDerivAt (fun v => shot δ c.g (s.p q, v)) (.id ℝ _) (s.P q (s.Z 0)) := by
    rw [s.Z0, map_zero]
    exact shot_vertical s.buffer.reg₂ (s.here hq)
  exact DFunLike.congr_fun (hf.unique ((hv.comp 0 (f := (s.P q) ∘ s.Z) hz).congr_of_eventuallyEq
    (.of_forall fun w => s.raw_one (q, w)))) w

lemma launch_transverse (w : V 3) :
    fderiv ℝ s.F (0, 0) (0, w) = tx 0 w := by
  have hf := (s.diff_axis s.zero).hasFDerivAt.comp 0
    ((hasFDerivAt_const (0 : ℝ) (0 : V 3)).prodMk (hasFDerivAt_id _))
  have ht := (txCLE 3).hasFDerivAt.comp 0
    ((hasFDerivAt_const (0 : ℝ) (0 : V 3)).prodMk ((hasFDerivAt_id _).const_add c.base))
  exact DFunLike.congr_fun (hf.unique (ht.congr_of_eventuallyEq s.marked)) w

lemma linearize (hq : q ∈ spanQ a) (r : ℝ) (w : V 3) :
    fderiv ℝ s.F (q, 0) (r, w) = r • s.v q + s.P q (tx 0 w) := by
  have ht := s.transverse s.zero w
  rw [s.launch_transverse, s.P0, ContinuousLinearMap.id_apply] at ht
  rw [show (r, w) = r • ((1, 0) : Strip) + (0, w) by ext <;> simp, map_add,
    map_smul, s.time_axis hq, s.transverse hq, ← ht]

lemma launch_inj : Function.Injective (fderiv ℝ s.F (0, 0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨r, w⟩ h
  rw [s.linearize s.zero, s.P0, ContinuousLinearMap.id_apply] at h
  have hz : r * s.v 0 0 = 0 := by simpa using congrFun h 0
  obtain rfl := (mul_eq_zero.mp hz).resolve_right s.future.ne'
  rw [zero_smul, zero_add] at h
  have : w = 0 := by rw [← sp_tx 0 w, h]; rfl
  subst w; rfl

lemma launch_carry (hq : q ∈ spanQ a) (r : ℝ) (w : V 3) :
    s.P q (fderiv ℝ s.F (0, 0) (r, w)) = fderiv ℝ s.F (q, 0) (Real.exp q * r, w) := by
  rw [s.linearize s.zero, s.linearize hq, s.P0, ContinuousLinearMap.id_apply,
    map_add, map_smul, s.carry hq, smul_smul, mul_comm]

omit [Lor.GeoAPI] in
lemma strip_est (q r : ℝ) (w : V 3) :
    ‖(Real.exp q * r, w)‖ ≤ Real.exp |q| * ‖(r, w)‖ := by
  rw [Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine max_le (mul_le_mul (Real.exp_le_exp.mpr (le_abs_self q)) (le_max_left ..)
    (norm_nonneg _) (Real.exp_pos _).le) ?_
  exact (le_max_right ..).trans (le_mul_of_one_le_left
    (le_sup_of_le_right (norm_nonneg _)) (Real.one_le_exp_iff.mpr (abs_nonneg _)))

lemma differential_bound : ∃ C > 0, ∃ B, ∀ q ∈ spanQ a, ∀ b : Strip,
    ‖b‖ ≤ (C * Real.exp (B * |q|)) * ‖fderiv ℝ s.F (q, 0) b‖ := by
  obtain ⟨B, hb⟩ := s.P_bound
  obtain ⟨C, hC, hc⟩ :=
    (fderiv ℝ s.F (0, 0)).toLinearMap.injective_iff_antilipschitz.mp s.launch_inj
  refine ⟨C, hC, B + 1, ?_⟩
  rintro q hq ⟨r, w⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = Real.exp q * r' :=
    ⟨r / Real.exp q, (mul_div_cancel₀ _ (Real.exp_ne_zero _)).symm⟩
  have h := hc.le_mul_dist (r, w) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h
  change ‖(r, w)‖ ≤ ↑C * ‖fderiv ℝ s.F (0, 0) (r, w)‖ at h
  have h' := h.trans (mul_le_mul_of_nonneg_left ((hb q hq).2 _) C.coe_nonneg)
  rw [add_mul, one_mul, Real.exp_add, ← s.launch_carry hq]
  exact ((strip_est q r w).trans
    (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)).trans_eq (by ring)

lemma clock_bound : ∃ C > 0, ∃ B, ∀ q ∈ spanQ a,
    1 ≤ (C * Real.exp (B * |q|)) * s.v q 0 := by
  obtain ⟨C, hC, B, h⟩ := s.differential_bound
  obtain ⟨K, hK, hk⟩ := s.speed
  refine ⟨C * K, mul_pos hC hK, B, fun q hq => ?_⟩
  have hb := h q hq (1, 0)
  rw [s.time_axis hq, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left (hk q hq) (by positivity))).trans_eq (by ring)

end Axis

end Spine

/-! ## Scaling and domains -/

def undo (D : ℝ) (b : Strip) := tx b.1 (rep D b.2 b.1)

lemma unsqueeze (D : ℝ) : Function.LeftInverse (undo D) (squeeze D) := by
  intro x
  rw [undo, squeeze, rep_width, tx_sp]

lemma smooth_squeeze (D : ℝ) : ContDiff ℝ ∞ (squeeze D) := by
  have hw : ContDiff ℝ ∞ (width D) :=
    (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))).exp
  exact (contDiff_apply ℝ ℝ 0).prodMk ((hw.comp (contDiff_apply ℝ ℝ 0)).smul contDiff_id.sp)

lemma smooth_scale (D : ℝ) : ContDiff ℝ ∞ (scale D) :=
  (contDiff_apply ℝ ℝ 0).prodMk ((smooth_squeeze D).comp contDiff_id.sp)

lemma squeeze_maps (D : ℝ) : MapsTo (squeeze D) (fermiTube a) (thin a D) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [squeeze, rep_width]
  exact hx.2

lemma scale_maps (D : ℝ) :
    MapsTo (scale D) (domain a) (spanT ×ˢ thin a D) :=
  fun _ hy => ⟨hy.1, squeeze_maps D hy.2⟩

lemma squeeze_imm (D : ℝ) (x) : Function.Injective (fderiv ℝ (squeeze D) x) := by
  have hu : ContDiff ℝ ∞ (undo D) := contDiff_fst.tx
    ((contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2))).exp.smul contDiff_snd)
  have h := fderiv_comp x (hu.differentiable (by decide) _)
    ((smooth_squeeze D).differentiable (by decide) x)
  rw [(unsqueeze D).id, fderiv_id] at h
  exact Function.LeftInverse.injective (g := fderiv ℝ (undo D) (squeeze D x))
    (fun v => DFunLike.congr_fun h.symm v)

lemma in_thin (D : ℝ) (hq : q ∈ spanQ a) (hz : z ∈ disk) :
    (q, width D q • z) ∈ thin a D := ⟨hq, by rwa [rep_width]⟩

lemma squeeze_dz (D : ℝ) (x : V 4) (w : V 3) :
    fderiv ℝ (squeeze D) x (tx 0 w) = (0, width D (x 0) • w) := by
  rw [← tx_sp x]
  let q := x 0
  let z := sp x
  have hf := ((smooth_squeeze D).differentiable (by decide) (tx q z)).hasFDerivAt.comp z
    ((txCLE 3).hasFDerivAt.comp z ((hasFDerivAt_const q z).prodMk (hasFDerivAt_id _)))
  have ht := (hasFDerivAt_const q z).prodMk ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (width D q))
  exact DFunLike.congr_fun (hf.unique (ht.congr_of_eventuallyEq (.of_forall fun u => by
    change squeeze D (tx q u) = _
    rw [squeeze, sp_tx]; rfl))) w

/-! ## Tube properties from readiness -/

namespace Spine

variable (s : Spine δ ζ a c)

lemma H_pt (D t q : ℝ) (z : V 3) :
    s.H D (atPt t q z) = s.raw (t, q, width D q • z) := by
  rw [H, Function.comp_apply, scale, squeeze, atPt, sp_tx, sp_tx]; rfl

lemma end_eq (D : ℝ) : endMap (s.H D) = s.F ∘ squeeze D := by
  funext x
  rw [endMap, H, Function.comp_apply, Function.comp_apply, scale, sp_tx]; rfl

lemma start [Lor.GeoCore] (D : ℝ) (hq : q ∈ spanQ a) (z : V 3) :
    s.H D (atPt 0 q z) = s.p q := by
  rw [H_pt, raw, Function.comp_apply, load, zero_smul]
  exact shot_zero s.buffer.reg₂ (s.here hq)

lemma carry_frame [ConnectAPI] (u : V 4) :
    (flat 4).ParallelOn c.g s.p (fun q => s.P q u) (spanQ a) := by
  intro q hq
  refine ⟨_, Mfd.hasCov_flat_iff.mpr ⟨(s.dp hq).hasDerivWithinAt, ?_⟩⟩
  rw [zero_sub, ← gamma_apply]
  exact (s.parallel hq u).hasDerivWithinAt

namespace Ready

variable {s} (h : s.Ready D)
include h

lemma F_diff {b} (hb : b ∈ thin a D) : DifferentiableAt ℝ s.F b :=
  ((h.raw (1, b) ⟨one_spanT, hb⟩).2.1.differentiableAt (by decide)).comp b
    (differentiableAt_const _ |>.prodMk differentiableAt_id)

lemma smooth {y} (hy : y ∈ domain a) : ContDiffAt ℝ ∞ (s.H D) y :=
  (h.raw _ (scale_maps D hy)).2.1.comp y (smooth_scale D).contDiffAt

lemma first {y} (hy : y ∈ domain a) : DifferentiableAt ℝ (s.H D) y :=
  (h.smooth hy).differentiableAt (by decide)

lemma second (i) {y} (hy : y ∈ domain a) : DifferentiableAt ℝ (pd i (s.H D)) y :=
  ((h.smooth hy).pd (m := 1) i (by decide)).differentiableAt one_ne_zero

/-- We want the only hits on the data slice to be the intended
ones. For each fixed w, use monotonicity of the time coordinate
(from `diff`) along the segment from (0, w) to (q, w). -/
lemma seam (hD : 0 ≤ D) {b} (hb : b ∈ thin a D) (he : s.F b 0 = 0) : b.1 = 0 := by
  rcases b with ⟨q, w⟩
  have hw {u} (hu : u ∈ uIcc 0 q) : (u, w) ∈ thin a D :=
    ⟨ordConnected_Ioi.uIcc_subset s.zero hb.1 hu, rep_mem hD hb.2 hu⟩
  let f (u : ℝ) := s.F (u, w) 0
  have hd {u} (hu : u ∈ uIcc 0 q) : HasDerivAt f (fderiv ℝ s.F (u, w) (1, 0) 0) u :=
    hasDerivAt_pi.mp ((h.F_diff (hw hu)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u w))) 0
  have hm : StrictMonoOn f (uIcc 0 q) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) (fun _ hu => (hd hu).continuousAt.continuousWithinAt)
      fun u hu => (h.diff _ (hw (interior_subset hu))).2.trans_eq
        (hd (interior_subset hu)).deriv.symm
  have h0 : f 0 = 0 := by unfold f; rw [h.mark w (hw left_mem_uIcc)]; rfl
  exact hm.injOn right_mem_uIcc left_mem_uIcc (he.trans h0.symm)

/-! ### Search equations -/

section
variable [Lor.GeoCore]

lemma velocity_eq (hq : q ∈ spanQ a) : velocity (s.H D) q = s.v q :=
  (axis_deriv (h.first (atPt_mem zero_spanT hq zero_disk))).unique
    ((s.dp hq).congr_of_eventuallyEq
      ((open_spanQ.eventually_mem hq).mono fun _ hq => s.start D hq 0))

lemma shot_curve (hq : q ∈ spanQ a) (hz : z ∈ disk) :
    ∃ γ, c.gL.GeoOn γ spanT ∧ (γ 0).vec = s.initial (q, width D q • z) ∧
      ∀ t ∈ spanT, γ t =
        ⟨s.H D (atPt t q z), pd 0 (s.H D) (atPt t q z)⟩ := by
  let p : Tangent (flat 4) := ⟨s.p q, s.initial (q, width D q • z)⟩
  let γ := c.gL.flow (cyl δ) p
  have hr : c.gL.Regular 2 (cyl δ) := s.buffer.reg₂
  have hl (t : ℝ) (ht : t ∈ spanT) : c.gL.Lives (cyl δ) p (t * 1) :=
    hr.lives_smul.mp (h.raw (t, q, width D q • z) ⟨ht, in_thin D hq hz⟩).1
  have he (t : ℝ) (ht : t ∈ spanT) : s.H D (atPt t q z) = (γ t).base := by
    rw [H_pt]
    have hf := (hl t ht).flow_smul hr
    rw [mul_one] at hf
    have e := congrArg Tangent.base hf; exact e
  have hg : c.gL.GeoOn γ spanT :=
    (hr.geoOn_flow p).mono fun t ht => (mul_one t) ▸ hl t ht
  refine ⟨γ, hg, congrArg Tangent.vec (Lor.flow_zero ..), fun t ht => ?_⟩
  have hg' := ((Lor.geoOn_flat_iff _).mp hg t ht).1.hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hd := shot_deriv (h.first (atPt_mem ht hq hz))
  rw [he t ht, hd.unique (hg'.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem ht).mono he))]

lemma shot_eq (y) (hy : y ∈ domain a) :
    pd 0 (pd 0 (s.H D)) y = -Coord.christApply c.g (s.H D y)
      (pd 0 (s.H D) y) (pd 0 (s.H D) y) := by
  obtain ⟨t, q, z, ht, hq, hz, rfl⟩ :
      ∃ t q z, t ∈ spanT ∧ q ∈ spanQ a ∧ z ∈ disk ∧ atPt t q z = y :=
    ⟨_, _, _, hy.1, hy.2.1, hy.2.2, by rw [atPt, tx_sp, tx_sp]⟩
  obtain ⟨γ, hg, -, he⟩ := h.shot_curve hq hz
  have hg' := hg.congr fun t ht => (he t ht).symm
  exact (shot_deriv (h.second 0 hy)).unique
    (((Lor.geoOn_flat_iff _).mp hg' t ht).2.hasDerivAt (isOpen_Ioo.mem_nhds ht))

lemma seed_eq (hq : q ∈ spanQ a) (hz : z ∈ disk) :
    seed (s.H D) q z = s.initial (q, width D q • z) := by
  obtain ⟨_, -, h0, he⟩ := h.shot_curve hq hz
  rw [he 0 zero_spanT] at h0
  exact h0

lemma carry_rep (hq : q ∈ spanQ a) {w : V 3} (hz : rep D w q ∈ disk) :
    fderiv ℝ (pd 0 (s.H D)) (atPt 0 q (rep D w q)) (track D q (rep D w q)) =
      s.A q (seed (s.H D) q (rep D w q)) := by
  have he : (fun t => seed (s.H D) t (rep D w t)) =ᶠ[𝓝 q]
      fun t => s.P t (s.Z w) := by
    filter_upwards [open_spanQ.eventually_mem hq,
      (rep_deriv D w q).continuousAt.eventually (open_disk.eventually_mem hz)] with t ht hz
    rw [h.seed_eq ht hz, width_rep]; rfl
  rw [h.seed_eq hq hz, width_rep]
  exact (seed_deriv (h.second 0 (atPt_mem zero_spanT hq hz))).unique
    ((s.parallel hq (s.Z w)).congr_of_eventuallyEq he)

lemma test : Test a D c (s.H D) := by
  have he {q} (hq : q ∈ spanQ a) : axis (s.H D) q = s.p q := s.start D hq 0
  refine {
    pos := (he s.zero).trans s.p0
    vel := (h.velocity_eq s.zero).trans s.v0
    drift := ?_
    start := fun _ hq z _ => (s.start D hq z).trans (he hq).symm
    shot := h.shot_eq
    mark := ?_
    center := ?_
    carry := ?_ }
  · intro q hq
    rw [he hq, h.velocity_eq hq, ← gamma_apply]
    exact (axis_deriv (h.second 1 (atPt_mem zero_spanT hq zero_disk))).unique
      ((s.dv hq).congr_of_eventuallyEq
        ((open_spanQ.eventually_mem hq).mono fun _ hq => h.velocity_eq hq))
  · intro z hz
    rw [H_pt]
    exact h.mark _ (in_thin D s.zero hz)
  · rw [h.seed_eq s.zero zero_disk, smul_zero, initial_zero]
  · intro q hq z hz
    rw [he hq, h.velocity_eq hq, ← gamma_apply]
    rw [← rep_width D q z] at hz ⊢
    exact h.carry_rep hq hz

end

lemma end_dz (x : V 4) (hx : x ∈ fermiTube a) (w : V 3) :
    fderiv ℝ (endMap (s.H D)) x (tx 0 w) =
      fderiv ℝ s.F (squeeze D x) (0, width D (x 0) • w) := by
  rw [end_eq, fderiv_comp x (h.F_diff (squeeze_maps D hx))
    ((smooth_squeeze D).differentiable (by decide) x), ContinuousLinearMap.comp_apply,
    squeeze_dz]

variable [Lor.GeoAPI] [ConnectAPI]

theorem witness (hD : 0 ≤ D) : Witness ζ a D c (s.H D) where
  toTest := h.test
  maps := fun _ hy => (h.raw _ (scale_maps D hy)).2.2
  smooth := fun _ hy => (h.smooth hy).contDiffWithinAt
  growth := h.growth
  inj := by rw [end_eq]; exact h.inj.comp (unsqueeze D).injective.injOn (squeeze_maps D)
  immersive x hx := by
    have hb := squeeze_maps D hx
    rw [end_eq, fderiv_comp x (h.F_diff hb)
      ((smooth_squeeze D).differentiable (by decide) x)]
    exact (h.diff _ hb).1.comp (squeeze_imm D x)
  seam_only x hx he := by
    rw [end_eq] at he
    exact h.seam hD (squeeze_maps D hx) he
  central q hq := by
    rw [end_eq, Function.comp_apply, squeeze, sp_tx, smul_zero, tx_zero, s.middle hq]
    exact (s.start D hq 0).symm
  spatial x hx w hn := by
    rw [Lor.first, Mfd.pullback_flat, Coord.bil_pullback, jacmat_mulVec, h.end_dz x hx, end_eq]
    exact h.spatial _ (squeeze_maps D hx) _ (smul_ne_zero (width_pos ..).ne' hn)
  frame w q hq := by
    obtain ⟨_, hu⟩ := s.carry_frame (tx 0 w) q hq
    refine ⟨_, hu.congr (fun r hr => s.start D hr 0) ?_ hq⟩
    intro r hr
    dsimp only
    rw [h.end_dz _ (tx_tube hr zero_disk), squeeze, sp_tx, smul_zero, tx_zero,
      smul_inv_smul₀ (width_pos ..).ne', s.linearize hr, zero_smul, zero_add]

end Ready
end Spine
end

/-!
# Calculus of small errors

For the tube estimates; we test uniformity on arbitrary sequences, so
we can reason as if having a single point (possibly at infinity).
Relative to a large scale T:

* `Slow` quantities grow slower than any exponential;
* `Tiny` quantities go to zero even when multiplied by slow factors;
* `Moderate` describes germs with slowly bounded jets.

For example along a segment of tiny length, a sufficiently moderate
function has tiny variation; and if at one point its differential is
bounded below (with losses ("condition numbers") allowed to be any
slow quantity), we're still locally injective there even on the whole
tiny scale.
-/

section

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

variable {I X E F G : Type*} {l : Filter I} {T : I → ℝ}

/-! ### Testing uniformity by selection -/

lemma choose_eventually [Nonempty X] {p : I → X → Prop}
    (h : ∀ᶠ i in l, ∃ x, p i x) : ∃ f : I → X, ∀ᶠ i in l, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ hp => Classical.epsilon_spec hp⟩

lemma uniform [Nonempty X] {p r : I → X → Prop}
    (he : ∀ᶠ i in l, ∃ x, p i x)
    (h : ∀ x : I → X, (∀ᶠ i in l, p i (x i)) → ∀ᶠ i in l, r i (x i)) :
    ∀ᶠ i in l, ∀ x, p i x → r i x := by
  have hbad : ∀ᶠ i in l, ∃ x, p i x ∧ (r i x → ∀ y, p i y → r i y) := by
    filter_upwards [he] with i hi
    by_cases ha : ∀ y, p i y → r i y
    · exact hi.imp fun _ hp => ⟨hp, fun _ => ha⟩
    · push Not at ha
      exact ha.imp fun _ hp => ⟨hp.1, fun hr => (hp.2 hr).elim⟩
  obtain ⟨x, hx⟩ := choose_eventually hbad
  exact (hx.and (h x (hx.mono fun _ h => h.1))).mono fun _ h => h.1.2 h.2

/-! ### Tiny errors -/

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {x : I → E} {y : I → F} {z : I → G}

def Tiny (l : Filter I) (T : I → ℝ) (x : I → E) : Prop :=
  ∀ ⦃b : I → ℝ⦄, Slow l T b → ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ i in l, |b i| * ‖x i‖ < ε

lemma tiny_exp (ht : Tendsto (fun i => |T i|) l atTop) {c : ℝ} (hc : 0 < c) :
    Tiny l T (fun i => Real.exp (-(c * |T i|))) := by
  intro b hb ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hb.decay ht hc) ε hε] with i he
  rwa [dist_zero_right, norm_smul, mul_comm] at he

namespace Tiny

lemma tendsto (h : Tiny l T x) : Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simpa only [abs_one, one_mul, dist_zero_right] using h (slow_const 1)

lemma slow (h : Tiny l T x) : Slow l T x := .of_tendsto h.tendsto

lemma time_le (hx : Tiny l T x) {T' : I → ℝ} (ht : ∀ᶠ i in l, |T' i| ≤ |T i|) :
    Tiny l T' x :=
  fun _ hb => hx (hb.time_le (B := 0) zero_lt_one
    (by simpa only [one_mul, add_zero] using ht))

lemma of_le (hx : Tiny l T x) (h : ∀ᶠ i in l, ‖y i‖ ≤ ‖x i‖) : Tiny l T y := by
  intro b hb ε hε
  filter_upwards [h, hx hb hε] with i h he
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_lt he

lemma of_mul (hx : Tiny l T x) {a : I → ℝ} (ha : Slow l T a)
    (h : ∀ᶠ i in l, ‖y i‖ ≤ a i * ‖x i‖) : Tiny l T y := by
  intro b hb ε hε
  filter_upwards [h, hx (hb.mul ha) hε] with i h he
  rw [abs_mul, mul_assoc] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (abs_nonneg _)) he

lemma of_add (hx : Tiny l T x) (hy : Tiny l T y)
    (h : ∀ᶠ i in l, ‖z i‖ ≤ ‖x i‖ + ‖y i‖) : Tiny l T z := by
  intro b hb ε hε
  filter_upwards [h, hx hb (half_pos hε), hy hb (half_pos hε)] with i h hx hy
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add hx hy).trans_eq (add_halves _)

lemma prodMk (hx : Tiny l T x) (hy : Tiny l T y) : Tiny l T (fun i => (x i, y i)) :=
  hx.of_add hy (.of_forall fun _ => max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

lemma segment [NormedSpace ℝ E] {x' z p : I → E}
    (hx : Tiny l T (fun i => x i - p i)) (hx' : Tiny l T (fun i => x' i - p i))
    (hz : ∀ᶠ i in l, z i ∈ segment ℝ (x i) (x' i)) :
    Tiny l T (fun i => z i - p i) := by
  apply hx.of_add hx'
  filter_upwards [hz] with i hz
  simp only [← dist_eq_norm]
  exact (convex_closedBall (p i) _).segment_subset
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_right dist_nonneg))
    (Metric.mem_closedBall.mpr (le_add_of_nonneg_left dist_nonneg)) hz

lemma zero : Tiny l T (fun _ => (0 : E)) := by
  intro b _ ε hε
  simp [hε]

lemma self : Tiny l T (fun i => x i - x i) := by
  simp only [sub_self]
  exact zero

end Tiny

/-! ### Moderate jets -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

structure Moderate (l : Filter I) (T : I → ℝ) (k : ℕ) (f : I → E → F)
    (x : I → E) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (x i)
  jet : Slow l T (fun i => jnorm k (f i) (x i))

variable {k : ℕ} {f : I → E → F}

lemma slow_max {a b : I → ℝ} (ha : Slow l T a) (hb : Slow l T b) :
    Slow l T (fun i => max (a i) (b i)) := by
  apply (ha.norm.add hb.norm).of_le_real
  refine .of_forall fun i => ?_
  rcases max_choice (a i) (b i) with h | h
  · rw [h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]; exact le_add_of_nonneg_left (norm_nonneg _)

namespace Moderate

lemma value (h : Moderate l T k f x) : Slow l T (fun i => f i (x i)) :=
  h.jet.of_le_real (.of_forall fun _ => norm_le_jnorm ..)

lemma jet_of_le {a : I → ℝ} (ha : Slow l T a)
    (h : ∀ᶠ i in l, jnorm k (f i) (x i) ≤ a i) :
    Slow l T (fun i => jnorm k (f i) (x i)) :=
  ha.of_le_real (h.mono fun _ hi => (Real.norm_of_nonneg (jnorm_nonneg ..)).trans_le hi)

lemma mono (h : Moderate l T k f x) {j} (hj : j ≤ k) : Moderate l T j f x :=
  ⟨h.smooth, jet_of_le h.jet (.of_forall fun _ => jnorm_mono hj)⟩

lemma cd (h : Moderate l T k f x) : ∀ᶠ i in l, ContDiffAt ℝ k (f i) (x i) :=
  h.smooth.mono fun _ hi => hi.of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))

lemma zero (h : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (x i)) (hv : Slow l T (fun i => f i (x i))) :
    Moderate l T 0 f x :=
  ⟨h, by simpa only [jnorm_zero] using hv.norm⟩

lemma const (hy : Slow l T y) : Moderate l T k (fun i _ => y i) x :=
  ⟨.of_forall fun _ => contDiffAt_const, by simpa only [jnorm_const] using hy.norm⟩

lemma fd (hf : Moderate l T (k + 1) f x) :
    Moderate l T k (fun i => fderiv ℝ (f i)) x :=
  ⟨hf.smooth.mono fun _ h => h.fderiv_right le_rfl,
    jet_of_le hf.jet (.of_forall fun _ => jnorm_fderiv_le)⟩

lemma post (hf : Moderate l T k f x) (L : F →L[ℝ] G) :
    Moderate l T k (fun i u => L (f i u)) x :=
  ⟨hf.smooth.mono fun _ h => L.contDiff.contDiffAt.comp _ h,
    jet_of_le ((slow_const ‖L‖).mul hf.jet) (hf.cd.mono fun _ => jnorm_clm_comp L)⟩

lemma derive {f g : I → ℝ → F} {x : I → ℝ} (hf : Moderate l T k f x)
    (hg : Moderate l T k g x)
    (h : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), HasDerivAt (f i) (g i y) y) :
    Moderate l T (k + 1) f x := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ F (.id ℝ ℝ)
  refine ⟨hf.smooth, jet_of_le (slow_max hf.value.norm (hg.post L).jet) ?_⟩
  filter_upwards [h] with i hi
  rw [jnorm_succ']
  exact max_le_max le_rfl (jnorm_congr (hi.mono fun _ h => h.hasFDerivAt.fderiv)).le

lemma ident (hx : Slow l T x) : Moderate l T k (fun _ x => x) x := by
  refine ⟨.of_forall fun _ => contDiffAt_id, ?_⟩
  cases k with
  | zero => simpa only [jnorm_zero] using hx.norm
  | succ k =>
    have h : fderiv ℝ (fun x : E => x) = fun _ => .id ℝ E := funext fun _ => fderiv_id
    simp only [jnorm_succ', h, jnorm_const]
    exact slow_max hx.norm (slow_const _)

lemma add {g : I → E → F} (hf : Moderate l T k f x) (hg : Moderate l T k g x) :
    Moderate l T k (fun i u => f i u + g i u) x :=
  ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2,
    jet_of_le (hf.jet.add hg.jet) ((hf.cd.and hg.cd).mono fun _ h => jnorm_add h.1 h.2)⟩

lemma neg (hf : Moderate l T k f x) : Moderate l T k (fun i u => -f i u) x :=
  hf.post (-ContinuousLinearMap.id ℝ _)

lemma prodMk {g : I → E → G} (hf : Moderate l T k f x) (hg : Moderate l T k g x) :
    Moderate l T k (fun i u => (f i u, g i u)) x :=
  ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.prodMk h.2,
    jet_of_le (slow_max hf.jet hg.jet)
      ((hf.cd.and hg.cd).mono fun _ h => (jnorm_prodMk h.1 h.2).le)⟩

lemma ap {f : I → E → F →L[ℝ] G} {g : I → E → F}
    (hf : Moderate l T k f x) (hg : Moderate l T k g x) :
    Moderate l T k (fun i u => f i u (g i u)) x :=
  ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.clm_apply h.2,
    jet_of_le (((slow_const (2 ^ k : ℝ)).mul hf.jet).mul hg.jet)
      ((hf.cd.and hg.cd).mono fun _ h => jnorm_clm_apply h.1 h.2)⟩

lemma smul {r : I → E → ℝ} (hr : Moderate l T k r x) (hf : Moderate l T k f x) :
    Moderate l T k (fun i u => r i u • f i u) x :=
  (hr.post (ContinuousLinearMap.lsmul ℝ ℝ)).ap hf

lemma chain {g : I → F → G} (hf : Moderate l T k f x)
    (hg : Moderate l T k g (fun i => f i (x i))) :
    Moderate l T k (fun i u => g i (f i u)) x :=
  ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.2.comp _ h.1,
    jet_of_le (((slow_const (k.factorial : ℝ)).mul hg.jet).mul
      ((slow_max (slow_const (1 : ℝ)) hf.jet).pow k))
      ((hf.cd.and hg.cd).mono fun _ h => jnorm_comp h.2 h.1)⟩

lemma near {g : E → F} {a} (hx : Tendsto x l (𝓝 a))
    (hg : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ g b) :
    Moderate l T k (fun _ => g) x :=
  ⟨hx.eventually hg, .of_tendsto ((hg.self_of_nhds.of_le
    (by exact_mod_cast le_top (a := (k : ℕ∞)))).continuousAt_jnorm.tendsto.comp hx)⟩

end Moderate

/-! ### Mean value estimates -/

variable {x' : I → E} {L : I → E →L[ℝ] F}

/-- To pass from segment-wise estimates to estimates of increments,
attain the max derivative error on each segment, giving another
sequence. Here and in the application, we use the freedom to choose
arbitrary selectors on the segments. In particular there's no need
to assume a neighborhood where a specific bound holds. -/
lemma max_error (L : I → E →L[ℝ] F)
    (hs : ∀ z : I → E, (∀ᶠ i in l, z i ∈ segment ℝ (x i) (x' i)) →
      ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (z i)) :
    ∃ z : I → E, (∀ᶠ i in l, z i ∈ segment ℝ (x i) (x' i)) ∧
      ∀ᶠ i in l, ‖f i (x' i) - f i (x i) - L i (x' i - x i)‖ ≤
        ‖fderiv ℝ (f i) (z i) - L i‖ * ‖x' i - x i‖ := by
  simp only [← eventually_and]
  apply choose_eventually (p := fun i z => z ∈ segment ℝ (x i) (x' i) ∧
    ‖f i (x' i) - f i (x i) - L i (x' i - x i)‖ ≤
      ‖fderiv ℝ (f i) z - L i‖ * ‖x' i - x i‖)
  have hu : ∀ᶠ i in l, ∀ z ∈ segment ℝ (x i) (x' i), ContDiffAt ℝ ∞ (f i) z :=
    uniform (.of_forall fun _ => ⟨_, left_mem_segment ..⟩) hs
  filter_upwards [hu] with i hi
  have hc : IsCompact (segment ℝ (x i) (x' i)) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨z, hz, he⟩ := hc.exists_isMaxOn (f := fun u => ‖fderiv ℝ (f i) u - L i‖)
    ⟨_, left_mem_segment ..⟩
    (fun _ hu => (((hi _ hu).continuousAt_fderiv (by decide)).sub continuousAt_const).norm
      |>.continuousWithinAt)
  exact ⟨z, hz, (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hu => (hi _ hu).differentiableAt (by decide)) (fun _ hu => he hu)
    (left_mem_segment ..) (right_mem_segment ..)⟩

lemma tiny_diff (hd : Tiny l T (fun i => x' i - x i))
    (hs : ∀ z : I → E, (∀ᶠ i in l, z i ∈ segment ℝ (x i) (x' i)) →
      Moderate l T 1 f z) :
    Tiny l T (fun i => f i (x' i) - f i (x i)) := by
  obtain ⟨z, hz, hm⟩ := max_error (fun _ => 0) (fun z hz => (hs z hz).smooth)
  exact hd.of_mul (hs z hz).fd.value.norm
    (by simpa only [zero_apply, sub_zero] using hm)

lemma Tiny.image (hx : Tiny l T x)
    (hm : ∀ z, Tiny l T z → Moderate l T 1 f z) :
    Tiny l T (fun i => f i (x i) - f i 0) := by
  have hd : Tiny l T (fun i => x i - 0) := by simpa only [sub_zero]
  exact tiny_diff hd fun z hz => hm z
    (by simpa only [sub_zero] using Tiny.self.segment hd hz)

/-! ### Conditioning and local injectivity -/

/-- A slow lower-bound loss for a family of linear maps. -/
def Conditioned (l : Filter I) (T : I → ℝ) (L : I → E →L[ℝ] F) : Prop :=
  ∃ b, Slow l T b ∧ ∀ᶠ i in l, 0 < b i ∧ ∀ v, ‖v‖ ≤ b i * ‖L i v‖

namespace Conditioned

lemma kernel (hc : Conditioned l T L) {a : I → ℝ} (ha : Tiny l T a) :
    ∀ᶠ i in l, ∀ v, ‖L i v‖ ≤ a i * ‖v‖ → v = 0 := by
  obtain ⟨b, hb, hc⟩ := hc
  filter_upwards [hc, ha hb zero_lt_one] with i hi h v hv
  rw [abs_of_pos hi.1] at h
  by_contra hne
  apply not_lt_of_ge (hi.2 v)
  refine (mul_le_mul_of_nonneg_left hv hi.1.le).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hne)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hi.1.le) h)

lemma injective (hc : Conditioned l T L) {M : I → E →L[ℝ] F}
    (hd : Tiny l T (fun i => M i - L i)) :
    ∀ᶠ i in l, Function.Injective (M i) := by
  have h : Tiny l T (fun i => ‖M i - L i‖) :=
    hd.of_le (.of_forall fun _ => (norm_norm _).le)
  filter_upwards [hc.kernel h] with i hi
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply hi
  simpa only [sub_apply, hv, zero_sub, norm_neg] using (M i - L i).le_opNorm v

lemma separate (hc : Conditioned l T L)
    (hd : ∀ z : I → E, (∀ᶠ i in l, z i ∈ segment ℝ (x i) (x' i)) →
      (∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (z i)) ∧
      Tiny l T (fun i => fderiv ℝ (f i) (z i) - L i)) :
    ∀ᶠ i in l, f i (x i) = f i (x' i) → x i = x' i := by
  obtain ⟨z, hz, hm⟩ := max_error L (fun z hz => (hd z hz).1)
  have h : Tiny l T (fun i => ‖fderiv ℝ (f i) (z i) - L i‖) :=
    (hd z hz).2.of_le (.of_forall fun _ => (norm_norm _).le)
  filter_upwards [hm, hc.kernel h] with i hm hi he
  rw [he, sub_self, zero_sub, norm_neg] at hm
  exact (sub_eq_zero.mp (hi _ hm)).symm

end Conditioned
end

/-!
# The limiting argument for thin tubes

Verification of tube estimates for a fixed spine and sufficiently
thin tubes (`Spine.ready`).

To test uniform estimates as D → ∞ we can give ourselves any
sequence of points. At axis parameter q, use scale
`T = D · max(1, |q|)`. The width `exp(-D · (1+q²))` is exponentially
small at this scale, but any ordinary exponential in q is slow.
We apply the calculus of tiny quantities above.

In particular for injectivity:

* At fixed q, moving out transversely has tiny effect on position
  and differential (of the **raw** coordinates-to-cylinder map,
  *before* squeezing).
* If two points map to the same position, the displacement between
  their projections onto the axis is therefore tiny (at the lesser
  scale). So their axis parameters x ≤ y also differ by a tiny
  amount. Indeed, using monotonicity and exponential lower bound on
  axis velocity in the time direction, we can first see this for x
  and min(y, x+1).
* Then we are within the injectivity radius given by slow estimates
  on second derivatives and conditioning at the axis.
-/

section

open Search _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {δ ζ a : ℝ} {c : Cand} {T q r : ℝ → ℝ}

/-! ### Scales -/

/-- Time scale for estimates around q. -/
def size (q : ℝ → ℝ) (D : ℝ) := D * max 1 |q D|

lemma le_size (q : ℝ → ℝ) {D} (h : 0 ≤ D) : D ≤ size q D :=
  le_mul_of_one_le_right h (le_max_left ..)

lemma large (q) : Tendsto (fun D => |size q D|) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono
    fun _ h => (le_size q h).trans (le_abs_self _)) tendsto_id

lemma slow_D (q) : Slow atTop (size q) (fun D => D) :=
  slow_time.of_le_real ((eventually_ge_atTop 0).mono fun _ h =>
    (Real.norm_of_nonneg h).trans_le (le_size q h))

lemma tiny_width (q) : Tiny atTop (size q) (fun D => width D (q D)) := by
  apply (tiny_exp (large q) zero_lt_one).of_le
  filter_upwards [eventually_ge_atTop 0] with D hD
  rw [width, neg_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    abs_of_nonneg (hD.trans (le_size q hD)), Real.exp_le_exp, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (sq_nonneg _)) ?_) hD
  nlinarith only [sq_abs (q D), sq_nonneg (|q D| - 1), sq_nonneg (q D)]

/-- Probe the axis at a parameter whose exponential is slow.
Typically we choose `T = size q` based on an original parameter q
and then keep that choice, probing also at nearby parameters. -/
structure Probe (a : ℝ) (T q : ℝ → ℝ) : Prop where
  mem : ∀ᶠ D in atTop, q D ∈ spanQ a
  exp (B : ℝ) : Slow atTop T (fun D => Real.exp (B * |q D|))

lemma probe (h : ∀ᶠ D in atTop, q D ∈ spanQ a) : Probe a (size q) q := by
  refine ⟨h, fun B => slow_iff.mpr fun ε hε => ⟨1, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (B / ε), eventually_ge_atTop 0] with D h hD
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_le_exp,
    abs_of_nonneg (hD.trans (le_size q hD)), size, ← mul_assoc]
  exact mul_le_mul ((div_le_iff₀' hε).mp h) (le_max_right ..) (abs_nonneg _) (mul_nonneg hε.le hD)

lemma Probe.slow (h : Probe a T q) : Slow atTop T q := by
  apply (h.exp 1).of_le_real
  refine .of_forall fun D => ?_
  rw [one_mul]
  exact (lt_add_one _).le.trans (Real.add_one_le_exp _)

lemma Probe.near (h : Probe a T q) (hm : ∀ᶠ D in atTop, r D ∈ spanQ a)
    (hd : ∀ᶠ D in atTop, |r D - q D| ≤ 1) : Probe a T r := by
  refine ⟨hm, fun B => ((h.exp |B|).mul (slow_const (Real.exp |B|))).of_le_real ?_⟩
  filter_upwards [hd] with D hd
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp,
    ← mul_add_one]
  have he := le_add_of_sub_left_le ((abs_sub_abs_le_abs_sub (r D) (q D)).trans hd)
  exact mul_le_mul (le_abs_self _) he (abs_nonneg _) (abs_nonneg _)

namespace Spine

variable (s : Spine δ ζ a c)

/-! ### Estimates on the axis -/

lemma slow_p (h : Probe a T q) : Slow atTop T (fun D => s.p (q D)) := by
  obtain ⟨B, hb⟩ := s.p_bound
  apply (((slow_const B).mul h.slow.norm).add (slow_const ‖s.p 0‖)).of_le_real
  exact h.mem.mono fun _ hq => (norm_le_norm_sub_add _ _).trans (add_le_add (hb _ hq) le_rfl)

lemma slow_P (h : Probe a T q) : Slow atTop T (fun D => s.P (q D)) := by
  obtain ⟨B, hb⟩ := s.P_bound
  exact (h.exp B).of_le_real (h.mem.mono fun _ hq => (hb _ hq).1)

lemma mod_gamma (h : Probe a T q) :
    Moderate atTop T 4 (fun _ => gamma c.g) (fun D => s.p (q D)) := by
  obtain ⟨B, hb⟩ := s.buffer.gamma_jet
  exact ⟨h.mem.mono fun _ hq => s.buffer.smooth_gamma (s.here hq),
    Moderate.jet_of_le (slow_const B) (h.mem.mono fun _ hq => hb _ (s.here hq))⟩

lemma mod_axis (h : Probe a T q) {k} (hk : k ≤ 4) :
    Moderate atTop T k (fun _ => s.p) q ∧
    Moderate atTop T k (fun _ => s.v) q ∧
    Moderate atTop T k (fun _ => s.P) q := by
  have hn := h.mem.mono fun _ hq => open_spanQ.mem_nhds hq
  induction k with
  | zero =>
    obtain ⟨B, hb⟩ := s.bound
    obtain ⟨hp, hv, hP⟩ := s.smooth
    exact ⟨.zero (hn.mono fun _ => hp.contDiffAt) (s.slow_p h),
      .zero (hn.mono fun _ => hv.contDiffAt) (.of_bound (h.mem.mono fun _ => hb _)),
      .zero (hn.mono fun _ => hP.contDiffAt) (s.slow_P h)⟩
  | succ k ih =>
    have hk := Nat.le_of_succ_le hk
    obtain ⟨hp, hv, hP⟩ := ih hk
    have hA := ((hp.chain ((s.mod_gamma h).mono hk)).ap hv).neg
    have hC := hA.post (ContinuousLinearMap.compL ℝ (V 4) (V 4) (V 4))
    refine ⟨hp.derive hv ?_, hv.derive (hv.neg.add (hA.ap hv)) ?_, hP.derive (hC.ap hP) ?_⟩
    · exact h.mem.mono fun _ hq => (open_spanQ.eventually_mem hq).mono fun _ h => s.dp h
    · exact h.mem.mono fun _ hq => (open_spanQ.eventually_mem hq).mono fun _ h => s.dv h
    · exact h.mem.mono fun _ hq => (open_spanQ.eventually_mem hq).mono fun _ h => s.dP h

lemma conditioned [Lor.GeoAPI] (h : Probe a T q) :
    Conditioned atTop T (fun D => fderiv ℝ s.F (q D, 0)) := by
  obtain ⟨C, hC, B, hb⟩ := s.differential_bound
  exact ⟨_, (slow_const C).mul (h.exp B),
    h.mem.mono fun _ hq => ⟨mul_pos hC (Real.exp_pos _), hb _ hq⟩⟩

/-! ### Off-axis estimates

Work at any tiny spatial argument. Initial velocities are then
tiny too, so the uniform short-shot bounds apply, giving moderate
jets by composition. Returning to order-one estimates we see the
positions reached are also at tiny displacement from the axis.
-/

variable {t : ℝ → ℝ} {w : ℝ → V 3}

lemma mod_load (ht : Slow atTop T t) (hq : Probe a T q) (hw : Tiny atTop T w) :
    Moderate atTop T 4 (fun _ => s.load) (fun D => (t D, q D, w D)) := by
  obtain ⟨hp, _, hP⟩ := s.mod_axis hq le_rfl
  have h := Moderate.ident (k := 4) (ht.prodMk (hq.slow.prodMk hw.slow))
  have hb := h.post (.snd ℝ ℝ Strip)
  have hx := hb.post (.fst ℝ _ _)
  have hz := Moderate.near (T := T) (k := 4) hw.tendsto s.smooth_Z
  exact (hx.chain hp).prodMk ((h.post (.fst ℝ _ _)).smul
    ((hx.chain hP).ap ((hb.post (.snd ℝ _ _)).chain hz)))

lemma tiny_initial (hq : Probe a T q) (hw : Tiny atTop T w) :
    Tiny atTop T (fun D => s.initial (q D, w D)) := by
  have h := hw.image (f := fun _ => s.Z) (fun _ hz => .near hz.tendsto s.smooth_Z)
  simp only [s.Z0, sub_zero] at h
  exact h.of_mul (s.slow_P hq).norm (.of_forall fun _ => (s.P _).le_opNorm _)

section
variable [Lor.GeoCore]

lemma mod_disp (hq : Probe a T q) {u : ℝ → V 4} (hu : Tiny atTop T u) :
    (∀ᶠ D in atTop, Fires δ c.g (s.p (q D), u D)) ∧
    Moderate atTop T 4 (fun _ => disp δ c.g) (fun D => (s.p (q D), u D)) := by
  obtain ⟨η, hη, B, hb⟩ := s.buffer.shots
  have hu := hu.tendsto.norm.eventually (gt_mem_nhds (norm_zero.trans_lt hη))
  have hh := (hq.mem.and hu).mono fun D h => hb _ (s.stays h.1) (u D) h.2
  refine ⟨hh.mono fun _ h => h.1, ⟨hh.mono fun _ h => ?_,
    Moderate.jet_of_le (slow_const B) (hh.mono fun _ h => h.2)⟩⟩
  exact (h.1.smooth s.buffer.reg).sub contDiffAt_fst

lemma mod_raw (ht : Slow atTop T t) (hq : Probe a T q) (hw : Tiny atTop T w) :
    (∀ᶠ D in atTop, Fires δ c.g (s.load (t D, q D, w D))) ∧
    Moderate atTop T 4 (fun _ => s.raw) (fun D => (t D, q D, w D)) := by
  have hu : Tiny atTop T (fun D => t D • s.initial (q D, w D)) :=
    (s.tiny_initial hq hw).of_mul ht.norm (.of_forall fun _ => (norm_smul ..).le)
  obtain ⟨hf, hd⟩ := s.mod_disp hq hu
  have hl := s.mod_load ht hq hw
  refine ⟨hf, ?_⟩
  have he : s.raw = fun u => disp δ c.g (s.load u) + (s.load u).1 :=
    funext fun _ => (sub_add_cancel ..).symm
  rw [he]
  exact (hl.chain hd).add (hl.post (.fst ℝ _ _))

lemma around (ht : Slow atTop T t) (hq : Probe a T q) (hw : Tiny atTop T w) :
    Tiny atTop T (fun D => s.raw (t D, q D, w D) - s.p (q D)) := by
  let f (D : ℝ) (z : V 3) := s.raw (t D, q D, z)
  have hd (z) (hz : Tiny atTop T z) : Moderate atTop T 1 f z :=
    ((Moderate.const ht).prodMk
      ((Moderate.const hq.slow).prodMk (.ident hz.slow))).chain
      ((s.mod_raw ht hq hz).2.mono (by decide))
  apply (hw.image hd).of_le
  filter_upwards [hq.mem] with D h
  have he : f D 0 = s.p (q D) := by
    unfold f raw
    rw [Function.comp_apply, load, initial, s.Z0, map_zero, smul_zero]
    exact shot_zero s.buffer.reg₂ (s.here h)
  rw [he]

lemma mod_F (hq : Probe a T q) (hw : Tiny atTop T w) :
    Moderate atTop T 4 (fun _ => s.F) (fun D => (q D, w D)) :=
  ((Moderate.const (slow_const (1 : ℝ))).prodMk (.ident (hq.slow.prodMk hw.slow))).chain
    (s.mod_raw (slow_const 1) hq hw).2

end

end Spine

/-! ### Local variation and injectivity -/

variable {b b' : ℝ → Strip}

/-- Near the axial point at q. -/
structure Cluster (a : ℝ) (T q : ℝ → ℝ) (b : ℝ → Strip) : Prop where
  mem : ∀ᶠ D in atTop, (b D).1 ∈ spanQ a
  tiny : Tiny atTop T (fun D => b D - (q D, 0))

lemma Probe.center (h : Probe a T q) : Cluster a T q (fun D => (q D, 0)) :=
  ⟨h.mem, .self⟩

lemma on_side (hm : ∀ᶠ D in atTop, (b D).1 ∈ spanQ a)
    (hq : Tiny atTop T (fun D => (b D).1 - q D))
    (hw : Tiny atTop T (fun D => (b D).2)) :
    Cluster a T q b := by
  have hs : Tiny atTop T (fun D => (b D).2 - 0) := by simpa only [sub_zero]
  exact ⟨hm, hq.prodMk hs⟩

lemma Cluster.segment (h : Cluster a T q b) (h' : Cluster a T q b') {z : ℝ → Strip}
    (hz : ∀ᶠ D in atTop, z D ∈ segment ℝ (b D) (b' D)) :
    Cluster a T q z := by
  refine ⟨?_, h.tiny.segment h'.tiny hz⟩
  have hv : Convex ℝ {b : Strip | b.1 ∈ spanQ a} :=
    fun _ hx _ hy => convex_Ioi (-a) (show _ ∈ spanQ a from hx) hy
  filter_upwards [h.mem, h'.mem, hz] with D h h' hz
  exact hv.segment_subset h h' hz

namespace Spine

variable (s : Spine δ ζ a c)

section
variable [Lor.GeoCore]

lemma mod_cluster (hq : Probe a T q) (hb : Cluster a T q b) :
    Moderate atTop T 4 (fun _ => s.F) b := by
  have hw : Tiny atTop T (fun D => (b D).2 - 0) :=
    hb.tiny.of_le (.of_forall fun _ => le_max_right ..)
  simp only [sub_zero] at hw
  refine s.mod_F (hq.near hb.mem ?_) hw
  filter_upwards [Metric.tendsto_nhds.mp hb.tiny.tendsto _ zero_lt_one] with D hd
  rw [dist_zero_right] at hd
  exact (norm_fst_le _).trans hd.le

/-- At points in the same cluster (tiny displacement from
the reference axial point) the estimates have a common scale;
the differential of F varies only by a tiny amount. -/
lemma variation (hq : Probe a T q) (hb : Cluster a T q b) :
    Tiny atTop T (fun D => fderiv ℝ s.F (b D) - fderiv ℝ s.F (q D, 0)) :=
  tiny_diff hb.tiny fun _ hz =>
    ((s.mod_cluster hq (hq.center.segment hb hz)).mono (j := 2) (by decide)).fd

end

section
variable [Lor.GeoAPI]

lemma separate (hq : Probe a T q) (hb : Cluster a T q b) (hb' : Cluster a T q b') :
    ∀ᶠ D in atTop, s.F (b D) = s.F (b' D) → b D = b' D :=
  (s.conditioned hq).separate fun _ hz =>
    have hc := hb.segment hb' hz
    ⟨(s.mod_cluster hq hc).smooth, s.variation hq hc⟩

lemma lower (hq : Probe a T q) :
    ∃ k, Slow atTop T k ∧
      ∀ᶠ D in atTop, 0 < k D ∧ 1 ≤ k D * s.v (q D) 0 := by
  obtain ⟨C, hC, B, hb⟩ := s.clock_bound
  exact ⟨_, (slow_const C).mul (hq.exp B),
    hq.mem.mono fun _ h => ⟨mul_pos hC (Real.exp_pos _), hb _ h⟩⟩

lemma diff_good (hq : Probe a T q) (hb : Cluster a T q b) :
    ∀ᶠ D in atTop, Function.Injective (fderiv ℝ s.F (b D)) ∧
      0 < fderiv ℝ s.F (b D) (1, 0) 0 := by
  have hd := s.variation hq hb
  refine ((s.conditioned hq).injective hd).and ?_
  obtain ⟨k, hk, he⟩ := s.lower hq
  filter_upwards [hd hk zero_lt_one, he, hq.mem] with D hd he hq
  let L := fderiv ℝ s.F (b D)
  let M := fderiv ℝ s.F (q D, 0)
  rw [abs_of_pos he.1] at hd
  have hi : ‖L - M‖ < s.v (q D) 0 :=
    lt_of_mul_lt_mul_left (hd.trans_le he.2) he.1.le
  have h := (norm_le_pi_norm _ 0).trans ((L - M).le_opNorm (1, 0))
  rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one, sub_apply,
    Pi.sub_apply, Real.norm_eq_abs] at h
  have ht : M (1, 0) = s.v (q D) := s.time_axis hq
  rw [ht] at h
  change 0 < L _ _
  linarith only [(abs_lt.mp (h.trans_lt hi)).1]

/-! ### Recovering the parameter -/

omit [Lor.GeoAPI] in
lemma clock_mvt {x y : ℝ} (hx : x ∈ spanQ a) (hy : x ≤ y) :
    ∃ u ∈ Icc x y, s.v u 0 * (y - x) = s.p y 0 - s.p x 0 := by
  rcases hy.eq_or_lt with rfl | h
  · exact ⟨x, left_mem_Icc.mpr le_rfl, by rw [sub_self, sub_self, mul_zero]⟩
  have hd (u) (hu : x ≤ u) := hasDerivAt_pi.mp (s.dp ((mem_Ioi.mp hx).trans_le hu)) 0
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun u => s.p u 0) (fun u => s.v u 0) h
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => hd u hu.1.le)
  exact ⟨u, Ioo_subset_Icc_self hu, (eq_div_iff (sub_pos.mpr h).ne').mp he⟩

lemma clock_mono {x y : ℝ} (hx : x ∈ spanQ a) (hy : x ≤ y) : s.p x 0 ≤ s.p y 0 := by
  obtain ⟨u, hu, he⟩ := s.clock_mvt hx hy
  obtain ⟨C, hC, B, hb⟩ := s.clock_bound
  have h := hb u ((mem_Ioi.mp hx).trans_le hu.1)
  have h' := pos_of_mul_pos_right (zero_lt_one.trans_le h)
    (mul_pos hC (Real.exp_pos _)).le
  rw [← sub_nonneg, ← he]
  exact mul_nonneg h'.le (sub_nonneg.mpr hy)

/-- If two axis points have a tiny displacement, the later
parameter differs from the earlier by a tiny amount. -/
lemma recover (hq : Probe a T q) (hr : ∀ᶠ D in atTop, q D ≤ r D)
    (hd : Tiny atTop T (fun D => s.p (r D) - s.p (q D))) :
    Tiny atTop T (fun D => r D - q D) := by
  let y (D) := min (r D) (q D + 1)
  have hy : ∀ᶠ D in atTop, q D ≤ y D :=
    hr.mono fun _ h => le_min h (le_add_of_nonneg_right zero_le_one)
  -- Sample velocity inside [q, y], where we can still probe at scale T.
  have hm := (hq.mem.and hy).mono fun _ h => s.clock_mvt h.1 h.2
  obtain ⟨u, hu⟩ := choose_eventually hm
  have hp : Probe a T u := by
    apply hq.near
    · exact (hq.mem.and hu).mono fun _ h => (mem_Ioi.mp h.1).trans_le h.2.1.1
    · filter_upwards [hu] with D hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1.1)]
      exact sub_le_iff_le_add'.mpr (hu.1.2.trans (min_le_right ..))
  obtain ⟨k, hk, he⟩ := s.lower hp
  -- y - q bounded by k times the displacement, so itself tiny.
  have he' : Tiny atTop T (fun D => y D - q D) := by
    apply hd.of_mul hk
    filter_upwards [he, hu, hy, hq.mem] with D he hu hy hq
    have hy' := sub_nonneg.mpr hy
    rw [Real.norm_of_nonneg hy']
    refine (le_mul_of_one_le_left hy' he.2).trans ?_
    rw [mul_assoc, hu.2]
    apply mul_le_mul_of_nonneg_left _ he.1.le
    have hb := s.clock_mono ((mem_Ioi.mp hq).trans_le hy) (min_le_left ..)
    exact (sub_le_sub hb le_rfl).trans ((le_abs_self _).trans
      (norm_le_pi_norm (s.p (r D) - s.p (q D)) 0))
  -- Eventually y = r.
  apply he'.of_le
  filter_upwards [he'.tendsto.eventually (gt_mem_nhds zero_lt_one)] with D h
  have hd : y D < q D + 1 := sub_lt_iff_lt_add'.mp h
  have hr := (min_lt_iff.mp hd).resolve_right (lt_irrefl _)
  rw [show y D = r D from min_eq_left hr.le]

end
end Spine

/-! ### Testing on the squeezed width -/

def clock (b : ℝ → Strip) (D : ℝ) := (b D).1
def rate (b : ℝ → Strip) := size (clock b)

def ThinSeq (a : ℝ) (b : ℝ → Strip) : Prop := ∀ᶠ D in atTop, b D ∈ thin a D

lemma ThinSeq.ax (h : ThinSeq a b) : Probe a (rate b) (clock b) :=
  probe (h.mono fun _ h => h.1)

lemma ThinSeq.tiny (h : ThinSeq a b) : Tiny atTop (rate b) (fun D => (b D).2) := by
  apply (tiny_width (clock b)).of_le
  filter_upwards [h] with D hb
  change ‖(b D).2‖ ≤ ‖width D (b D).1‖
  conv_lhs => rw [← width_rep D (b D).1 (b D).2, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (le_of_lt hb.2)

lemma ThinSeq.cluster (h : ThinSeq a b) : Cluster a (rate b) (clock b) b :=
  on_side h.ax.mem Tiny.self h.tiny

lemma ThinSeq.ordered (h : ThinSeq a b) (ha : a ≤ 1)
    (hle : ∀ᶠ D in atTop, clock b D ≤ clock b' D) :
    ∀ᶠ D in atTop, |rate b D| ≤ |rate b' D| := by
  filter_upwards [h.ax.mem, hle, eventually_ge_atTop 0] with D hb he hD
  rw [rate, abs_of_nonneg (hD.trans (le_size _ hD))]
  refine (mul_le_mul_of_nonneg_left ?_ hD).trans (le_abs_self (rate b' D))
  refine max_le (le_max_left ..) (abs_le.mpr ⟨?_, (he.trans (le_abs_self _)).trans
    (le_max_right ..)⟩)
  exact (neg_le_neg (ha.trans (le_max_left ..))).trans (mem_Ioi.mp hb).le

lemma in_zero (D) (ha : 0 < a) : (0, 0) ∈ thin a D :=
  ⟨zero_spanQ ha, by rw [rep, smul_zero]; exact zero_disk⟩

namespace Spine

variable (s : Spine δ ζ a c)

lemma displacement [Lor.GeoCore] (hb : ThinSeq a b) :
    Tiny atTop (rate b) (fun D => s.F (b D) - s.p (clock b D)) :=
  s.around (slow_const 1) hb.ax hb.tiny

/-- The global injectivity argument. Transfer position estimates
to the lesser of the two scales. `recover` places both points in
a single cluster at this scale; here we already know injectivity
by `separate`. -/
lemma no_cross [Lor.GeoAPI] (hb : ThinSeq a b) (hb' : ThinSeq a b')
    (hle : ∀ᶠ D in atTop, clock b D ≤ clock b' D)
    (he : ∀ᶠ D in atTop, s.F (b D) = s.F (b' D)) :
    ∀ᶠ D in atTop, b D = b' D := by
  have ho := hb.ordered s.collar.2 hle
  have hd : Tiny atTop (rate b) (fun D => s.p (clock b' D) - s.p (clock b D)) := by
    apply (s.displacement hb).of_add ((s.displacement hb').time_le ho)
    filter_upwards [he] with D he
    rw [he]
    simpa only [sub_sub_sub_cancel_left] using norm_sub_le (s.F (b' D) - s.p (clock b D))
      (s.F (b' D) - s.p (clock b' D))
  have hq := s.recover hb.ax hle hd
  have hc := on_side hb'.ax.mem hq (hb'.tiny.time_le ho)
  exact he.mp (s.separate hb.ax hb.cluster hc)

lemma injective [Lor.GeoAPI] : ∀ᶠ D in atTop, InjOn s.F (thin a D) := by
  let p (D : ℝ) (z : Strip × Strip) :=
    z.1 ∈ thin a D ∧ z.2 ∈ thin a D ∧ z.1.1 ≤ z.2.1 ∧ s.F z.1 = s.F z.2
  have he (D) : ∃ z, p D z := by
    have h := in_zero D s.collar.1
    exact ⟨((0, 0), (0, 0)), h, h, le_rfl, rfl⟩
  have hu : ∀ᶠ D in atTop, ∀ z, p D z → z.1 = z.2 := by
    apply uniform (.of_forall he)
    intro z hz
    exact s.no_cross (hz.mono fun _ h => h.1) (hz.mono fun _ h => h.2.1)
      (hz.mono fun _ h => h.2.2.1) (hz.mono fun _ h => h.2.2.2)
  filter_upwards [hu] with D h x hx y hy he
  rcases le_total x.1 y.1 with hxy | hyx
  · exact h (x, y) ⟨hx, hy, hxy, he⟩
  · exact (h (y, x) ⟨hy, hx, hyx, he.symm⟩).symm

end Spine

/-! ### Jets after squeezing -/

lemma slow_span {t : ℝ → ℝ} (h : ∀ᶠ D in atTop, t D ∈ spanT) :
    Slow atTop T t :=
  .of_bound (h.mono fun _ h => abs_le.mpr ⟨h.1.le, h.2.le⟩)

lemma mod_width (hq : Probe a (size q) q) (k : ℕ) :
    Moderate atTop (size q) k width q := by
  induction k with
  | zero =>
    refine .zero (.of_forall fun _ => ?_) (tiny_width q).slow
    exact (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.pow 2))).exp
  | succ k ih =>
    have hb := (slow_const (-2 : ℝ)).mul (slow_D q)
    exact ih.derive
      (((Moderate.const hb).smul (.ident hq.slow)).smul ih)
      (.of_forall fun _ => .of_forall fun _ => width_deriv ..)

lemma slow_pair_tx {n : ℕ} {y : ℝ → V (n + 1)} (h : Slow atTop T (fun D => y D 0))
    (h' : Slow atTop T (fun D => sp (y D))) : Slow atTop T y := by
  apply (h.prodMk h').of_le
  refine .of_forall fun D => ?_
  conv_lhs => rw [← tx_sp (y D), norm_tx]
  exact le_rfl

namespace Spine

variable (s : Spine δ ζ a c)

/-- A fourth jet bound on H of the form exp(B · (1 + norm of
argument)) is needed for the compact search. Testing on any
sequence gives moderate jets, so in fact B the ceiling of D will
suffice. -/
lemma growth [Lor.GeoCore] : ∀ᶠ D in atTop, Growth a (s.H D) := by
  suffices hu : ∀ᶠ D in atTop, ∀ y ∈ domain a, jnorm 4 (s.H D) y ≤
      Real.exp (⌈D⌉₊ * (1 + ‖y‖)) by
    exact hu.mono fun D h => ⟨⌈D⌉₊, h⟩
  apply uniform (.of_forall fun _ => ⟨_, atPt_mem zero_spanT s.zero zero_disk⟩)
  intro y hy
  let b (D) := squeeze D (sp (y D))
  have hb : ThinSeq a b := hy.mono fun D h => (scale_maps D h).2
  let T := rate b
  have ht : Slow atTop T (fun D => y D 0) := slow_span (hy.mono fun _ h => h.1)
  have hz : Slow atTop T (fun D => sp (sp (y D))) :=
    .of_bound (hy.mono fun _ h => le_of_lt h.2.2)
  have h := Moderate.ident (k := 4) (slow_pair_tx ht (slow_pair_tx hb.ax.slow hz))
  have hx := h.post (spCLM 4)
  have hq := hx.post (.proj 0)
  have hw := hq.chain (mod_width hb.ax 4)
  have hsc : Moderate atTop T 4 scale y :=
    (h.post (.proj 0)).prodMk (hq.prodMk (hw.smul (hx.post (spCLM 3))))
  have hH : Moderate atTop T 4 s.H y := hsc.chain (s.mod_raw ht hb.ax hb.tiny).2
  filter_upwards [hH.jet.le_exp (large _) zero_lt_one, eventually_ge_atTop 0] with D hd hD
  refine ((le_abs_self _).trans hd).trans (Real.exp_le_exp.mpr ?_)
  have he : |clock b D| ≤ ‖y D‖ := norm_le_pi_norm (y D) (0 : Fin 4).succ
  have hT : 0 ≤ T D := hD.trans (le_size _ hD)
  rw [one_mul, abs_of_nonneg hT]
  exact mul_le_mul (Nat.le_ceil _) (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (he.trans (le_add_of_nonneg_left zero_le_one)))
    (le_max_of_le_left zero_le_one) (Nat.cast_nonneg _)

lemma raw_good [Lor.GeoCore] :
    ∀ᶠ D in atTop, ∀ u ∈ spanT ×ˢ thin a D, Fires δ c.g (s.load u) ∧
      ContDiffAt ℝ ∞ s.raw u ∧ s.raw u ∈ region ζ := by
  apply uniform (.of_forall fun D => ⟨(0, 0, 0), zero_spanT, in_zero D s.collar.1⟩)
  intro u hu
  let b (D) := (u D).2
  have hb : ThinSeq a b := hu.mono fun _ h => h.2
  have ht : Slow atTop (rate b) (fun D => (u D).1) := slow_span (hu.mono fun _ h => h.1)
  obtain ⟨hf, hm⟩ := s.mod_raw ht hb.ax hb.tiny
  refine hf.and (hm.smooth.and ?_)
  have hn := (s.around ht hb.ax hb.tiny).tendsto.eventually s.margin
  filter_upwards [hn, hb.ax.mem] with D hn hq
  simpa only [add_sub_cancel] using! hn _ hq

/-! ### Spacelike slices

In raw coordinates consider the metric on transverse vectors.
On axis this is constant by parallel transport and positive definite
by launch slicing. Off axis variation is tiny on unit vectors
by the same jet methods. -/

variable {d : Data} {j C : ℝ}

lemma axial_energy [Lor.GeoAPI] [ConnectAPI] [ParallelAPI]
    (hs : Strong d δ j C c) :
    ∃ m > (0 : ℝ), ∀ q ∈ spanQ a, ∀ w, ‖w‖ = 1 → m ≤ s.energy w (q, 0) := by
  let e (w : V 3) := bil (c.g (s.p 0)) (tx 0 w) (tx 0 w)
  have he : Continuous e := continuous_const.bil (continuous_const.tx continuous_id)
    (continuous_const.tx continuous_id)
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : V 3) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) he.continuousOn
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  refine ⟨_, (hs.toWeak.sliced (s.here s.zero)).bil_pos (v := tx 0 w)
    rfl (norm_ne_zero_iff.mp (by simp [norm_tx, hw])), ?_⟩
  intro q hq w hw
  unfold energy
  rw [s.middle hq, s.linearize hq, zero_smul, zero_add]
  have hp := s.carry_frame (tx 0 w)
  dsimp only
  rw [hp.bil_eq hp (fun _ h =>
    (s.buffer.reg.of_le (by decide)).isMetricAt (s.here h)) pc_spanQ hq s.zero, s.P0]
  exact hmin (mem_sphere_zero_iff_norm.mpr hw)

lemma mod_energy [Lor.GeoCore] (hs : Strong d δ j C c) (hq : Probe a T q)
    {x w : ℝ → V 3} (hw : Slow atTop T w) (hx : Tiny atTop T x) :
    Moderate atTop T 1 (fun D z => s.energy (w D) (q D, z)) x := by
  have hm : ∀ᶠ D in atTop, s.F (q D, x D) ∈ cyl δ :=
    (s.mod_raw (slow_const 1) hq hx).1.mono fun _ h => Lor.Lives.pos_mem h
  have hg : Moderate atTop T 41 (fun _ => c.g) (fun D => s.F (q D, x D)) :=
    ⟨hm.mono fun _ h => (Mfd.isMetricAt_flat_iff.mp (s.buffer.reg.isMetricAt h)).contDiffAt,
      Moderate.jet_of_le (slow_const C) (hm.mono fun _ h => hs.bound _ h)⟩
  have h := (Moderate.const (k := 1) hq.slow).prodMk (.ident hx.slow)
  have hf := s.mod_F hq hx
  have hv := (h.chain (hf.mono (by decide)).fd).ap
    (.const ((slow_const (0 : ℝ)).prodMk hw))
  have hh := (h.chain (hf.mono (by decide))).chain (hg.mono (by decide))
  exact (hv.post dotProductB).ap ((hh.post mulVecB).ap hv)

lemma energy_smul (b : Strip) (w : V 3) (r : ℝ) :
    s.energy (r • w) b = r ^ 2 * s.energy w b := by
  unfold energy
  rw [show ((0 : ℝ), r • w) = r • ((0 : ℝ), w) by simp, map_smul]
  dsimp only
  rw [bil_smul_left, bil_smul_right, pow_two, mul_assoc]

lemma energy_pos [Lor.GeoAPI] [ConnectAPI] [ParallelAPI] (hs : Strong d δ j C c) :
    ∀ᶠ D in atTop, ∀ b ∈ thin a D, ∀ w, w ≠ 0 → 0 < s.energy w b := by
  apply uniform (.of_forall fun D => ⟨_, in_zero D s.collar.1⟩)
  intro b (hb : ThinSeq a b)
  apply uniform (.of_forall fun _ => exists_ne _)
  intro w hw
  let u D := ‖w D‖⁻¹ • w D
  have hu : ∀ᶠ D in atTop, ‖u D‖ = 1 := hw.mono fun D h => by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have h : Slow atTop (rate b) u := .of_bound (hu.mono fun _ hu => hu.le)
  have ht := hb.tiny.image (fun _ hx => s.mod_energy hs hb.ax h hx)
  obtain ⟨m, hm, he⟩ := s.axial_energy hs
  filter_upwards [hw, hu, hb.ax.mem, ht.tendsto.eventually (lt_mem_nhds (neg_neg_of_pos hm))]
    with D hw hu hq he'
  have hz : 0 < s.energy (u D) (b D) :=
    (neg_add_cancel m).symm.trans_lt ((add_lt_add_of_lt_of_le he' (he _ hq _ hu)).trans_eq
      (sub_add_cancel ..))
  rw [show w D = ‖w D‖ • u D from (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) _).symm,
    s.energy_smul]
  positivity

/-! ### All estimates combined -/

theorem ready [Lor.GeoAPI] [ConnectAPI] [ParallelAPI]
    (hs : Strong d δ j C c) : ∀ᶠ D in atTop, s.Ready D := by
  have hd : ∀ᶠ D in atTop, ∀ b ∈ thin a D, Function.Injective (fderiv ℝ s.F b) ∧
      0 < fderiv ℝ s.F b (1, 0) 0 :=
    uniform (.of_forall fun D => ⟨_, in_zero D s.collar.1⟩)
      fun b (hb : ThinSeq a b) => s.diff_good hb.ax hb.cluster
  have hm : ∀ᶠ D in atTop, ∀ w, (0, w) ∈ thin a D → s.F (0, w) = tx 0 (c.base + w) := by
    apply uniform (p := fun D w => (0, w) ∈ thin a D)
      (.of_forall fun D => ⟨_, in_zero D s.collar.1⟩)
    intro w hw
    have hb : ThinSeq a (fun D => (0, w D)) := hw
    exact hb.tiny.tendsto.eventually s.marked
  filter_upwards [s.raw_good, hm, hd, s.injective, s.growth, s.energy_pos hs] with
    D hr hm hd hi hg he
  exact ⟨hr, hm, hd, hi, hg, he⟩

end Spine
end

/-! ## Applying this to the red ray -/

open _root_.Filter Search World Merger
open scoped Assembly.Merger

/-- At sufficiently late chambers the observations and chart metric jets are
computable whenever the data are computable. Same setting as
`Search.provideRedGO` in `Embed`; add `chamber_buffer` and use it
with the actual strong candidate to produce a spine, hence
availability of the chart field. This completes the argument by
`chart` (consensus in the development). -/
public theorem provideFermiGO [EncodeTheory] [Lor.GeoAPI] [Lor.GeoConvergenceAPI]
    [Screen.API] [Lor.PathTheory] [Lor.LimitAPI]
    [SecondAPI] [SurfaceAPI] [Cau.CBG40] [ConnectAPI] [ParallelAPI] [CurvatureAPI]
    [Obs.FlatAJ] [Run] [FlatRun] [BaseStation] [BaseOK] [Stride] [IField] [EField]
    [IBase] [ITracks] [IFacts] [PDE.Ein.CauchyAPI] [RedGO] : FermiGO where
  success := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn IField.margin_pos
    filter_upwards [RedGO.success, cylinders ⟨hδ, hδ'⟩, chamber_buffer ⟨hδ, hδ'⟩]
      with n red cyl buf w hw hm hd M hM hP p a γ f scr hc hr hJ
    refine ⟨red w hw hm hd M hM hP p a γ f scr hc hr hJ, ?_⟩
    rw [← hd] at cyl
    obtain ⟨j, ht⟩ := Search.exists_threshold (hM.toRegular.of_le (by decide)) hJ
    obtain ⟨_, _, hi⟩ := cyl.exists_inner hδ hw hm hM hP hc hr ht
    obtain ⟨C, c, hC, hc, he, hv⟩ := hi.exists_strong cyl
    rw [← he] at buf
    obtain ⟨hb, K, hK, hs⟩ := buf
    intro ed x v L hf htail
    refine chart hM ht hδ hC (eff_advise δ) (eff_advise j) (eff_advise C)
      (eff_advise K) hc hs hb.reg ?_ ed hf htail
    intro ζ hζ
    obtain ⟨a, ⟨s⟩⟩ := exists_spine hc.toWeak hb hδ hζ
      ((inv_pos.mpr (zero_lt_one.trans hC)).trans_le hc.Lb) hK hs hv
    refine ⟨a, s.collar.1, ?_⟩
    filter_upwards [eventually_ge_atTop 0, s.ready hc] with D hD h
    exact ⟨_, h.witness hD⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.Fermi.provideFermiGO

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
