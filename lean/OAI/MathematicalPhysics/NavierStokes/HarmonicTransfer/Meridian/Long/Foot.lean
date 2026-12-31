module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Saddle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
public import OAI.Analysis.AsymptoticField.StandardScale.FlowBounds
import OAI.Analysis.AsymptoticField.StandardScale.Basic
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.MVT

/-!
# Step of the model within a branch

Take the saddle flow up to time log(base), in diagonal coordinates,
starting from world coordinates `x`. Besides derivative control
we also keep the bounded one-step change of the escape weight, which
will guarantee clearance for the logarithmic winding.

Also general tools for running a bounded-duration incompressible,
antipodally symmetric flow; used again for perturbations.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

set_option autoImplicit false

variable [Scale]
open Disk (Fat)

/-! ## Bounded-time flows -/

section
variable {L : 𝓡}

/-- Mean-value estimate for a globally regular map. -/
lemma regular_lip {f : Plane → Plane} (hf : Regular f)
    (hd : ∀ z d, cmag (fderiv 𝓡 f z d) ≤ L * cmag d) (x y) :
    cmag (f x - f y) ≤ L * cmag (x - y) :=
  cmag_line_le hf.ni (fun _ _ => (hf.regAt univ_mem).diff) (fun _ _ => hd _)
    convex_univ trivial trivial

lemma lower_lip {f : Plane → Plane} {x} (ha : jac f x = 1)
    (hu : ∀ v, cmag (fderiv 𝓡 f x v) ≤ L * cmag v) (d) :
    cmag d ≤ 4 * L * cmag (fderiv 𝓡 f x d) := by
  set A := fderiv 𝓡 f x
  have h z (hz : cmag z = 1) : rad (A d) * rad (A z) ≤ 4 * L * cmag (A d) := by
    refine (mul_le_mul (rad_le_cmag _) ((rad_le_cmag _).trans
      (mul_le_mul_of_nonneg_left (hu z) zero_le_two)) (rad_nonneg _)
      (mul_nonneg zero_le_two (cmag_nonneg _))).trans_eq ?_
    rw [hz]; ring
  have e := jac_split f x d
  rw [ha, one_smul] at e
  nth_rw 1 [e]
  rw [cmag_plane]
  exact max_le ((abs_wedge_le ..).trans (h _ (by simp [cmag_plane])))
    ((abs_wedge_le ..).trans (by rw [mul_comm]; exact h _ (by simp [cmag_plane])))

/-- An odd divergence-free field on an ordinary-duration interval,
with an ordinary bound on its spatial derivative; with its global flow. -/
structure Wind (v : 𝓡 → Plane → Plane) (T L : 𝓡) : Prop extends CFlowOn v (Icc 0 T) univ where
  field_reg : RegularOn (Function.uncurry v) (Icc 0 T ×ˢ univ)
  duration : Fat T
  cost : Fat L
  speed {t} : t ∈ Icc 0 T → ∀ x d, cmag (fderiv 𝓡 (v t) x d) ≤ L * cmag d
  odd_field {t} : t ∈ Icc 0 T → Function.Odd (v t)
  div {t} : t ∈ Icc 0 T → ∀ x, div2 (v t) x = 0

namespace Wind
variable {T a b : 𝓡} {v : 𝓡 → Plane → Plane}

lemma length (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : |b - a| ≤ T :=
  abs_sub_le_of_nonneg_of_le hb.1 hb.2 ha.1 ha.2

private lemma slice (hr : RegularOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (ha : a ∈ Icc 0 T) :
    Regular (v a) :=
  hr.comp (f := fun x => (a, x)) (by fun_prop) (fun _ _ => ⟨ha, trivial⟩)

private lemma cheap {x y : Plane} (h : cmag x ≤ L * cmag y) (hl : Limited L) (hy : Limited y) :
    Limited x := by ptrop [h, hl, hy]

lemma make
    (hr : RegularOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (ht : Fat T) (hl : Fat L)
    (hs : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x d, cmag (fderiv 𝓡 (v t) x d) ≤ L * cmag d)
    (ho : ∀ ⦃t⦄, t ∈ Icc 0 T → Function.Odd (v t))
    (hd : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, div2 (v t) x = 0) :
    Wind v T L := by
  refine ⟨cflowOn_log ordConnected_Icc
    (fun _ h _ k => by ptrop [length h k, ht.limited]) hr
    (fun _ h x d => cheap (hs h x d) hl.limited)
    ⟨L, 0, hl.limited, hl.pos.le, le_rfl, ?_⟩, hr, ht, hl, @hs, @ho, @hd⟩
  intro t h x
  simpa [(ho h).map_zero] using regular_lip (slice hr h) (hs h) x 0

variable (w : Wind v T L)
include w

lemma motion (ha : a ∈ Icc 0 T) :
    RegularOn (Function.uncurry (cflow v a)) (Icc 0 T ×ˢ univ) :=
  w.reg.comp (f := fun q => (a, q)) (by fun_prop) (fun _ h => ⟨ha, h⟩)

lemma end_regular (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    Regular (cflow v a b) := slice (w.motion ha) hb

lemma between (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : uIcc a b ⊆ Icc 0 T :=
  w.ord.uIcc_subset ha hb

lemma path (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x) :
    CTraj v (fun t => cflow v a t x) (uIcc a b) :=
  (w.good ha hb trivial).traj

lemma match_end (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {y x}
    (hy : CTraj v y (uIcc a b)) (hi : y a = x) :
    cflow v a b x = y b :=
  ((w.good ha hb trivial).eq hy hi right_mem_uIcc).symm

lemma inverse (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x) :
    cflow v b a (cflow v a b x) = x :=
  (w.toCFlowOn.comp ha hb ha trivial).trans cflow_self

lemma tangent (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x d) :
    CTraj (fun t => ⇑(fderiv 𝓡 (v t) (cflow v a t x)))
      (fun t => fderiv 𝓡 (cflow v a t) x d) (uIcc a b) := by
  have chart := RegOn.chart w.field_reg (w.motion ha) isOpen_univ
    (fun _ _ => (w.toCFlowOn.traj ha trivial).deriv)
  exact (chart.jacobian ordConnected_Icc (mem_univ x) d).mono (w.between ha hb)

omit w in
lemma tangent_self (v : 𝓡 → Plane → Plane) (a x d) :
    fderiv 𝓡 (cflow v a a) x d = d := by
  rw [show cflow v a a = id from funext fun _ => cflow_self, fderiv_id]
  rfl

lemma tangent_bound (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x d) :
    cmag (fderiv 𝓡 (cflow v a b) x d) ≤ cexp (T * L) * cmag d := by
  have h := w.tangent ha hb x d
  have e := gronwall_cmag_length h.ni h.deriv (length ha hb) w.cost.pos.le (B := 0) le_rfl
    (w.duration.limited.mul w.cost.limited).exp_ok
    (fun _ ht => (w.speed (w.between ha hb ht) _ _).trans (add_zero _).ge)
  rwa [tangent_self, mul_zero, add_zero] at e

lemma tangent_shift (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x d) :
    ∃ t ∈ Icc 0 T,
      cmag (fderiv 𝓡 (cflow v a b) x d - d) ≤
      |b - a| * cmag (fderiv 𝓡 (v t) (cflow v a t x) (fderiv 𝓡 (cflow v a t) x d)) := by
  have h := w.tangent ha hb x d
  obtain ⟨t, ht, e⟩ := NearlyInternalOn.exists_cmag_sub_le h.ni h.deriv
  exact ⟨t, w.between ha hb ht, by simpa only [tangent_self] using e⟩

lemma scalar_shift (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {f : Plane → 𝓡} (hf : Regular f) (x) :
    ∃ t ∈ Icc 0 T,
      |f (cflow v a b x) - f x| ≤
      |b - a| * |fderiv 𝓡 f (cflow v a t x) (v t (cflow v a t x))| := by
  have h := w.path ha hb x
  obtain ⟨t, ht, e⟩ := NearlyInternalOn.exists_cmag_sub_le (hf.ni.comp h.ni (mapsTo_univ ..))
    (f' := fun t => fderiv 𝓡 f (cflow v a t x) (v t (cflow v a t x))) (fun t ht =>
      (hf.regAt univ_mem).diff.hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht))
  refine ⟨t, w.between ha hb ht, ?_⟩
  simpa [cmag_real, cflow_self] using e

lemma spatial (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {x}
    (s : VScale) {R : 𝓡}
    (hj : ∀ t ∈ Icc 0 T, VJetOffset s (s.ball R) (v t) (cflow v a t x) R) :
    VJetOffset s (s.ball R) (cflow v a b) x R := by
  have h := w.toCFlowOn.spatial_vjet (x := x) ha hb
    (by ptrop [length ha hb, w.duration.limited]) w.field_reg
    (fun _ ht d => cheap (w.speed (w.between ha hb ht) _ d) w.cost.limited)
    (fun _ ht => (hj _ (w.between ha hb ht)).map)
  exact CJetMap.vOffset h

lemma fixed (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {x} (hx : ∀ t ∈ uIcc a b, v t x = 0) :
    cflow v a b x = x :=
  w.match_end ha hb (y := fun _ => x) ⟨.const _, fun t ht => by
    rw [hx t ht]
    exact (hasDerivAt_const ..).hasDerivWithinAt⟩ rfl

lemma odd (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x) :
    cflow v a b (-x) = - cflow v a b x :=
  w.match_end ha hb (y := fun t => - cflow v a t x) ⟨(w.path ha hb x).ni.neg, fun t ht => by
    rw [w.odd_field (w.between ha hb ht) _]
    exact ((w.path ha hb x).deriv t ht).neg⟩ (by rw [cflow_self])

lemma translate (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {d}
    (h : ∀ t ∈ Icc 0 T, ∀ x, v t (x + d) = v t x) (x) :
    cflow v a b (x + d) = cflow v a b x + d :=
  w.match_end ha hb (y := fun t => cflow v a t x + d)
    ⟨(w.path ha hb x).ni.add (.const _), fun t ht => by
      rw [h t (w.between ha hb ht)]
      exact ((w.path ha hb x).deriv t ht).add_const _⟩ (by rw [cflow_self])

lemma area (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x) :
    jac (cflow v a b) x = 1 := by
  have A := w.tangent ha hb x (1, 0)
  have B := w.tangent ha hb x (0, 1)
  have hn : NearlyInternalOn (fun t => jac (cflow v a t) x) (uIcc a b) :=
    (A.ni.fst.mul B.ni.snd).sub (A.ni.snd.mul B.ni.fst)
  have de t (ht : t ∈ uIoo a b) : HasDerivAt (fun s => jac (cflow v a s) x) 0 t := by
    have h := uIoo_subset_uIcc_self ht
    have hm := Icc_mem_nhds ht.1 ht.2
    have e := hasDerivAt_wedge ((A.deriv t h).hasDerivAt hm) ((B.deriv t h).hasDerivAt hm)
    rw [← div2_wedge, w.div (w.between ha hb h), zero_mul] at e
    exact e
  have start : jac (cflow v a a) x = 1 := by simp [jac, Wind.tangent_self, wedge]
  simpa [start, sub_eq_zero] using hn.norm_sub_le (f' := fun _ => 0) de (A := 0) (by simp)

lemma tangent_like (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x d) :
    Like (cmag (fderiv 𝓡 (cflow v a b) x d)) (cmag d) := by
  have l := (w.duration.limited.mul w.cost.limited).cexp
  have u := w.tangent_bound ha hb x
  exact ⟨by ptrop [l, u d], by ptrop [l, lower_lip (w.area ha hb x) u d]⟩

end Wind
end

/-!
## The diagonal frame

Use coordinates where the interpolating cat generator is just swap
(after rescaling time). This leaves uniform room for the entire
positive quadrant to point forward in the physical horizontal axis.
-/

section
def cm (z : Plane) : Plane →L[𝓡] Plane where
  toFun := cmul z
  map_add' := cmul_add_right z
  map_smul' := fun _ _ => cmul_smul_right ..
  cont := by unfold cmul; fun_prop

def halfDiag : 𝓡 := (csqrt 2)⁻¹
def cornerX := halfDiag • (eu - ev)
/-- From diagonal to physical coordinates. -/
def world := cm cornerX
/-- To the diagonal frame. -/
def diag := cm (mirror cornerX)

lemma halfDiag_pos : 0 < halfDiag := inv_pos.mpr (csqrt_pos.mpr zero_lt_two)

lemma halfDiag_sq : halfDiag ^ 2 = 1 / 2 := by
  rw [halfDiag, inv_pow, sq_csqrt zero_le_two, one_div]

variable (x y : Plane)

lemma world_eq : world x = cmul cornerX x := rfl
lemma diag_eq : diag x = cmul (mirror cornerX) x := rfl

@[simp] lemma rsq_cornerX : rsq cornerX = 1 := by
  rw [cornerX, rsq_smul, halfDiag_sq, ← uv_sq]
  norm_num

@[simp] lemma rsq_world : rsq (world x) = rsq x := by simp [world_eq]
@[simp] lemma rsq_diag : rsq (diag x) = rsq x := by simp [diag_eq]

@[simp] lemma rad_world : rad (world x) = rad x := by simp [rad]
@[simp] lemma rad_diag : rad (diag x) = rad x := by simp [rad]

@[simp] lemma wedge_world : wedge (world x) (world y) = wedge x y := by
  simp [world_eq, wedge_cmul]

@[simp] lemma wedge_diag : wedge (diag x) (diag y) = wedge x y := by
  simp [diag_eq, wedge_cmul]

@[simp] lemma jac_world : jac world x = 1 := by simp [jac]; simp [wedge]

@[simp] lemma world_diag : world (diag x) = x := by
  rw [world_eq, diag_eq, ← cmul_assoc, cmul_mirror, rsq_cornerX, one_cmul]

@[simp] lemma diag_world : diag (world x) = x := by
  rw [diag_eq, world_eq, ← cmul_assoc, cmul_comm (mirror _), cmul_mirror, rsq_cornerX, one_cmul]

lemma diag_uv :
    diag x = (halfDiag * (u x - v x), halfDiag * (u x + v x)) := by
  rw [diag_eq, u_eq_dot, v_eq_wedge]
  ext <;> simp [cornerX, cmul, mirror, ev, perp, dot, wedge] <;> ring

lemma world_cmag : cmag (world x) ≤ 2 * cmag x :=
  (cmag_le_rad _).trans ((rad_world x).le.trans (rad_le_cmag _))

lemma diag_cmag : cmag (diag x) ≤ 2 * cmag x :=
  (cmag_le_rad _).trans ((rad_diag x).le.trans (rad_le_cmag _))

private lemma frame_jet (w : VScale) (r x)
    {A : Plane →L[𝓡] Plane} (h : ∀ y, rad (A y) = rad y) :
    VJetOffset w (w.ball r) A x r :=
  CJetMap.vOffset (PositiveOrderJetBound.of_clm A (w.czero _) (fun y hy =>
    (w.of_arch (by ptrop [h y])).trans hy))

lemma diag_av : AvReg diag := by
  change AvReg (cmul _)
  have h : Limited (mirror cornerX) := by ptrop [rsq_cornerX]
  fun_prop

/-- Differential in the fixed frame. -/
def jacD (F : Plane → Plane) (x) :=
  diag.comp ((fderiv 𝓡 F x).comp world)

variable {x} {F G : Plane → Plane}

lemma jacD_apply : jacD F x y = diag (fderiv 𝓡 F x (world y)) := rfl

lemma jacD_world : world (jacD F x y) = fderiv 𝓡 F x (world y) := world_diag _

lemma jacD_diag : jacD F x (diag y) = diag (fderiv 𝓡 F x y) := by rw [jacD_apply, world_diag]

lemma jacD_comp (hg : DifferentiableAt 𝓡 G (F x)) (hf : DifferentiableAt 𝓡 F x) (y) :
    jacD (G ∘ F) x y = jacD G (F x) (jacD F x y) := by
  rw [jacD_apply, fderiv_comp _ hg hf, jacD_apply, jacD_world]
  rfl

lemma wedge_jacD (y z) : wedge (jacD F x y) (jacD F x z) = jac F x * wedge y z := by
  rw [jacD_apply, jacD_apply, wedge_diag, wedge_fderiv, wedge_world]

lemma det_jacD : wedge (jacD F x (1, 0)) (jacD F x (0, 1)) = jac F x := by
  rw [wedge_jacD]; simp [wedge]

lemma jacD_chart {p q : Plane} {H : Plane → Plane} (hd : DifferentiableAt 𝓡 H (diag (x - p)))
    (he : F =ᶠ[𝓝 x] fun y => q + world (H (diag (y - p)))) :
    jacD F x = fderiv 𝓡 H (diag (x - p)) := by
  have h₀ := diag.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  have h₁ := hd.hasFDerivAt.comp x h₀
  have h := ((world.hasFDerivAt.comp x h₁).const_add q).congr_of_eventuallyEq he
  apply ContinuousLinearMap.ext
  intro y
  rw [jacD_apply, h.fderiv]
  simp

lemma cornerX_bounds :
    cornerX.1 ∈ Icc (3 / 5) (9 / 10) ∧ -cornerX.2 ∈ Icc (3 / 5) (9 / 10) := by
  have ht : tilt ≤ 1 / 10 := by linear_combination tilt_eq / 10 + sq_nonneg tilt / 10
  let b := csqrt (1 + tilt ^ 2)
  let a := halfDiag / b
  have hb : 0 < b := csqrt_pos.mpr (by positivity)
  have eb : b ^ 2 = 1 + tilt ^ 2 := sq_csqrt (by positivity)
  have h₁ : 2 / 3 ≤ a := by
    apply (le_div_iff₀ hb).mpr
    apply le_of_sq_le_sq _ halfDiag_pos.le
    rw [mul_pow, eb, halfDiag_sq]
    linear_combination 4 / 9 * pow_le_pow_left₀ tilt_pos.le ht 2
  have h₂ : a ≤ 3 / 4 := by
    apply (div_le_iff₀ hb).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, eb, halfDiag_sq]
    linear_combination 9 / 16 * sq_nonneg tilt
  have ha : 0 ≤ a := (by norm_num : (0 : 𝓡) ≤ 2 / 3).trans h₁
  have e : cornerX.1 = a * (1 + tilt) ∧ -cornerX.2 = a * (1 - tilt) := by
    simp [cornerX, ev, eu, perp, a, b]
    constructor <;> ring
  have step {s : 𝓡} (hl : 9 / 10 ≤ s) (hr : s ≤ 11 / 10) : a * s ∈ Icc (3 / 5) (9 / 10) :=
    ⟨by linear_combination a * hl + 9 / 10 * h₁,
     by linear_combination a * hr + 11 / 10 * h₂⟩
  rw [e.1, e.2]
  exact ⟨step (by linear_combination tilt_pos.le) (by linear_combination ht),
    step (by linear_combination ht) (by linear_combination tilt_pos.le)⟩

lemma forward (h₁ : 0 ≤ x.1) (h₂ : 0 ≤ x.2) : (3 / 5) * (x.1 + x.2) ≤ (world x).1 := by
  obtain ⟨⟨a, _⟩, b, _⟩ := cornerX_bounds
  rw [world_eq]; unfold cmul
  linear_combination x.1 * a + x.2 * b

lemma slope_le (h₁ : 0 ≤ x.1) (h₂ : 0 ≤ x.2) :
    |(world x).2| ≤ (3 / 2) * (world x).1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := cornerX_bounds
  have h : (9 / 10) * (x.1 + x.2) ≤ (3 / 2) * (world x).1 := by
    linear_combination 3 / 2 * forward h₁ h₂
  refine le_trans ?_ h
  rw [abs_le, world_eq]
  unfold cmul
  exact ⟨by linear_combination x.1 * d + x.2 * a + 3 / 2 * h₂,
    by linear_combination x.1 * c + x.2 * b + 3 / 2 * h₁⟩

lemma diag_inside {s} (hs : |s| ≤ 1 / 10) :
    1 / 2 ≤ (diag (1, s)).1 ∧ 1 / 2 ≤ (diag (1, s)).2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := cornerX_bounds
  have ha : 0 ≤ cornerX.1 := by linear_combination a
  have hc : 0 ≤ -cornerX.2 := by linear_combination c
  obtain ⟨l, r⟩ := abs_le.mp hs
  rw [diag_eq]; unfold cmul mirror
  exact ⟨by linear_combination a + d / 10 + (-cornerX.2) * r,
    by linear_combination c + b / 10 + cornerX.1 * l⟩

end

/-! ### Tour: cat evolution for one step -/

section
/-- Duration of the branch flow for one step. -/
def duration := clog base

lemma duration_pos : 0 < duration := log_base_pos

lemma duration_limited : Limited duration := limited_real.mpr log_base_lim

lemma duration_unit : Fat duration :=
  ⟨duration_pos, log_base_lim, by unfold duration; ptrop [log_base_lb]⟩

def stint := Icc 0 duration
lemma stint_l : 0 ∈ stint := left_mem_Icc.mpr duration_pos.le
lemma stint_r : duration ∈ stint := right_mem_Icc.mpr duration_pos.le

lemma stint_u : uIcc 0 duration = stint := uIcc_of_le duration_pos.le

lemma stint_limited {a} (ha : a ∈ stint) : Limited a := by
  ptrop [ha.1, ha.2, duration_limited]

def tour (x : Plane) (t) := diag (cat (t / duration) x)

variable (x : Plane) {t : 𝓡}

lemma tour_zero : tour x 0 = diag x := by simp [tour]

lemma tour_duration : tour x duration = diag (cat 1 x) := by simp [tour, duration_pos.ne']

lemma tour_formula :
    tour x t =
      (halfDiag * (cexp t * u x - (cexp t)⁻¹ * v x),
       halfDiag * (cexp t * u x + (cexp t)⁻¹ * v x)) := by
  rw [tour, diag_uv, u_cat, v_cat, advance]
  rw [show clog base = duration from rfl, mul_div_cancel₀ _ duration_pos.ne']

lemma tour_ni : NearlyInternalOn (tour x) stint := by
  have g : NearlyInternalOn (fun t => t / duration) stint :=
    .div .id (.const _) fun _ _ => duration_pos.ne'
  exact (ni_cat g (fun _ ht => by ptrop [stint_limited ht, duration_unit.unit]) (.const x)).clm diag

lemma tour_deriv (ht : Limited t) : HasDerivAt (tour x) (tour x t).swap t := by
  have hp := cexp_pos ht.exp_ok ht.neg.exp_ok
  have h := hasDerivAt_cexp ht.exp_ok
  have h₁ := h.mul_const (u x)
  have h₂ := (h.inv hp.ne').mul_const (v x)
  rw [show -cexp t / cexp t ^ 2 = -(cexp t)⁻¹ by field_simp, neg_mul] at h₂
  have e := ((h₁.sub h₂).const_mul halfDiag).prodMk ((h₁.add h₂).const_mul halfDiag)
  rw [sub_neg_eq_add] at e
  rw [funext (fun t => tour_formula x (t := t))]
  exact e

lemma tour_lower (ht : t ∈ stint) :
    rad x ≤ 102 * rad (tour x t) := by
  rw [tour, rad_diag]
  set s := t / duration
  have hp : 0 ≤ s := div_nonneg ht.1 duration_pos.le
  have hs : s ≤ 1 := (div_le_one duration_pos).mpr ht.2
  have h : s ≼ₐ clogN := by ptrop [hp, hs]
  have he := rad_cat (t := -s) (cat s x) (by ptrop [h])
  rw [cat_neg_cat _ h, abs_neg, abs_of_nonneg hp] at he
  have hub := advance_mono (by ptrop) hs
  rw [advance_one] at hub
  exact he.trans (mul_le_mul_of_nonneg_right (hub.trans base_ub.le) (rad_nonneg _))

end

/-! ## Cooperativity

Use the product of the two coordinates of a variation. Its derivative
is a positive diagonal quadratic form: determinant preservation knocks
out the cross term. Thus a column goes immediately into a definite
quadrant. This also gives a quantitative estimate: over ordinary time,
both endpoint coordinates are at least the coupling strength, up to an
ordinary constant.
-/

/-- Points into the positive quadrant with room on scale `g`. -/
structure Bright (y : Plane) (g : 𝓡) : Prop where
  x_pos : 0 < y.1
  y_pos : 0 < y.2
  x_lower : g ≼ₐ y.1
  y_lower : g ≼ₐ y.2

private def beam (x y : Plane) := y.1 * x.2 + x.1 * y.2

private lemma beam_lower (i : Corner) (x v) :
    i.gain x * (1 / 8) * rsq v ≤ beam v (fderiv 𝓡 i.vel x v) := by
  have e := i.div_vel x
  unfold div2 at e
  have h := i.cooperative x
  rw [beam, plane_apply]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, rsq]
  linear_combination v.1 ^ 2 * h.left + v.2 ^ 2 * h.right -
    v.1 * v.2 * e

private lemma product_test {y y' : 𝓡 → Plane} {g}
    (n : NearlyInternalOn y stint)
    (d : ∀ t ∈ stint, HasDerivWithinAt y (y' t) stint t)
    (h : y 0 = (1, 0) ∨ y 0 = (0, 1))
    (c : ∀ t ∈ stint, Like (cmag (y t)) 1)
    (p : 0 < g)
    (u : ∀ t ∈ stint, 0 ≤ beam (y t) (y' t) ∧ g ≼ₐ beam (y t) (y' t)) :
    Bright (y duration) g := by
  let f t := (y t).1 * (y t).2
  have z : f 0 = 0 ∧ 0 < (y 0).1 + (y 0).2 := by rcases h with h | h <;> simp [f, h]
  have nf : NearlyInternalOn f stint := n.fst.mul n.snd
  have df t (ht : t ∈ stint) : HasDerivWithinAt f (beam (y t) (y' t)) stint t :=
    ((ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivWithinAt t (d t ht)).mul
      ((ContinuousLinearMap.snd 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivWithinAt t (d t ht))
  have key t (ht : t ∈ stint) : 0 ≤ f t ∧ g * t ≼ₐ f t := by
    have sub := Icc_subset_Icc le_rfl ht.2 (a₁ := (0 : 𝓡))
    obtain ⟨s, hs, e⟩ := (nf.mono sub).mvtWithin_Icc ht.1 fun s hs => (df s (sub hs)).mono sub
    obtain ⟨a, b⟩ := u s (sub hs)
    rw [z.1, sub_zero, sub_zero] at e
    rw [e]
    exact ⟨mul_nonneg a ht.1, by ptrop [b]⟩
  -- Cannot leave the nonnegative quadrant: at a zero of the sum,
  -- nonnegative product would force y = 0.
  have pos : 0 < (y duration).1 + (y duration).2 := by
    by_contra! le
    rw [← stint_u] at n
    obtain ⟨t, ht, e⟩ := (n.fst.add n.snd).ivt (mem_uIcc_of_ge le z.2.le)
    rw [stint_u] at ht
    have pr := (key t ht).1
    have ne : 0 < rsq (y t) := by ptrop [(c t ht).2]
    unfold f at pr; unfold rsq at ne
    apply lt_irrefl (0 : 𝓡)
    linear_combination ne + 2 * pr + ((y t).1 + (y t).2) * e
  obtain ⟨a, b⟩ := key duration stint_r
  have e : 0 < f duration := by ptrop [p, a, b, duration_pos]
  unfold f at e b
  obtain ⟨x, y⟩ := (mul_pos_iff.mp e).resolve_right fun h => (add_neg h.1 h.2).not_ge pos.le
  refine ⟨x, y, ?_, ?_⟩ <;> ptrop [b, duration_unit.unit, (c _ stint_r).1]

/-! ## The branch step -/

/-- Single-step derivative estimate in diagonal coordinates:
positive, near the identity on long-wait regions but with off-diagonal
coupling even there, and with controlled expansion. -/
structure Sunlit (A : Plane →L[𝓡] Plane) (w κ : 𝓡) : Prop where
  bright (d) : d = (1, 0) ∨ d = (0, 1) → Bright (A d) w⁻¹
  shift (v) : cmag (A v - v) ≼ₐ w⁻¹ * cmag v
  upper (v) : cmag (A v) ≤ advance κ * cmag v

/-- Positive-order jets at unit polylogarithmic scale. -/
abbrev PolyJet (F : Plane → Plane) (x : Plane) :=
  VJetOffset .poly (VScale.poly.ball 1) F x 1

lemma rate_fat : Fat rate := by
  unfold rate
  exact ⟨by norm_num, by ptrop, by ptrop⟩

lemma rate_factor : Disk.Fat (advance rate) :=
  Disk.fat_exp (duration_limited.mul rate_fat.limited)

lemma wait_like {u w : 𝓡} (hu : 1 ≤ u) (hw : 1 ≤ w) (h : Limited (u - w)) :
    Like u w := ⟨by ptrop [h, hw], by ptrop [h, hu]⟩

namespace Corner
variable (i : Corner)

def Field (_ : 𝓡) := i.vel

/-- Saddle step (in world coordinates). -/
def foot (x) := world (cflow i.Field 0 duration (diag x))

def back (x) := world (cflow i.Field duration 0 (diag x))

variable {a b : 𝓡} {x : Plane}

lemma wind : Wind i.Field duration rate :=
  Wind.make
    (i.regular_vel.comp (f := Prod.snd) (by fun_prop) (mapsTo_univ ..))
    duration_unit rate_fat (fun _ _ => i.bound)
    (fun _ _ => i.vel_neg) (fun _ _ => i.div_vel)

lemma zero (ha : a ∈ stint) (hb : b ∈ stint) : cflow i.Field a b 0 = 0 :=
  i.wind.fixed ha hb fun _ _ => i.vel_zero

lemma wait_change (ha : a ∈ stint) (hb : b ∈ stint) (x) :
    Limited (i.wait (cflow i.Field a b x) - i.wait x) := by
  obtain ⟨t, _, h⟩ := i.wind.scalar_shift ha hb i.regular_wait x
  set y := cflow i.Field a t x
  have hd : Limited (fderiv 𝓡 i.wait y (i.Field t y)) := i.wait_der y
  ptrop [h, hd, stint_limited ha, stint_limited hb]

lemma gain_comparable (ha : a ∈ stint) (hb : b ∈ stint) (x) :
    Like (i.gain (cflow i.Field a b x)) (i.gain x) := by
  obtain ⟨h, k⟩ := wait_like (i.one_wait _) (i.one_wait _) (i.wait_change ha hb x)
  unfold wait at h k
  exact ⟨by ptrop [k, (i.gain_mem x).1], by ptrop [h, (i.gain_mem (cflow i.Field a b x)).1]⟩

lemma flow_rad (ha : a ∈ stint) (hb : b ∈ stint) (x) :
    rad (cflow i.Field a b x) ≤ (2 * advance rate) * rad x := by
  have hl := regular_lip (i.wind.end_regular ha hb) (i.wind.tangent_bound ha hb) x 0
  rw [i.zero ha hb, sub_zero, sub_zero] at hl
  rw [mul_assoc]
  exact (rad_le_cmag _).trans (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (cmag_le_rad _) rate_factor.pos.le)) zero_le_two)

lemma flow_like (ha : a ∈ stint) (hb : b ∈ stint) (x) :
    Like (rad (cflow i.Field a b x)) (rad x) := by
  have hl := i.flow_rad hb ha (cflow i.Field a b x)
  rw [i.wind.inverse ha hb] at hl
  exact ⟨by ptrop [i.flow_rad ha hb x, rate_factor.limited],
         by ptrop [hl, rate_factor.limited]⟩

lemma foot_regular : Regular i.foot :=
  ((i.wind.end_regular stint_l stint_r).comp (f := diag) (by fun_prop) (mapsTo_univ ..)).clm world

lemma back_regular : Regular i.back :=
  ((i.wind.end_regular stint_r stint_l).comp (f := diag) (by fun_prop) (mapsTo_univ ..)).clm world

lemma back_foot (x) : i.back (i.foot x) = x := by
  rw [back, foot, diag_world, i.wind.inverse stint_l stint_r, world_diag]

lemma foot_back (x) : i.foot (i.back x) = x := by
  rw [foot, back, diag_world, i.wind.inverse stint_r stint_l, world_diag]

lemma foot_neg (x) : i.foot (-x) = -i.foot x := by
  rw [foot, map_neg, i.wind.odd stint_l stint_r, map_neg]; rfl

lemma foot_outer (hx : 102 * radius < rad x) : i.foot x = cat 1 x := by
  have h : CTraj i.Field (tour x) stint := by
    refine ⟨tour_ni _, fun t ht => ?_⟩
    have hr := tour_lower x ht
    have e : i.Field t (tour x t) = _ := i.vel_outer (by linear_combination hx / 102 + hr / 102)
    rw [e]
    exact (tour_deriv x (stint_limited ht)).hasDerivWithinAt
  rw [foot, i.wind.match_end stint_l stint_r (stint_u.symm ▸ h) (tour_zero x),
    tour_duration, world_diag]

private lemma sun (x) :
    Sunlit (fderiv 𝓡 (cflow i.Field 0 duration) x) (i.wait x) rate := by
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · rw [wait, inv_inv]
    intro d hd
    have traff := i.wind.tangent stint_l stint_r x d
    rw [stint_u] at traff
    let v t := fderiv 𝓡 (cflow i.Field 0 t) x d
    have size t (ht : t ∈ stint) : Like (cmag (v t)) 1 := by
      have h := i.wind.tangent_like stint_l ht x d
      rwa [show cmag d = 1 by rcases hd with rfl | rfl <;> simp [cmag_plane]] at h
    refine product_test traff.ni traff.deriv (by rw [Wind.tangent_self]; exact hd)
      size (i.gain_mem x).1 fun t ht => ?_
    let y := cflow i.Field 0 t x
    change 0 ≤ beam (v t) (fderiv 𝓡 i.vel y (v t)) ∧ i.gain x ≼ₐ beam (v t) (fderiv 𝓡 i.vel y (v t))
    have h : i.gain x ≼ₐ i.gain y := (i.gain_comparable stint_l ht x).2
    constructor <;> ptrop [beam_lower i y (v t), (i.gain_mem y).1, h, (size t ht).2]
  · obtain ⟨t, ht, he⟩ := i.wind.tangent_shift stint_l stint_r x v
    have h := (i.gain_comparable stint_l ht x).1
    set y := cflow i.Field 0 t x
    set u := fderiv 𝓡 (cflow i.Field 0 t) x v
    have hu : cmag u ≼ₐ cmag v :=
      (i.wind.tangent_like stint_l ht x v).1
    have hd : cmag (fderiv 𝓡 (i.Field t) y u) ≼ₐ i.gain y * cmag u := i.vel_der y u
    rw [wait, inv_inv]
    ptrop [hu, he, h, hd, duration_limited]
  · exact i.wind.tangent_bound stint_l stint_r x v

lemma wait_diag (x) : i.wait (diag x) = i.wait x := by simp [wait, gain, size]

lemma foot_wait_change (x) : Limited (i.wait (i.foot x) - i.wait x) := by
  rw [← i.wait_diag (i.foot x), foot, diag_world, ← i.wait_diag x]
  exact i.wait_change stint_l stint_r _

lemma foot_like (x) : Like (rad (i.foot x)) (rad x) := by
  simpa [foot] using i.flow_like stint_l stint_r (diag x)

/-! Step estimates as viewed in a branch chart:
locally F is the step up to translations. -/

variable {F : Plane → Plane} {c d : Plane}

lemma chart (he : F =ᶠ[𝓝 x] fun y => d + i.foot (y - c)) :
    Sunlit (jacD F x) (i.wait (x - c)) rate ∧ jac F x = 1 := by
  have hd := ((i.wind.end_regular stint_l stint_r).regAt (x := diag (x - c)) univ_mem).diff
  rw [← det_jacD, jacD_chart hd he]
  exact ⟨i.wait_diag (x - c) ▸ i.sun _, i.wind.area stint_l stint_r _⟩

lemma chart_jet {s} (w : VScale) (hx : w.le s (size (x - c)))
    (he : F =ᶠ[𝓝 x] fun y => d + i.foot (y - c)) :
    VJetOffset w (w.ball s) F x s := by
  have h₁ : VJetOffset w (w.ball s) (fun y => y - c) x s :=
    (VJetOffset.id Subset.rfl).sub (.const _)
  have h₂ := (frame_jet w _ _ rad_diag).comp h₁.map
  have h₃ : VJetOffset w (w.ball s) (cflow i.Field 0 duration) (diag (x - c)) s := by
    apply i.wind.spatial stint_l stint_r
    intro t ht
    have hl := (i.flow_like stint_l ht (diag (x - c))).2
    rw [rad_diag] at hl
    set z := cflow i.Field 0 t (diag (x - c))
    exact i.vel_scaled (hx.trans (w.of_arch (by
      change max mesh (rad _) ≼ₐ size z
      ptrop [hl, mesh_pos, mesh_size z, rad_size z])))
  have h₄ := (frame_jet w _ _ rad_world).comp (h₃.comp (f := fun y => diag (y - c)) h₂.map).map
  exact ((VJetOffset.const d).add h₄).congr he

lemma chart_poly (he : F =ᶠ[𝓝 x] fun y => d + i.foot (y - c)) : PolyJet F x :=
  i.chart_jet .poly (by ptrop [mesh_pos, mesh_poly, mesh_size (x - c)]) he

lemma chart_arch (he : F =ᶠ[𝓝 x] fun y => d + i.foot (y - c)) (hx : 1 ≼ₐ rad (x - c)) :
    AO 1 F x 1 :=
  i.chart_jet .arch (by ptrop [hx, rad_size (x - c)]) he

end Corner
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
