module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Triad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Stencil and bandwidth bounds

Here we prove uniform kernel bounds with derivatives for simultaneous
motions along the Z fields (see ADS Xflat bandwidth argument).

* `Guard`: the motions preserve the wall and marks.
* `Trail`: a strengthening of `Stencil` using smooth deformations;
  it makes the induction straightforward.
* Wall factor: Taylor and wall tangency yield jet estimates on the
  scale of distance to the wall. This absorbs derivative costs of the
  smoothing.
* Shell bump: similarly we can absorb derivative costs (inverse tile
  radius) since on the support, the displacement and all its jets
  are bounded by the tile radius.
* Finally this combines with the cap estimates and the frequency
  transport in Track.

We then derive the initial bandwidth conclusions at the level of one
kernel (using Stencil in Triad). There's a tradeoff: if an input
to a high band is actually narrower, then the contribution is itself
negligible, so we can always transfer both bandwidths without worsening.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.Grow

open Ultra RM Years Action Micro Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open Leak

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : E → ESU → ESU}

/-- Euler-compatible deformations: preserve the marked set and wall. -/
structure Guard (φ : E → ESU → ESU) : Prop extends Twist φ where
  mark (v : E) {x : ESU} : width x = 0 → φ v x = x
  wall (x : ESU) : ESU.z x = 0 → ∀ᶠ v in 𝓝 0, ESU.z (φ v x) = 0

theorem guard_id : Guard (fun (_ : E) x => x) where
  zero _ := rfl
  shift _ _ _ := rfl
  smooth x := Plot.comp (x := retract) (a := (0, ESU.incl x)) (plot_retract x) contDiffAt_snd
  mark _ _ _ := rfl
  wall _ h := .of_forall fun _ => h

/-! ## Euler step -/

theorem Z_shift (i : ZIdx) (n : ℤ) (x : ESU) :
    Z i (ESU.shift (lap n) x) = Z i x := by
  rcases i with ((i | i) | _) <;> simp only [Z, ESU.shift, lap,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] <;> rfl

theorem div_shift (i : ZIdx) (n : ℤ) (x : ESU) :
    vfDiv (Z i) (ESU.shift (lap n) x) = vfDiv (Z i) x := by
  simp only [vfDiv, ← Ederiv_shift, Z_shift]

theorem vel_shift (i : ZIdx) (n : ℤ) (x : ESU) :
    vel (Z i) (ESU.shift (lap n) x) = vel (Z i) x := by
  simp only [vel, vfDer, Z_shift, Ederiv_incl]
  rfl

theorem step_shift (i : ZIdx) (t : ℝ) (n : ℤ) (x : ESU) :
    step (Z i) t (ESU.shift (lap n) x) = ESU.shift (lap n) (step (Z i) t x) := by
  rw [step, step, vel_shift]
  exact Prod.ext (add_right_comm x.1 ..) rfl

theorem step_mark [Rays.Stripe] (i : ZIdx) (t : ℝ) {x : ESU} (hx : width x = 0) :
    step (Z i) t x = x := by
  have hv : Z i x = 0 := by simpa [hx] using Rays.Stripe.Z_width i x
  simp only [step, vel, vfDer, hv, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero, retract_incl]

def last : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 3).comp (ContinuousLinearMap.snd ..)

theorem retract_wall (a : Ambient) (hn : a.2 ≠ 0) (hz : last a = 0) :
    ESU.z (retract a) = 0 := by
  change (sph.toSph a.2).1 3 = 0
  rw [sph.toSph, dite_eq_left hn]
  change (rad a.2)⁻¹ * last a = 0
  rw [hz, mul_zero]

theorem last_vel [ZAPI] (i : ZIdx) {x : ESU} (hx : ESU.z x = 0) :
    last (vel (Z i) x) = 0 :=
  (vfDer_map _ ESU.cm_incl last x).symm.trans (ZAPI.tangent i x hx)

theorem Guard.next [ZAPI] [Rays.Stripe] (h : Guard φ) (i : ZIdx) :
    Guard (fun w : E × ℝ => step (Z i) w.2 ∘ φ w.1) where
  zero x := (step_zero _ _).trans (h.zero _)
  shift w n x := (congrArg _ (h.shift _ _ x)).trans (step_shift _ _ _ _)
  mark w x hx := by simp only [Function.comp_apply, h.mark _ hx, step_mark _ _ hx]
  smooth x := by
    let f (p : (E × ℝ) × Ambient) := φ p.1.1 (retract p.2)
    have hf : Plot (0, ESU.incl x) f :=
      h.plot contDiffAt_fst.fst rfl (Plot.comp (x := retract) (plot_retract x) contDiffAt_snd)
    let g (p : (E × ℝ) × Ambient) := ESU.incl (f p) + p.1.2 • vel (Z i) (f p)
    have hg : ContDiffAt ℝ ∞ g (0, ESU.incl x) :=
      hf.add (contDiffAt_fst.snd.smul (hf.post (vel_cm (ZAPI.cm i)).cmAt))
    have hp : Plot (g (0, ESU.incl x)) retract := by
      simp only [g, Prod.snd_zero, zero_smul, add_zero]
      exact plot_retract _
    exact hp.comp (g := g) hg
  wall x hx := by
    let g (w : E × ℝ) := ESU.incl (φ w.1 x) + w.2 • vel (Z i) (φ w.1 x)
    have ht : Tendsto (fun w : E × ℝ => φ w.1 x) (𝓝 0) (𝓝 x) :=
      (h.tendsto x).comp continuousAt_fst
    have hv := (vel_cm (ZAPI.cm i)).continuous
    have hg : Tendsto g (𝓝 0) (𝓝 (ESU.incl x)) := by
      have hi := (ESU.cm_incl (k := ∞)).continuous
      simpa only [g, Function.comp_apply, Prod.snd_zero, zero_smul, add_zero] using
        ((hi.tendsto x).comp ht).add
          (continuousAt_snd.tendsto.smul ((hv.tendsto x).comp ht))
    filter_upwards [continuousAt_fst.eventually (h.wall x hx),
      hg.snd_nhds.eventually (eventually_ne_nhds (sph.incl_ne_zero _))] with w hw hn
    apply retract_wall (g w) hn
    unfold g
    rw [map_add, map_smul, last_vel i hw, smul_zero, add_zero]
    exact hw

theorem Twist.div_jet [ZAPI] (h : Twist φ) (i : ZIdx) (b : Budget) (x : Hy ESU) :
    CapJet b 1 (fun v => vfDiv (Z i) (φ v x)) := by
  let g (p : E × Ambient) := vfDiv (Z i) (φ p.1 (retract p.2))
  have hg (y : ESU) : ContDiffAt ℝ ∞ g (0, ESU.incl y) :=
    Plot.post (a := ((0 : E), ESU.incl y)) (x := fun p => φ p.1 (retract p.2)) (h.smooth y)
      (div_cm (ZAPI.cm i)).cmAt
  obtain ⟨n, hn⟩ := lap_bound x.1
  have j := (safe_ESU hg (x := ESU.shift (lap n) x) hn).slice b
  have hs (v : E) (n : ℤ) (x : ESU) :
      φ v (ESU.shift (lap n) x) = ESU.shift (lap n) (φ v x) := h.shift ..
  simpa only [g, retract_incl, hs, div_shift] using j

theorem jet_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {A : Hy ℝ} {f : Hy (E × ℝ → F)} (h : CapJet b A f) :
    CapJet b A (fun v => deriv (fun t => f (v, t)) 0) := by
  have hi : CapJet b 1 (fun v : E => (v, (0 : ℝ))) := Taylor.slice (by vgrow []) _
  have j := (hi.comp_left h.fderiv).clm_apply (.const' (0, 1))
  refine (j.mono (by ugrow [])).congr ?_
  filter_upwards [h.sm] with i hf
  have he := (hf.of_le (show 1 ≤ ∞ by decide)).eventually (by simp)
  have hv : Tendsto (fun v : E => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hv.eventually he] with v hv
  exact ((hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := Prod.mk v) _ ((hasDerivAt_const ..).prodMk (hasDerivAt_id' _))).deriv

/-! ## Trail criterion -/
section

variable [Request] [Design] [Scene]

structure Trail (P : Hy ℝ) (K : Hy TieTensor) : Prop where
  polish : Ev (Polish K)
  jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ESU → ESU} (h : Guard φ) (x y z : Hy ESU) :
    CapJet faint P (fun v => K (φ v x) (φ v y) (φ v z))

variable {P : Hy ℝ} {K : Hy TieTensor}

theorem Trail.turn (h : Trail P K) : Trail P (turn K) where
  polish := h.polish.mono Polish.turn
  jet g x y z := (h.jet g z x y).map (wheel.restrictScalars ℝ)

theorem Trail.tag (h : Trail P K) : PriceTag P K :=
  ⟨h.polish, fun x y z => (h.jet (guard_id (E := ℝ)) x y z).val⟩

variable [BaseAPI] [ZAPI] [Rays.Stripe]

theorem Trail.kick (h : Trail P K) (i : ZIdx) : Trail P (kick (Z i) K) where
  polish := (h.polish.and (zDriver i)).mono fun h => h.1.kick h.2
  jet g x y z := by
    have j := jet_deriv (h.jet (g.next i) x y z)
    have jd := g.toTwist.div_jet i faint
    have j₂ := ((((jd x).add (jd y)).add (jd z)).div_const 2).smul (h.jet g x y z)
    have j₃ := (JAt.const' (-Complex.I)).algSMul (j.add (j₂.mono (by ugrow [])))
    refine (j₃.mono (by ugrow [])).congr ?_
    filter_upwards [h.polish] with _ hp
    exact .of_forall fun v => kick_eq (Z i) hp.smooth ..

theorem Trail.stencil (h : Trail P K) : Stencil P K := by
  intro l
  induction l generalizing K with
  | nil => exact h.tag
  | cons i _ ih => exact ih (h.kick i)
end

/-! ## The wall factor -/

private theorem move (a z : ℝ) : ∃ b : ℝ, b ^ 2 = a ^ 2 + z ^ 2 ∧ |a - b| ≤ |z| := by
  let r := Real.sqrt (a ^ 2 + z ^ 2)
  have hr : r ^ 2 = a ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hl : |a| ≤ r := (Real.sqrt_sq_eq_abs a).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hu : r ≤ |a| + |z| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at hl hu
    exact ⟨r, hr, abs_le.mpr (by constructor <;> linarith only [hl, hu])⟩
  · rw [abs_of_neg (not_le.mp ha)] at hl hu
    exact ⟨-r, (neg_sq _).trans hr, abs_le.mpr (by constructor <;> linarith only [hl, hu])⟩

theorem wall_near (x : ESU) : ∃ y, ESU.z y = 0 ∧ dist x y ≤ |ESU.z x| := by
  rcases x with ⟨t, ⟨q, hq⟩⟩
  obtain ⟨b, hb, hd⟩ := move (q 0) (q 3)
  let p := arr4 b (q 1) (q 2) 0
  have hp : p ⬝ᵥ p = 1 := by
    change q ⬝ᵥ q = 1 at hq
    rw [← hq, dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
    change b * b + q 1 * q 1 + q 2 * q 2 + 0 * 0 = _
    rw [← sq, hb]; ring
  refine ⟨(t, ⟨p, hp⟩), rfl, ?_⟩
  change max (dist t t) (dist q p) ≤ |q 3|
  rw [dist_self, dist_eq_norm]
  refine max_le (abs_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · exact hd
  · change |q 1 - q 1| ≤ _
    rw [sub_self, abs_zero]; exact abs_nonneg _
  · change |q 2 - q 2| ≤ _
    rw [sub_self, abs_zero]; exact abs_nonneg _
  · exact le_of_eq (congrArg _ (sub_zero _))

variable [FiniteDimensional ℝ E]

theorem Guard.z_jet (g : Guard φ) (b : Budget) {x : Hy ESU} (hz : ESU.z x ≲ 1) :
    CapJet b (ESU.z x) (fun v => ESU.z (φ v x)) := by
  choose y hy hd using wall_near
  have h : Ev (0 ≤ dist x (y x)) := .of_forall dist_nonneg
  have h' : Ev (dist x (y x) ≤ |ESU.z x|) := .of_forall (hd x)
  have hs : dist x (y x) ≲ ESU.z x := by ugrow [h, h']
  have j := ((g.difference b (hs.trans hz)).map last).mono (by ugrow [hs] :
    dist x (y x) ≲[b] ESU.z x)
  refine j.congr (.of_forall ?_)
  intro i
  filter_upwards [g.wall _ (hy x)] with v hv
  rw [map_sub]
  change _ = ESU.z _ - ESU.z _
  rw [hv, sub_zero]

def sw (t : ℝ) := Real.smoothTransition (2 * t - 1) - Real.smoothTransition (2 * -t - 1)

theorem sw_smooth : ContDiff ℝ ∞ sw :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id.neg).sub contDiff_const))

variable [Request] [Design]

theorem sign_eq [Moment] (k : ℝ) (hk : 0 < hWall k) (x : ESU) :
    smoothSign k x = sw (ESU.z x / hWall k) := by
  rw [smoothSign, sw, sideSign, mul_div_assoc]
  split
  next h =>
    have hh := div_nonneg h hk.le
    rw [one_mul, abs_of_nonneg h,
      Real.smoothTransition.zero_of_nonpos
        (x := 2 * -(_ / hWall k) - 1) (by linarith only [hh]), sub_zero]
  next h =>
    have hz := not_le.mp h
    have hh := div_nonpos_of_nonpos_of_nonneg hz.le hk.le
    rw [neg_one_mul, abs_of_neg hz, neg_div,
      Real.smoothTransition.zero_of_nonpos
        (x := 2 * (_ / hWall k) - 1) (by linarith only [hh]), zero_sub]

theorem sign_loc [Moment] {C k : ℝ} (hs : SignRules C k) {x : ESU}
    (hx : hWall k < |ESU.z x|) :
    ∀ᶠ y in 𝓝 x, smoothSign k y = sideSign x := by
  have h := (ESU.cm_z (k := ∞)).continuous.tendsto x
  have hv : ∀ᶠ y in 𝓝 x, sideSign y = sideSign x := by
    rcases lt_or_gt_of_ne (abs_pos.mp (hs.wall.1.trans hx)) with hz | hz
    · filter_upwards [h.eventually (gt_mem_nhds hz)] with y (hy : ESU.z y < 0)
      simp only [sideSign, ite_eq_right hy.not_ge, ite_eq_right hz.not_ge]
    · filter_upwards [h.eventually (lt_mem_nhds hz)] with y (hy : 0 < ESU.z y)
      simp only [sideSign, ite_eq_left hy.le, ite_eq_left hz.le]
  filter_upwards [hv, h.abs.eventually (le_mem_nhds hx)] with y hv hy
  exact (hs.outer hy).trans hv

variable [Scene]

theorem Guard.sign_jet (g : Guard φ) (b : Budget) {C : ℝ} {k : Hy ℝ}
    (hs : Ev (SignRules C k)) (x : Hy ESU) :
    CapJet b 1 (fun v => smoothSign k (φ v x)) := by
  rcases ev_or.mp (.of_forall (le_or_gt |ESU.z x| (hWall k))) with hx | hx
  · have h₁ := hs.mono fun h => h.wall.1
    have h₂ := hs.mono fun h => h.wall.2
    have hz : ESU.z x ≲ 1 := by ugrow [hx, h₂]
    have j : CapJet b 1 (fun v => ESU.z (φ v x) / hWall k) :=
      ((g.z_jet b hz).div_const _).mono (by ugrow [hx, h₁])
    have hw := Taylor.Safe.of_closed (x := ESU.z (φ 0 x) / hWall k) isClosed_univ
      (fun _ _ => sw_smooth.contDiffAt) (by simp only [g.zero]; ugrow [hx, h₁])
      (.of_forall (Set.mem_univ _))
    refine (j.comp_left (hw.jet b)).congr (h₁.mono fun h =>
      .of_forall fun v => sign_eq k h _)
  · have hc : Ev (‖sideSign x‖ = 1) := .of_forall (by intro; rw [sideSign]; split <;> simp)
    refine (JAt.const (by ugrow [hc]) (c := sideSign x)).congr ?_
    filter_upwards [hx, hs] with i hx hs
    exact (g.tendsto x).eventually (sign_loc hs hx)

/-! ## Tile cutoffs -/

omit [Request] [Design] [Scene] [FiniteDimensional ℝ E] in
private theorem d_zoom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {a : ℝ} (ha : a ≠ 0) (r : ℝ) (x z : E) :
    fderiv ℝ (fun z => a • g (x + r • z)) z =
      (a * r) • fderiv ℝ g (x + r • z) := by
  have := invertibleOfNonzero ha
  rw [show (fun z => a • g (x + r • z)) = a • (fun z => g (x + r • z)) by rfl,
    fderiv_const_smul_of_invertible,
    fderiv_comp_smul r (f := fun y => g (x + y)), fderiv_comp_add_left, ← mul_smul]

omit [Request] [Design] [Scene] [FiniteDimensional ℝ E] in
-- Variant of the calculation in Ultra.ZoomAt; only need scaling down in source.
private theorem iter_zoom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {r : ℝ} (hr : r ≠ 0) (x : E) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => f (x + r • z)) =
      fun z => r ^ k • iteratedFDeriv ℝ k f (x + r • z) := by
  induction k with
  | zero => simp only [pow_zero, one_smul]; rfl
  | succ k ih =>
    funext z
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      Function.comp_apply, Function.comp_apply,
      d_zoom _ (pow_ne_zero k hr), pow_succ, map_smul]

omit [Request] [Design] [Scene] [FiniteDimensional ℝ E] in
private theorem zoom_jet (b : Budget) {r : Hy ℝ} (hr : Ev (0 < r))
    {f : Hy (E → ℝ)} {x : Hy E} (hf : Ev (ContDiffAt ℝ ∞ f x))
    (hj : ∀ k : ℕ, r ^ k * jnorm k f x ≲ 1) :
    CapJet b 1 (fun z => f (x + r • z)) := by
  have hs : Ev (ContDiffAt ℝ ∞ (fun z => f (x + r • z)) 0) := by
    filter_upwards [hf] with i hf
    exact ContDiffAt.comp _ (g := f) (f := fun z => x + r • z) (by simpa using hf)
      (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))
  refine ⟨fun k => .of_iter (hs.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)) ?_,
    fun _ => hs⟩
  intro j hjk
  obtain ⟨i, he⟩ := std_zero_iff.mp (Std.of_le (.const _) hjk)
  have hu : Ev (‖iteratedFDeriv ℝ j (fun z => f (x + r • z)) 0‖ ≤ r ^ i * jnorm i f x) := by
    filter_upwards [he, hr] with n he hr
    rw [he, iter_zoom f hr.ne']
    dsimp only
    rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg
      (pow_nonneg hr.le i)]
    exact mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jnorm le_rfl) (pow_nonneg hr.le i)
  ugrow [hu, hj i]

omit [Request] [Design] [Scene] in
private theorem eNorm_word (f : Hy (ESU → ℝ)) (x : Hy ESU) (n : ℕ) :
    ∃ w, w.length ≤ n ∧ Ev (eNorm n f x = ‖Ederivs w f x‖) := by
  have aux (g : ESU → ℝ) (y : ESU) : ∃ w ∈ frWords 4 n, eNorm n g y = ‖Ederivs w g y‖ :=
    Finset.exists_mem_eq_sup' (s := frWords 4 n) ⟨[], mem_frWords.mpr n.zero_le⟩
      (fun w => ‖Ederivs w g y‖)
  choose w hw he using aux
  obtain ⟨u, hu⟩ := std_zero_iff.mp (Std.of_mem_finite (x := w f x) (.const _)
    (.of_forall (Finset.finite_toSet (frWords 4 n))) (.of_forall (hw f x)))
  refine ⟨u, ?_, hu.mono fun h => h ▸ he f x⟩
  exact ev_const.mp (hu.mono fun h => mem_frWords.mp (h ▸ hw f x))

namespace Here

variable [Pace] [Mosaic] [SiteAPI] [MosaicOK]
variable {s : Hy Tile} {k : Hy ℝ}

theorem bump_zoom (h : Here s k) (x : Hy ESU) (b : Budget) :
    CapJet b 1 (fun z => s.bump (retract (ESU.incl x + s.R • z))) := by
  obtain ⟨_, _, hs⟩ := h.site
  have hf : Ev (Cm ESU ∞ s.bump) := hs.mono fun h => h.bump
  have hr : Ev (0 < s.R) := h.shape.mono fun h => h.pos
  refine zoom_jet b hr (f := s.bump ∘ retract)
    (hf.mono fun h => retract_smooth h.cmAt) ?_
  intro n
  obtain ⟨C, _, hc⟩ := ESU.exists_compare_ambient.{0} n
  have he : Ev (jnorm n (s.bump ∘ retract) (ESU.incl x) ≤ C * eNorm n s.bump x) :=
    hf.mono fun h => (hc _ _ ((h.of_le (WithTop.coe_le_coe.mpr le_top)) x)).2
  obtain ⟨w, hw, he'⟩ := eNorm_word s.bump x n
  have hp : Ev (s.R ^ n ≤ s.R ^ w.length) :=
    h.shape.mono fun h => pow_le_pow_of_le_one h.pos.le h.hi hw
  have hj : Ev (0 ≤ jnorm n (s.bump ∘ retract) (ESU.incl x)) :=
    .of_forall (jnorm_nonneg ..)
  have hn : Ev (0 ≤ s.R ^ n) := hr.mono fun h => pow_nonneg h.le _
  simp only [Real.norm_eq_abs] at he'
  ugrow [hn, hp, hr, hj, he, he', MosaicOK.bump h.one h.tiles w x]

variable [Rays.Stripe]

omit [MosaicOK] in
private theorem near_mark (h : Here s k) (x : Hy ESU)
    (hx : Ev (cdist x s.center ≤ 0.000001 * s.R)) :
    ∃ y : Hy ESU, Ev (width y = 0) ∧ dist x y ≲ s.R := by
  have hm (x : ESU) : ∃ y : ESU, width y = 0 ∧ dist x y ≤ 5 * width x := by
    obtain ⟨j, hj⟩ := Rays.Stripe.nearest x
    refine ⟨_, ?_, hj⟩
    refine (Rays.Stripe.width_eq_zero _).mpr ?_
    refine ⟨Real.sin_int_mul_pi j, ?_⟩
    dsimp only
    split
    · exact .inl rfl
    · exact .inr rfl
  choose y hy hd using hm
  refine ⟨y x, .of_forall (hy x), Bound.of_at 25 ?_⟩
  filter_upwards [hx, h.shape] with i hx hs
  rw [abs_of_nonneg dist_nonneg, abs_of_pos hs.pos]
  have aux {d r a b : ℝ} (hx : d ≤ 0.000001 * r) (hr : 0 < r)
      (hu : b ≤ 4 * r) (ha : a - b ≤ 2 * d) : 5 * a ≤ 25 * r := by
    linarith only [hx, hr, hu, ha]
  exact (hd x).trans (aux hx hs.pos hs.width
    (abs_le.mp (Rays.Stripe.width_dist x s.center)).2)

theorem bump_near (h : Here s k) (x : Hy ESU)
    (hx : Ev (cdist x s.center ≤ 0.000001 * s.R)) (g : Guard φ) (b : Budget) :
    CapJet b 1 (fun v => s.bump (φ v x)) := by
  obtain ⟨y, hy, hd⟩ := near_mark h x hx
  have hr : Ev (0 < s.R) := h.shape.mono fun h => h.pos
  have hu : Ev (s.R ≤ 1) := h.shape.mono fun h => h.hi
  let d (x : ESU) (v : E) := ESU.incl (φ v x) - ESU.incl x
  have j := g.difference b (by ugrow [hd, hr, hu] : dist x y ≲ 1)
  have j' : CapJet b (dist x y) (d x) := by
    refine (j.sub (.const j.val)).congr ?_
    filter_upwards [hy] with i hy
    filter_upwards with v
    rw [g.zero, g.zero, g.mark _ hy, sub_sub_sub_cancel_right]
  have j₂ : CapJet b 1 (fun v => s.R⁻¹ • d x v) :=
    ((JAt.const' _).smul j').mono (by ugrow [hd, hr])
  refine (j₂.comp_left ((h.bump_zoom x b).congr_point ?_)).congr ?_
  · exact .of_forall (by intro; simp [d, g.zero])
  · filter_upwards [hr] with i hr
    filter_upwards with v
    unfold d
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, retract_incl]

variable [LocalGeoAPI]

theorem bump_jet (h : Here s k) (g : Guard φ) (b : Budget) (x : Hy ESU) :
    CapJet b 1 (fun v => s.bump (φ v x)) := by
  rcases ev_or.mp (.of_forall (le_or_gt (cdist x s.center) (0.000001 * s.R))) with hx | hx
  · exact h.bump_near x hx g b
  · refine JAt.zero.congr ?_
    filter_upwards [hx, h.shape] with i hx hs
    filter_upwards [((continuous_cdist.tendsto _).comp
      ((g.tendsto x).prodMk_nhds tendsto_const_nhds)).eventually (lt_mem_nhds hx)] with v hv
    exact not_ne_iff.mp fun hn => not_le.mpr hv (hs.supp _ hn)

variable [Span]

theorem weight_jet (h : Here s k) (g : Guard φ) (b : Budget) (x : Hy ESU) :
    CapJet b 1 (fun v => s.weight (φ v x) * smoothSign k (φ v x)) := by
  have hb : ‖s.factor tT‖ ≲ 1 := by
    apply bound_one_iff.mpr
    refine ⟨1, h.shape.mono fun h => ?_⟩
    have h := h.factor_bounds tT
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  obtain ⟨C, _, hs⟩ := h.site
  exact (((JAt.const' _).mul (h.bump_jet g b x)).mul
    (g.sign_jet b (hs.mono fun h => h.sign) x)).mono (by ugrow [hb])

/-! ## Conclusion -/

variable [Stage] [TieSym] [TieKernelAPI] [PhysicalBeamAPI] {p : Hy ℝ}

theorem trail (h : Here s k) (hp : Ev (k ≤ p)) :
    Trail (k ^ 3 * p ^ 4) (tieKernel s k p) where
  polish := by
    filter_upwards [h.smooth hp,
      TieKernelAPI.kernel_exact (h.one.and (hp.and h.tiles))] with i hs he
    exact ⟨hs, he.per_x, he.per_y, he.per_z⟩
  jet g x y z := by
    refine (PhysicalBeamAPI.kernel_jet s h.cap (h.cap_of hp)
      (g.beam faint x) (g.beam faint y) (g.beam faint z)
      (h.weight_jet g faint y) ?_ 0).mono (by simp only [pow_zero, div_one]; ugrow [])
    simp only [g.zero]
    intro hd
    have hy := hd.mono fun h => h.2.1
    refine ⟨_, g.tight (h.cap.k_pos.mono le_of_lt) (hd.mono fun h => h.1) hy, ?_⟩
    simpa only [neg_sub] using tight_neg
      (g.tight ((h.cap_of hp).k_pos.mono le_of_lt) (hd.mono fun h => h.2.2) hy)

end Here

end

/-! ## Spectral ceilings -/

variable [Request] [Design] [Scene]

abbrev Seasoned (x : Hy StateField) := OBall coarse 1 x 1

/-- Sharp ceiling up to a constant. -/
def Lid (p : Hy ℝ) (x : Hy StateField) : Prop :=
  ∃ q : Hy ℝ, q ≲ p ∧ Ev (∀ i, x i ≠ 0 → lam i.1 ≤ |q|)

theorem subf : faint ≤ coarse := Budget.subpow_le_poly ..

variable {p a b l : Hy ℝ} {x y : Hy StateField}

theorem seasoned_price (hx : Seasoned x) :
    ∃ a : Hy ℝ, a ≐[coarse] 1 ∧ OBall faint 1 x a :=
  ⟨1 + |wnorm 1 x|, by aprice [hx.norm], RBall.iff.mpr ⟨hx.fits, by aprice []⟩⟩

namespace Lid

theorem zero : Lid p 0 := ⟨p, .rfl, .of_forall (fun _ h => absurd rfl h)⟩

theorem widen (hx : Lid p x) (h : p ≲ a) : Lid a x :=
  let ⟨_, hq, g⟩ := hx; ⟨_, hq.trans h, g⟩

theorem congr (hx : Lid p x) (h : Ev (x = y)) : Lid p y :=
  let ⟨_, hq, g⟩ := hx; ⟨_, hq, by filter_upwards [h, g]; rintro _ e; rw [e]; exact id⟩

theorem smul (hx : Lid p x) (c : Hy ℂ) : Lid p (c • x) :=
  let ⟨_, hq, g⟩ := hx
  ⟨_, hq, g.mono fun h i hi => h i fun e => hi (smul_eq_zero_of_right c e)⟩

theorem add (hx : Lid p x) (hy : Lid p y) : Lid p (x + y) := by
  obtain ⟨q,hq,hx⟩ := hx
  obtain ⟨r,hr,hy⟩ := hy
  refine ⟨|q| + |r|, ?_, ?_⟩
  · ugrow [hq, hr]
  filter_upwards [hx,hy] with _ hx hy i hi
  rcases eq_or_ne (x i) 0 with e | e
  · exact ((hy i (by simpa only [Pi.add_apply, e, zero_add] using hi)).trans
      (le_add_of_nonneg_left (abs_nonneg _))).trans (le_abs_self _)
  · exact ((hx i e).trans (le_add_of_nonneg_right (abs_nonneg _))).trans (le_abs_self _)

theorem bound (hx : Lid p x) (i : Hy (RM.CIdx × Ix.State)) (hi : Ev (x i ≠ 0)) :
    RM.lam i.1 ≲ p := by
  obtain ⟨q,hq,he⟩ := hx
  have hb : Ev (RM.lam i.1 ≤ |q|) := by
    filter_upwards [he,hi] with _ h g; exact h _ g
  exact (.trans (.of_le (.of_forall (lam_pos _).le) hb) hq.abs)

theorem tail (hx : Lid p x) (h : p ≺ a) :
    Ev (projOp {i | |a| ≤ lam i.1} x = 0) := by
  obtain ⟨q,hq,he⟩ := hx
  have : q ≺ a := by ugrow [hq,h]
  filter_upwards [he, this.lt] with _ he hl
  funext i
  by_cases hi : i ∈ {i : RM.CIdx × Ix.State | |a| ≤ lam i.1}
  · rw [projOp_mem _ hi]
    exact not_ne_iff.mp fun hn => hl.not_ge (le_trans hi (he _ hn))
  · exact projOp_notMem _ hi

theorem sob (hx : Lid p x) (hb : OBall faint 1 x b) (n : ℕ) :
    OBall faint (full n) x (p ^ n * b) := by
  refine hb.dom_mul fun i => ?_
  simp only [full_apply, Real.rpow_natCast, Wt.one_apply, one_mul]
  by_cases he : Ev (x i = 0)
  · refine .of_abs_le ?_
    filter_upwards [he] with _ he; simp only [he, norm_zero, mul_zero, le_refl]
  exact ((faint.of_bound (hx.bound i (ev_not.mpr he))).pow n).mul .rfl

theorem mote (hx : Lid p x) (hp : p ≲[coarse] 1) (hb : Moot x) (s : ℝ) :
    RBall coarse.Little (full s) x 1 := by
  refine hb.dom fun i => ?_
  simp only [full_apply, Wt.one_apply]
  by_cases he : Ev (x i = 0)
  · refine .of_abs_le ?_
    filter_upwards [he] with _ he; simp only [he, norm_zero, mul_zero, le_refl]
  have hl : Ev (1 ≤ lam i.1) := .of_forall (one_le_lam _)
  have hg := (coarse.of_bound (hx.bound i (ev_not.mpr he))).trans hp
  exact Budget.Bound.mul (by aprice [hl,hg]) .rfl

variable [BandAPI]

theorem bw (hx : Lid p x) (hb : Seasoned x) (ha : Axes a a) (hp : p ≲[faint] a) :
    FullBw a a x :=
  let ⟨_,hc,hx'⟩ := seasoned_price hb
  Band.of_sob ha (fun n => (hx.sob hx' n).trans ((hp.pow n).mul .rfl)) hc.1

theorem bw_moot (hx : Lid p x) (hp : p ≲[coarse] 1) (hb : Moot x) (ha : Axes a a) :
    FullBw a a x := by
  have hv : FullBw 1 1 x := by
    refine Band.of_sob .one (fun n => ?_) (A := 1) .rfl
    simp only [one_pow, one_mul]
    exact RBall.iff.mpr ⟨(hx.mote hp hb _).fits, by aprice [(hx.mote hp hb n).norm]⟩
  exact hv.widen ha ha.l_lo ha.p_lo

end Lid

/-- Temporal tail estimate from bandwidth. -/
theorem time_moot [BandAPI] (hx : Bw l p x) {s : Hy (Set (RM.CIdx × Ix.State))}
    (hp : p ≺[faint] a) (hs : Ev (∀ i ∈ s, |a| ≤ tlam i.1.1)) :
    Moot (projOp s x) := by
  obtain ⟨b,hb,hx'⟩ := seasoned_price hx.oball
  have h (n : ℕ) : OBall faint 1 (projOp s x) ((p / a) ^ n * b) := by
    refine ((hx.temp_ball hx' hb.2 n).dom_mul (c := a⁻¹ ^ n) (fun i => ?_)).trans (by aprice [])
    simp only [temp_apply, Real.rpow_natCast, Wt.one_apply, ← mul_assoc, ← mul_pow]
    by_cases hi : Ev (i ∈ s)
    · have h₀ : 1 ≲[faint] a⁻¹ * tlam i.1.1 := by
        have : Ev (|a| ≤ tlam i.1.1) := hs.and hi |>.mono fun h => h.1 _ h.2
        aprice [hp,this]
      exact (by simpa only [one_pow] using h₀.pow n : 1 ≲[faint] _).mul
        (.of_abs_le (hi.mono fun hi => by rw [projOp_mem _ hi]))
    · refine .of_abs_le ?_
      filter_upwards [ev_not.mpr hi] with _ hi
      rw [projOp_notMem _ hi, norm_zero, mul_zero, abs_zero]
      exact abs_nonneg _
  exact RBall.iff.mpr ⟨(h 0).fits,
    (Budget.decay (δ := p / a) (by aprice [hp]) hb.1 (fun n => (h n).norm)).little⟩

/-! ## Filtered recipe -/

/-- Spectral filter at scale `p`. -/
structure Sieve (p : Hy ℝ) (T : Hy SaltOp) : Prop where
  one : Ev (1 ≤ p)
  cut : Ev (ThinCut p T)
  smooth : RM.Smooth faint 1 0 T
  rough : Rough faint 1 0 .T .T T
  deep : Deep T

/-- Time high-pass as well. -/
structure High (p : Hy ℝ) (T : Hy SaltOp) : Prop extends Sieve p T where
  time : Ev (∀ j i, T.get j i ≠ 0 → p / 64 ≤ |tau i.1.1|)

theorem sieve_cut [CutAPI] [BandsAPI] [RoughAPI] (hp : Ev (1 ≤ p)) : Sieve p (cut p) :=
  ⟨hp, hp.mono fun h => cut_laws h,
    (BandsAPI.cut hp).smooth.mono_budget (Budget.base_le _),
    (BandsAPI.cut hp).rough.mono_budget (Budget.base_le _), BandsAPI.deep_cut hp⟩

theorem high_cut [CutAPI] [BandsAPI] [RoughAPI] (hp : Ev (1 ≤ p)) : High p (cutT p) :=
  ⟨⟨hp, hp.mono fun h => cutT_laws h,
    (BandsAPI.cutT hp).smooth.mono_budget (Budget.base_le _),
    (BandsAPI.cutT hp).rough.mono_budget (Budget.base_le _), BandsAPI.deep_cutT hp⟩,
    hp.mono fun h _ _ => cutT_time h⟩

variable {T : Hy SaltOp}

namespace Sieve

theorem omb (h : Sieve p T) (b : Budget) : OMB b 1 1 T 1 :=
  RMB.of_mbd (h.cut.mono fun h => h.mbd)

theorem ap (h : Sieve p T) {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    (hx : RBall R 1 x a) : RBall R 1 (T x) a := by
  simpa only [one_mul] using (h.omb b).rbd.ap_right hx

theorem lid (h : Sieve p T) (x : Hy StateField) : Lid p (T x) := by
  refine ⟨16 * p, by ugrow [], ?_⟩
  filter_upwards [h.cut] with _ h j hj
  obtain ⟨i,hi,-⟩ := exists_of_ap_ne hj
  exact (h.upper (h.symm hi)).trans (le_abs_self _)

variable [RoughAPI]

theorem full (h : Sieve p T) (x : Hy StateField) : Full (T x) :=
  Full.of_fin (h.cut.mono fun h => h.finite.ap _)

theorem fine [BandAPI] (h : Sieve p T) (hx : Bw l a x) :
    ∃ b : Hy ℝ, b ≲[coarse] 1 ∧ Fine l b (T x) :=
  let ⟨_,hb,hz⟩ := (hx.rough₁ h.rough).z_width
  ⟨_, hb, fine_of_width hx.axes.l_ne (h.full _) hz⟩

end Sieve

theorem High.moot [BandAPI] (h : High p T) (hx : Bw l a x) (hp : a ≺[faint] p) :
    Moot (T x) := by
  let s : Hy (Set (RM.CIdx × Ix.State)) := {i | |p / 64| ≤ tlam i.1.1}
  have hm : Moot (projOp s x) := time_moot hx (a := p / 64)
    (by aprice [hp]) (.of_forall fun _ hi => hi)
  refine (h.ap hm).congr ?_
  filter_upwards [h.one,h.time] with _ h₀ h
  rw [← sub_eq_zero, ← map_sub]
  funext j
  by_contra he
  obtain ⟨i,hi,hx⟩ := exists_of_ap_ne he
  refine hx (sub_eq_zero.mpr (projOp_mem _ ?_))
  show |p / 64| ≤ tlam i.1.1
  rw [abs_of_nonneg (by positivity)]
  exact (h _ _ hi).trans (abs_tau_le _)

abbrev Block := StateField → StateField → StateField

section

omit [Request] [Design] [Scene] in
/-- Possibly interchange inputs. -/
def pack (d : Bool) [Period] (A B C : SaltOp) (K : TieTensor) : Block :=
  if d then fun x y => tieForge A C B K y x else tieForge A B C K

omit [Request] [Design] [Scene] in
theorem pack_bilinear (d : Bool) [Period] (A B C : SaltOp) (K : TieTensor) :
    IsBilinearMap ℂ (pack d A B C K) := by
  cases d
  · exact tieForge_bilinear A B C K
  · have h := tieForge_bilinear A C B K
    exact ⟨fun _ _ _ => h.add_right .., fun _ _ _ => h.smul_right ..,
      fun _ _ _ => h.add_left .., fun _ _ _ => h.smul_left ..⟩

end

/-- Ingredient for estimates. The second input is in a high band,
so e.g. its temporal frequency dominates the output frequency. -/
structure Recipe
    (a b c fee : Hy ℝ) (A B C : Hy SaltOp) (K : Hy TieTensor) : Prop where
  out : Sieve a A
  left : Sieve b B
  right : High c C
  gap : a ≲ c
  size : a ≲[coarse] 1
  price : fee ≲[coarse] 1
  stencil : Stencil fee K

namespace Recipe

variable {c fee : Hy ℝ} {A B C : Hy SaltOp} {K : Hy TieTensor}
  (h : Recipe a b c fee A B C K) (d : Bool)
include h

theorem lid (x y : Hy StateField) : Lid a (pack d A B C K x y) := by
  cases d <;> exact h.out.lid _

variable [Sparse] [RoughAPI] [BaseAPI]

theorem bound (x y : Hy StateField) :
    OBall faint 1 (pack d A B C K x y) (wnorm 1 (B x) * wnorm 1 (C y) * fee) := by
  have hx := h.left.full x
  have hy := h.right.full y
  cases d
  · exact h.out.ap (pour_bound h.stencil.tag hx hy)
  · exact (h.out.ap (pour_bound h.stencil.tag hy hx)).trans (by aprice [])

theorem cost (hx : OBall faint 1 x l) (hy : OBall faint 1 y p) :
    OBall faint 1 (pack d A B C K x y) (l * p * fee) :=
  (h.bound d x y).trans (((h.left.ap hx).norm.mul (h.right.ap hy).norm).mul .rfl)

variable [BandAPI]

theorem low (hx : Seasoned x) (hy : Bw l p y) :
    FullBw p p (pack d A B C K x y) := by
  have axes : Axes p p := ⟨hy.axes.p_lo, hy.axes.p_hi, hy.axes.p_lo, hy.axes.p_hi⟩
  have hx' := (h.left.ap hx).norm
  by_cases hp : c ≲[faint] p
  · refine (h.lid d x y).bw ?_ axes ((faint.of_bound h.gap).trans hp)
    exact ((h.bound d x y).mono subf).trans (by
      aprice [hx', (h.right.ap hy.oball).norm, h.price])
  · refine (h.lid d x y).bw_moot h.size ?_ axes
    have hm := h.right.moot hy hp
    exact ((h.bound d x y).mono subf).trans_rel (by aprice [hx', hm.norm, h.price])

theorem bw [ZAPI] (hx : Bw l p x) (hy : Bw l p y) :
    FullBw l p (pack d A B C K x y) := by
  have hp := h.low d hx.oball hy
  refine Band.of_width hx.axes hp.full ?_ hp.reg_width
  obtain ⟨u, hu, fx⟩ := h.left.fine hx
  obtain ⟨v, hv, fy⟩ := h.right.fine hy
  cases d
  · exact ⟨u * v * fee, by aprice [hu,hv,h.price],
      T_pour_width hx.axes.l_lo h.stencil h.out.smooth fx fy⟩
  · exact ⟨v * u * fee, by aprice [hu,hv,h.price],
      T_pour_width hx.axes.l_lo h.stencil h.out.smooth fy fx⟩

end Recipe

/-! ## Budgeted sums

Finally we give an auxiliary result about summing bandwidth estimates.
The number of terms can itself vary; we need the cost for each
derivative order to stay under control. -/

section

variable {J : Type} {s : Hy (Finset J)} {I : Type}

omit [Request] [Design] [Scene] in
theorem rball_sum {f : Hy (J → Arr I)} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {w : Hy (Wt I)} (hs : s.card ≲[b] 1) (h : ∀ j : Hy J, Ev (j ∈ s) → RBall R w (f j) a) :
    RBall R w (∑ j ∈ s, f j) a :=
  (RBall.hsum_const h).trans (hs.mul_left .rfl)

omit [Request] [Design] [Scene] in
theorem fits_sum {f : Hy (J → Arr I)} {w : Hy (Wt I)}
    (h : ∀ j : Hy J, Ev (j ∈ s) → Ev (Fits w (f j))) :
    Ev (Fits w (∑ j ∈ s, f j)) := by
  have : Ev (∀ j ∈ s, Fits w (f j)) := Testable.ev_all fun j => ev_imp.mpr (h j)
  exact this.mono fun h => Fits.sum h

variable {f : Hy (J → CField I)}

theorem motif_sum {b : Budget} {k : ℕ} (hs : s.card ≲[b] 1)
    (h : ∀ j : Hy J, Ev (j ∈ s) → MotifOver k b a (f j)) :
    MotifOver k b a (∑ j ∈ s, f j) where
  conorm l := by
    simp only [map_sum]
    exact fits_sum fun j hj => (h j hj).conorm l
  bound l hl := by
    simp only [map_sum]
    exact rball_sum hs fun j hj => (h j hj).bound l hl

theorem band_sum [BandAPI] [Fintype I] (hs : s.card ≲[faint] 1) (ha : Axes l p)
    (h : ∀ j : Hy J, Ev (j ∈ s) → FullBw l p (f j)) :
    FullBw l p (∑ j ∈ s, f j) := by
  let c : Hy ℝ := ∑ j ∈ s, |wnorm 1 (f j)|
  have hc : c ≲[coarse] 1 :=
    (GRel.hsum_const (s := s) (f := fun j => |wnorm 1 (f j)|)
      (fun j hj => (h j hj).oball.norm.abs)).trans ((hs.mono subf).mul_left .rfl)
  have he : 1 + |c| ≐[coarse] 1 := by aprice [hc]
  have hb (j : Hy J) (hj : Ev (j ∈ s)) : OBall faint 1 (f j) (1 + |c|) := by
    refine RBall.iff.mpr ⟨(h j hj).fits, .of_abs_le ?_⟩
    filter_upwards [hj] with _ hj
    have : |wnorm 1 (f j)| ≤ c :=
      Finset.single_le_sum (f := fun j => |wnorm 1 (f j)|) (fun _ _ => abs_nonneg _) hj
    exact this.trans ((le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)))
  refine ⟨ha, ?_, _, he.1, ?_, ?_⟩
  · exact fun t => fits_sum fun j hj => (h j hj).full t
  · intro w
    simp only [map_sum]
    exact rball_sum hs fun j hj => (h j hj).z_amp (hb j hj) he.2 w
  · intro w
    simp only [map_sum]
    exact rball_sum hs fun j hj => (h j hj).reg_amp (hb j hj) he.2 w

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt
