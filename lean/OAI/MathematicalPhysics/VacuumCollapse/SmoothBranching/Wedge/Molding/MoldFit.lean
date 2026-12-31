module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding.MoldSharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPastStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Domain shape in a close frame

Here we verify the full geometry of the molds in a close frame:
varying dips, open sets and closure certificates, cone property,
and ultimately the outflow test.

For the cone we use pointwise derivatives on radial segments. In
a uniform cone of directions inward, at any boundary contact the
segment crosses strictly. Thus on such a short segment membership
persists (interval induction) and even becomes strict. This also
handles the corners. Uniformity for the whole mold and all close
frames comes as usual from second-countable limit arguments, using
the strict margins of the underlying reference design.

The boundary-point outflow test uses the very same calculations,
but in timelike directions, hence depending on the sharp estimate.

We also deduce past invariance, and give the causal lifetime
argument for perturbations (limit curves in compact regions). This
completes `MoldAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
section
open _root_.Filter _root_.Set Ultra SmoothBranching.Frame Ultra.Frame Geometry Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ} {M : Mold} {R : Ref a}

/-! ## Scalar clip and windows -/

structure LimitClip (M : Mold) (K : ℝ) : Prop where
  nn : 0 ≤ K
  bound (x : ℝ) (hx : 0 ≤ x) :
    |deriv M.clip x * x / M.clip x| ≤ K

lemma cd_clip (M : Mold) : ContDiff ℝ 1 M.clip :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const _).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

lemma clip_deriv_lo (p : 0 < M.d₀) {x : ℝ} (hx : x ≤ M.d₀) :
    deriv M.clip x = 1 := by
  have e : HasDerivWithinAt M.clip 1 (Iic x) x :=
    (hasDerivAt_id x).hasDerivWithinAt.congr
      (fun _ h => Mold.clip_eq_small p (le_trans h hx)) (Mold.clip_eq_small p hx)
  have h := ((cd_clip M).differentiable one_ne_zero x).hasDerivAt
  rw [← h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)]
  exact e.derivWithin (uniqueDiffWithinAt_Iic _)

lemma derivative_plateau {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y = c) : deriv f x = 0 :=
  ((hasDerivAt_const x c).congr_of_eventuallyEq h).deriv

lemma limit_clip (p : 0 < M.d₀) : ∃ K, LimitClip M K := by
  have cd := cd_clip M
  have nz (x : ℝ) (hx : 0 < x) : 0 < M.clip x :=
    (lt_min hx (by positivity)).trans_le (Mold.clip_mem p x).1
  have con : ContinuousOn (fun x => |deriv M.clip x * x / M.clip x|)
      (Icc M.d₀ (2 * M.d₀)) :=
    ((((cd.continuous_deriv le_rfl).mul continuous_id).continuousOn).div
      cd.continuous.continuousOn (fun x hx => (nz x (p.trans_le hx.1)).ne')).abs
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn con).bddAbove
  refine ⟨max 1 K, (zero_le_one.trans (le_max_left ..)), fun x hx => ?_⟩
  by_cases lo : x ≤ M.d₀
  · rw [clip_deriv_lo p lo, Mold.clip_eq_small p lo, one_mul]
    refine le_trans ?_ (le_max_left ..)
    rcases hx.eq_or_lt with rfl|pos
    · simp
    · simp [pos.ne']
  rcases lt_or_ge (2 * M.d₀) x with hi|hi
  · rw [derivative_plateau ((lt_mem_nhds hi).mono (fun _ hy => Mold.clip_eq_large p hy.le)),
      zero_mul, zero_div, abs_zero]
    exact zero_le_one.trans (le_max_left ..)
  exact le_trans (hK ⟨x, ⟨le_of_not_ge lo, hi⟩, rfl⟩) (le_max_right ..)

def spin (n : Mold.Shape) (z : ℝ) := z * deriv n.win z

lemma spinBound (n : Mold.Shape) : BddAbove (range (fun z => |spin n z|)) := by
  have c : Continuous (fun z => |spin n z|) :=
    (continuous_id.mul (n.win_smooth.continuous_deriv (by simp))).abs
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := 0) (b := 8)).image c).bddAbove
  have k0 : 0 ≤ K := (abs_nonneg _).trans (hK ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  refine ⟨K, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases lt_or_ge z 0 with lo|lo
  · have e : ∀ᶠ y in 𝓝 z, n.win y = n.win z := by
      filter_upwards [gt_mem_nhds lo] with y hy
      cases n
      · rw [Mold.Shape.tip_win_one (by linarith), Mold.Shape.tip_win_one (by linarith)]
      · rw [Mold.Shape.ring_win_zero (by linarith), Mold.Shape.ring_win_zero (by linarith)]
    simpa [spin, derivative_plateau e] using k0
  rcases lt_or_ge 8 z with hi|hi
  · have e := (lt_mem_nhds hi).mono (fun _ h => n.win_zero h.le)
    simpa [spin, derivative_plateau e] using k0
  exact hK ⟨z, ⟨lo, hi⟩, rfl⟩

lemma shear_bound {A : ℝ} (h : |A| ≤ M.Z) (n : Mold.Shape) (z : ℝ) :
    |A * spin n z| ≤ M.maxShear := by
  have bd (f : Mold.Shape → ℝ) : BddAbove (range f) := by
    refine ⟨max (f .tip) (f .ring), ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n
    · exact le_max_left ..
    · exact le_max_right ..
  have e : |spin n z| ≤ ⨆ n : Mold.Shape, ⨆ z, |spin n z| :=
    (le_ciSup (spinBound n) z).trans (le_ciSup (bd (fun n => ⨆ z, |spin n z|)) n)
  rw [abs_mul]
  exact mul_le_mul h (e.trans (le_add_of_nonneg_left zero_le_one))
    (abs_nonneg _) ((abs_nonneg _).trans h)

/-! ## Dip calculus -/

structure Dip where
  w : ℝ
  l : ℝ
  n : Mold.Shape
  d : ℝ → ℝ

namespace Dip

variable (i : Dip) (M : Mold) (c : View)

def amp := M.hi + i.w - i.l

def rate (t : ℝ) := deriv i.d t / i.d t

def b (t z : ℝ) :=
  M.hi + i.w - M.drop i.w i.l i.n (i.d t) z

def τ (t z : ℝ) := i.amp M * spin i.n (z / i.d t)

def bar (t z : ℝ) := M.bar i.w i.l i.n (i.d t) z

def test (x : V 4) := c.v x - i.bar M (x 0) (c.ρ x)

def slope (x v : V 4) :=
  let z := c.ρ x
  let t := x 0
  M.normal c (i.b M t z) (i.τ M t z) x ⬝ᵥ v + v 0 * (i.τ M t z * (c.r.κ - i.rate t) * z)

structure Good (K : ℝ) : Prop where
  hw : |i.w| ≤ 2
  hl : |i.l - M.lo| ≤ 2
  size (t) : i.d t ∈ Icc 0 (2 * M.d₀)
  sign : i.d = 0 ∨ ∀ t, 0 < i.d t
  diff : Differentiable ℝ i.d
  speed (t) : |i.rate t| ≤ |c.r.κ| * K

variable {i M c} {K : ℝ} {u w l p d : ℝ} {n : Mold.Shape}

lemma fixed (k : LimitClip M K) (hw : |w| ≤ 2) (hl : |l - M.lo| ≤ 2)
    (hd : d ∈ Icc 0 (2 * M.d₀)) :
    Good ⟨w, l, n, fun _ => d⟩ M c K := by
  refine ⟨hw, hl, fun _ => hd, ?_, differentiable_const _, fun t => ?_⟩
  · rcases hd.1.eq_or_lt with rfl|h
    · exact .inl rfl
    · exact .inr fun _ => h
  simpa [rate] using mul_nonneg (abs_nonneg c.r.κ) k.nn

def moving (M : Mold) (c : View) (w l : ℝ) (n : Mold.Shape) (p : ℝ) : Dip :=
  ⟨w, l, n, M.scale c p⟩

lemma deriv_scale (t : ℝ) :
    HasDerivAt (M.scale c p)
      (let z := p * Real.exp (c.r.κ * t); deriv M.clip z * (z * c.r.κ)) t :=
  ((cd_clip M).differentiable one_ne_zero _).hasDerivAt.comp t
    ((((hasDerivAt_id' t).const_mul c.r.κ).exp.const_mul p).congr_deriv
      (by rw [mul_one, mul_assoc]))

lemma moving_good (b : M.Built R) (k : LimitClip M K)
    (hw : |w| ≤ 2) (hl : |l - M.lo| ≤ 2) (hp : 0 ≤ p) :
    Good (moving M c w l n p) M c K := by
  refine ⟨hw, hl, b.scale_mem c hp, ?_, fun t => (deriv_scale t).differentiableAt, ?_⟩
  · rcases hp.eq_or_lt with rfl|h
    · exact .inl (funext (M.scale_zero c))
    · exact .inr fun t =>
        (lt_min (mul_pos h (Real.exp_pos _))
          (mul_pos (by norm_num) b.pos)).trans_le (Mold.clip_mem b.pos _).1
  · intro t
    change |deriv (M.scale c p) t / _| ≤ _
    rw [(deriv_scale t).deriv]
    dsimp only [moving, Mold.scale]
    rw [← mul_assoc, mul_comm _ c.r.κ, mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (k.bound _ (mul_nonneg hp (Real.exp_pos _).le))
      (abs_nonneg _)

def Accurate (i : Dip) (c : View) (t : ℝ) := i.d t = 0 ∨ i.rate t = c.r.κ

lemma moving_accurate (b : M.Built R) {t : ℝ}
    (h : p * Real.exp (c.r.κ * t) ≤ M.d₀) :
    (moving M c w l n p).Accurate c t := by
  change M.scale c p t = 0 ∨ deriv (M.scale c p) t / M.scale c p t = c.r.κ
  rw [(deriv_scale t).deriv, b.scale_eq h]
  refine or_iff_not_imp_left.mpr fun hn => ?_
  dsimp only
  rw [clip_deriv_lo b.pos h, one_mul, mul_div_cancel_left₀ _ hn]

lemma tau_zero {t : ℝ} (h : i.d t = 0) (z : ℝ) : i.τ M t z = 0 := by
  simp [τ, spin, h]

lemma slope_eq {x : V 4} (h : i.Accurate c (x 0)) (v : V 4) :
    i.slope M c x v =
      M.normal c (i.b M (x 0) (c.ρ x)) (i.τ M (x 0) (c.ρ x)) x ⬝ᵥ v := by
  rcases h with h|h
  · simp [slope, tau_zero h]
  · simp [slope, h]

namespace Good

variable (g : i.Good M c K)
include g

lemma level (build : M.Built R) : i.l ≤ M.hi + i.w := build.level_le g.hw g.hl

lemma b_range (build : M.Built R) (t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    i.b M t z ∈ Icc (M.lo - 2) (M.hi + 2) := by
  have h := Mold.drop_mem (g.level build) i.n (i.d t) hz
  unfold b
  constructor
  · rarith [(abs_le.mp g.hl).1, h.2]
  · rarith [(abs_le.mp g.hw).2, h.1]

lemma shear (build : M.Built R) (t z : ℝ) : |i.τ M t z| ≤ M.maxShear := by
  apply shear_bound
  rw [amp, abs_of_nonneg (sub_nonneg.mpr (g.level build)), Mold.Z]
  rarith [(abs_le.mp g.hw).2, (abs_le.mp g.hl).1]

lemma cont_b : Continuous (Function.uncurry (i.b M)) := by
  unfold Function.uncurry b Mold.drop
  rcases g.sign with off|pos
  · simp [off, continuous_const]
  simp only [fun t => (pos t).not_ge, ↓reduceIte]
  exact continuous_const.sub (continuous_const.mul (i.n.win_smooth.continuous.comp
    (continuous_snd.div (g.diff.continuous.comp continuous_fst) (fun _ => (pos _).ne'))))

lemma cont_test {x : V 4} (hc : DifferentiableAt ℝ c.coord x)
    (hw : c.r.Weights) (hδ : 0 < M.δ) :
    ContinuousAt (i.test M c) x :=
  let hd := (diff_ρ hc hw).continuousAt
  (diff_v hc).continuousAt.sub (hd.mul ((g.cont_b.continuousAt.comp
    ((continuousAt_apply 0 x).prodMk hd)).sub (hd.rpow continuousAt_const (.inr hδ))))

variable {z t : ℝ → ℝ} {z' t' s : ℝ}

lemma deriv_b (hz : HasDerivAt z z' s) (ht : HasDerivAt t t' s) :
    ∃ B, HasDerivAt (fun u => i.b M (t u) (z u)) B s ∧
      z s * B = -(z' - t' * i.rate (t s) * z s) * i.τ M (t s) (z s) := by
  unfold b Mold.drop
  rcases g.sign with off|pos
  · refine ⟨0, ?_, by simp [tau_zero (show i.d (t s) = 0 by simp [off])]⟩
    simpa [off] using hasDerivAt_const s (M.hi + i.w)
  simp only [fun v => (pos v).not_ge, ↓reduceIte]
  have d := (g.diff _).hasDerivAt.comp s ht
  have wd := i.n.win_smooth.differentiable (by simp)
  refine ⟨_, (hasDerivAt_const s _).sub
    (((wd _).hasDerivAt.comp _ (hz.div d (pos _).ne')).const_mul _), ?_⟩
  simp only [τ, amp, rate, spin, Function.comp_apply, Pi.div_apply]
  field_simp [(pos (t s)).ne']
  rarith

lemma deriv_bar (hz : HasDerivAt z z' s) (ht : HasDerivAt t t' s)
    (nn : ∀ s, 0 ≤ z s) (hδ : 0 < M.δ) :
    HasDerivAt (fun u => i.bar M (t u) (z u))
      (z' * (i.b M (t s) (z s) - (1 + M.δ) * z s ^ M.δ) -
        (z' - t' * i.rate (t s) * z s) * i.τ M (t s) (z s)) s := by
  obtain ⟨_, db, e⟩ := g.deriv_b hz ht
  have p : 1 ≤ 1 + M.δ := by rarith [hδ]
  have d := (hz.mul db).sub (hz.rpow_const (.inr p))
  rw [add_sub_cancel_left] at d
  refine (d.congr_deriv (by rarith [e])).congr_of_eventuallyEq (.of_forall ?_)
  intro u
  change z u * (i.b M _ _ - z u ^ M.δ) = _ - z u ^ (1 + M.δ)
  rw [Real.rpow_add_of_nonneg (nn u) zero_le_one hδ.le, Real.rpow_one, mul_sub]
  rfl

lemma deriv_test {x : V 4} (hc : DifferentiableAt ℝ c.coord x)
    (hw : c.r.Weights) (hδ : 0 < M.δ)
    {f : ℝ → V 4} {v : V 4} (h : HasDerivAt f v s) (hx : f s = x) :
    HasDerivAt (i.test M c ∘ f) (i.slope M c x v) s := by
  subst x
  have dv := (diff_v hc).hasFDerivAt.comp_hasDerivAt s h
  have dz := (diff_ρ hc hw).hasFDerivAt.comp_hasDerivAt s h
  refine (dv.sub (g.deriv_bar dz (hasDerivAt_pi.mp h 0)
    (fun _ => hw.rho_nonneg _) hδ)).congr_deriv ?_
  simp only [Function.comp_apply, slope, normal_dot]
  rarith

end Good
end Dip

/-! ## Strict tests and uniform margins -/

@[mk_iff] structure Here (M : Mold) (c : View) (K ε : ℝ) (x : V 4) : Prop where
  diff : DifferentiableAt ℝ c.coord x
  patch : ‖c.coord x‖ ≤ M.rad → c.ρ x < 1
  edge : ‖c.coord x‖ = M.rad → M.f x ≤ 2 →
    c.v x < c.ρ x * (M.hi - 2 - c.ρ x ^ M.δ)
  box : c.coord x ∈ M.box c → ‖c.coord x‖ < M.rad ∧ M.f x < -2
  tiny : ‖c.coord x‖ ≤ ε → c.ρ x < M.R ∧ -(M.R * M.Z) < c.v x
  inward : |M.f x| ≤ 2 → ∀ v, ‖v + tx 0 (sp x)‖ ≤ 2 * ε →
    grad M.f x ⬝ᵥ v < 0
  dip : ‖c.coord x‖ ≤ M.rad → ∀ i : Dip, i.Good M c K →
    ∀ v, ‖v + tx 0 (sp x)‖ ≤ 2 * ε → i.slope M c x v < 0

structure Tests (M : Mold) (R : Ref a) (c : View) (K ε : ℝ) : Prop where
  built : M.Built R
  clip : LimitClip M K
  pos : 0 < ε
  half : ε ≤ 0.5
  small : ε ≤ M.rad
  box : Boxed M a c.r
  here {x} : x ∈ R.chamber → Here M c K ε x

variable {K : ℝ}

section
variable {x₀ : V 4} {x v : Hy (V 4)} {c : Hy View} {ε : Hy ℝ}

lemma nearBound {E : Type} [SeminormedAddCommGroup E] {y : Hy E}
    (he : Near (𝓝 0) ε) (hy : Ev (‖y‖ ≤ ε)) : Near (𝓝 0) y :=
  squeeze_zero_norm' hy he

lemma Echo.vec (h : Echo R x₀ x) (he : Near (𝓝 0) ε)
    (hv : Ev (‖v + tx 0 (sp x)‖ ≤ 2 * ε)) :
    Near (𝓝 (-tx 0 (sp x₀))) v := by
  have hv := nearBound (ε := 2 * ε) (by simpa using (Near.const 2).mul he) hv
  simpa using hv.sub (h.space.map_nhds (f := tx 0) (continuousAt_const.tx continuousAt_id))

lemma nearSeek {y p : Hy ℝ} {p₀ : ℝ} (hp : Near (𝓝 p₀) p)
    (hy : Ev (|y| ≤ p)) : ∃ y₀, Near (𝓝 y₀) y := by
  have e := hp.ev_lt (.const _) (lt_add_one p₀)
  obtain ⟨y₀, -, h⟩ := isCompact_Icc.exists_near ((ev_and.mpr ⟨hy, e⟩).mono fun h =>
    abs_le.mp (h.1.trans h.2.le))
  exact ⟨_, h⟩

lemma nearDot {y₀ : V 4} (hx : Near (𝓝 x₀) x) (hv : Near (𝓝 y₀) v) :
    Near (𝓝 (x₀ ⬝ᵥ y₀)) (x ⬝ᵥ v) :=
  hx.tendsto.dotProduct hv.tendsto

lemma Sight.dip (h : Sight R c x₀ x) (b : M.Built R)
    (hx : ‖R.view.coord x₀‖ ≤ M.rad)
    {i : Hy Dip} (hi : Ev (i.Good M c K))
    (hv : Near (𝓝 (-tx 0 (sp x₀))) v) : Ev (i.slope M c x v < 0) := by
  have kp : Near (𝓝 R.r.κ) c.r.κ := h.rates.fst
  have vw := h.rates.ev (weights b.ok).eventually
  have nn : Ev (0 ≤ c.ρ x) := vw.mono fun h => h.rho_nonneg _
  obtain ⟨B, hB, hb⟩ := isCompact_Icc.exists_near
    ((ev_and.mpr ⟨hi, nn⟩).mono fun g => g.1.b_range b (x 0) g.2)
  obtain ⟨T, hT, ht⟩ := isCompact_Icc.exists_near
    (hi.mono fun g => abs_le.mp (g.shear b (x 0) (c.ρ x)))
  obtain ⟨p, hp⟩ := nearSeek (kp.norm.mul (.const K)) (hi.mono fun g => g.speed (x 0))
  have hn := h.normal (boxed b).δ_pos hb ht
  exact ((nearDot hn hv).add ((hv.apply 0).mul
    ((ht.mul (kp.sub hp)).mul h.ρ.val))).ev_lt (.const _) (by
      simpa [dot_tx] using b.radial hx hB (abs_le.mpr hT))

lemma Sight.here (h : Sight R c x₀ x) (b : M.Built R) (he : Near (𝓝 0) ε) :
    Ev (Here M c K ε x) := by
  have f := h.cap b
  simp only [here_iff, ev_and]
  refine ⟨h.coord.diff, ev_imp.mpr fun p => (ev_and.mp (h.patch b p)).2,
    ev_imp.mpr fun p => ev_imp.mpr fun q =>
      h.edge b ((h.coord.val.norm.congr p).unique (.const _)) (f.val.le (.const _) q),
    ev_imp.mpr (h.box b), ev_imp.mpr fun p => ?_, ?_, ?_⟩
  · have z := norm_le_zero_iff.mp (h.coord.val.norm.le he p)
    have r := (boxed b).small.1
    exact ev_and.mpr ⟨h.ρ.val.ev_lt (.const _) (by simpa [View.ρ, z] using r),
      (Near.const _).ev_lt h.v.val (by simpa [View.v, z] using mul_pos r (boxed b).z_pos)⟩
  · exact ev_imp.mpr fun p => ev_forall.mpr fun _ => ev_imp.mpr fun hv =>
      (nearDot f.near_grad (h.vec he hv)).ev_lt (.const _) (by
        simpa [dot_tx] using b.cap_radial _ (f.val.norm.le (.const _) p))
  · exact ev_imp.mpr fun p => ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hv =>
        h.dip b (h.patch₀ b p).1 hi (h.vec he hv)

def Gap (R : Ref a) (d : View) (η : ℝ) :=
  ‖d.r - R.r‖ ≤ η ∧ ∀ x ∈ R.chamber,
    DifferentiableAt ℝ d.coord x ∧ ‖d.coord x - R.view.coord x‖ ≤ η ∧
    ‖fderiv ℝ d.coord x - fderiv ℝ R.view.coord x‖ ≤ η

lemma tiny_of_le (he : Near (𝓝 0) ε) {E : Type} [SeminormedAddCommGroup E] {y : Hy E}
    (hy : Ev (‖y‖ ≤ ε)) : ‖y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (nearBound he hy).norm)

lemma close_of_gap (he : Near (𝓝 0) ε) (h : Ev (Gap R c ε)) : Close R c := by
  simp only [Gap, ev_and, ev_forall, ev_imp] at h
  exact ⟨tiny_of_le he h.1, fun x hx => (h.2 x hx).1, fun x hx => tiny_of_le he (h.2 x hx).2.1,
    fun x hx => tiny_of_le he (h.2 x hx).2.2⟩

lemma gap (hc : Close R c) {η : ℝ} (he : 0 < η) : Ev (Gap R c η) := by
  have g {y : Hy ℝ} (hy : y ≺ 1) : Ev (y ≤ η) :=
    ((near_zero_iff.mpr hy).ev_lt (.const _) he).mono fun h => h.le
  simp only [Gap, ev_and, ev_forall, ev_imp]
  exact ⟨g hc.rates, fun x hx => ⟨hc.diff x hx, g (hc.value x hx), g (hc.derivative x hx)⟩⟩

lemma tests_exist [ReadingAPI] (b : M.Built R) :
    ∃ K ε, 0 < ε ∧ ∀ c : Hy View, Close R c → Ev (Tests M R c K ε) := by
  obtain ⟨K, k⟩ := limit_clip b.pos
  have t : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ d, Gap R d ε → Tests M R d K ε := by
    refine eventually_iff_near.mpr fun ε h => ev_forall.mpr fun d => ev_imp.mpr fun hg => ?_
    have e := h.mono nhdsWithin_le_nhds
    have p := h.ev self_mem_nhdsWithin
    have c := close_of_gap e hg
    have data : Ev (∀ x ∈ R.chamber, Here M d K ε x) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      obtain ⟨_, n⟩ := echo b.ok hx
      exact (n.sight hx c).here b e
    filter_upwards [p, e.ev_lt (.const 0.5) (by norm_num),
      e.ev_lt (.const _) b.rad_pos, boxed_close b c, data] with _ p s r t u
    exact ⟨b, k, p, s.le, r.le, t, fun {_} => u _⟩
  obtain ⟨ε, p, t⟩ := (eventually_mem_nhdsWithin.and t).exists
  exact ⟨K, ε, p, fun _ hc => (gap hc p).mono fun h => t _ h⟩
end

/-! ## Crossing strict boundaries -/

/-- Strict and weak versions of a domain. -/
structure Cut where
  U : Set (V 4)
  W : Set (V 4)
  sub : U ⊆ W

namespace Cut

structure Loc (A : Cut) (x : V 4) : Prop where
  inside : x ∈ A.U → A.U ∈ 𝓝 x
  outside : x ∉ A.W → (A.W)ᶜ ∈ 𝓝 x

/-- At a point in the weak domain, every arc with velocity v
goes into the strict domain; at a boundary point, it comes
from strictly outside. -/
def Cross (A : Cut) (x v : V 4) :=
  ∀ {f : ℝ → V 4} {s}, HasDerivAt f v s → f s = x →
    (∀ᶠ t in 𝓝[>] s, f t ∈ A.U) ∧
    (x ∉ A.U → ∀ᶠ t in 𝓝[<] s, f t ∉ A.W)

def meet (A B : Cut) : Cut :=
  ⟨A.U ∩ B.U, A.W ∩ B.W, inter_subset_inter A.sub B.sub⟩

variable {A B : Cut} {x v : V 4}

lemma Loc.meet (a : A.Loc x) (b : x ∈ A.W → B.Loc x) : (A.meet B).Loc x := by
  refine ⟨fun h => inter_mem (a.inside h.1) ((b (A.sub h.1)).inside h.2), fun h => ?_⟩
  by_cases hx : x ∈ A.W
  · exact mem_of_superset ((b hx).outside fun h' => h ⟨hx, h'⟩) (fun _ h hh => h hh.2)
  exact mem_of_superset (a.outside hx) (fun _ h hh => h hh.1)

lemma Cross.meet (a : A.Cross x v) (b : B.Cross x v) : (A.meet B).Cross x v := by
  intro f s d e
  refine ⟨(a d e).1.and (b d e).1, fun h => ?_⟩
  by_cases hx : x ∈ A.U
  · exact ((b d e).2 fun z => h ⟨hx, z⟩).mono fun _ hy h => hy h.2
  exact ((a d e).2 hx).mono fun _ hy h => hy h.1

lemma Loc.cross (a : A.Loc x) (hx : x ∈ A.U) : A.Cross x v := by
  rintro f s d rfl
  exact ⟨d.continuousAt.continuousWithinAt (a.inside hx), fun h => (h hx).elim⟩

lemma cross_scalar {F : V 4 → ℝ} {d : ℝ} (hd : d < 0)
    (u : ∀ y, F y < F x → y ∈ A.U)
    (w : ∀ᶠ y in 𝓝 x, F x < F y → y ∉ A.W)
    (der : ∀ {f : ℝ → V 4} {s}, HasDerivAt f v s → f s = x → HasDerivAt (F ∘ f) d s) :
    A.Cross x v := by
  rintro f s h rfl
  have e := (der h rfl).tendsto_slope.eventually (gt_mem_nhds hd)
  simp only [slope_def_field, Function.comp_apply] at e
  constructor
  · filter_upwards [e.filter_mono (nhdsGT_le_nhdsNE s), eventually_mem_nhdsWithin] with t p ht
    rw [div_lt_iff₀ (sub_pos.mpr ht), zero_mul] at p
    exact u _ (sub_neg.mp p)
  · intro _
    filter_upwards [e.filter_mono (nhdsLT_le_nhdsNE s), eventually_mem_nhdsWithin,
      h.continuousAt.continuousWithinAt.tendsto.eventually w] with t p ht hw
    rw [div_lt_iff_of_neg (sub_neg.mpr ht), zero_mul] at p
    exact hw (sub_pos.mp p)

structure Inward (A : Cut) (ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 0.5
  loc (x : V 4) : A.Loc x
  small (x : V 4) : x ∈ A.W → rad (sp x) ≤ 0.25
  cross (x : V 4) : x ∈ A.W → ∀ v, ‖v + tx 0 (sp x)‖ ≤ 2 * ε → A.Cross x v

lemma segment (x v : V 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

namespace Inward

variable {ε : ℝ} (g : A.Inward ε)
include g

lemma isOpen : IsOpen A.U :=
  isOpen_iff_mem_nhds.mpr fun x h => (g.loc x).inside h

lemma isClosed : IsClosed A.W :=
  isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x h => (g.loc x).outside h

lemma leave (hx : x ∈ A.W) :
    A.Cross x (-tx 0 (sp x)) :=
  g.cross x hx _ (by simpa using g.pos.le)

lemma dense : closure A.U = A.W := by
  apply Subset.antisymm (closure_minimal A.sub g.isClosed)
  intro x hx
  have d := segment x (-tx 0 (sp x)) 0
  simpa using mem_closure_of_tendsto d.continuousAt.continuousWithinAt
    (g.leave hx d (by simp)).1

lemma regular : interior (closure A.U) = A.U := by
  rw [g.dense]
  refine Subset.antisymm ?_ (interior_maximal A.sub g.isOpen)
  intro x hx
  by_contra h
  have d := segment x (-tx 0 (sp x)) 0
  have n := (g.leave (interior_subset hx) d (by simp)).2 h
  have p : ∀ᶠ t in 𝓝[<] (0:ℝ), x + t • -tx 0 (sp x) ∈ A.W :=
    d.continuousAt.continuousWithinAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
  exact p.frequently n

lemma offset (hx : x ∈ A.W) (hv : ‖v + tx 0 (sp x)‖ ≤ ε)
    {s : ℝ} (hs : s ∈ Icc 0 ε) :
    ‖v + tx 0 (sp (x + s • v))‖ ≤ 2 * ε := by
  have hx' : ‖tx 0 (sp x)‖ ≤ 0.25 := by
    rw [norm_tx, norm_zero]
    exact max_le (by norm_num) ((norm_le_rad _).trans (g.small _ hx))
  have vv : ‖v‖ ≤ 1 := by
    have n := norm_sub_le (v + tx 0 (sp x)) (tx 0 (sp x))
    rw [add_sub_cancel_right] at n
    exact n.trans ((add_le_add (hv.trans g.half) hx').trans (by norm_num))
  have e := tx_add 0 0 (sp x) (sp (s • v))
  rw [add_zero] at e
  rw [sp_add, e, ← add_assoc, two_mul]
  refine (norm_add_le _ _).trans (add_le_add hv ?_)
  rw [norm_tx, norm_zero]
  refine max_le g.pos.le ((norm_sp_le _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 vv).trans hs.2

lemma roomy : Roomy ε A.U := by
  refine ⟨g.isOpen, fun {x} hx => g.small _ (g.dense ▸ hx), ?_⟩
  intro x hx v hv t ht
  rw [g.dense] at hx
  let f (s : ℝ) := x + s • v
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr fun s => (segment x v s).continuousAt
  have edge {s : ℝ} (hs : s ∈ Icc 0 ε) (hw : f s ∈ A.W) :=
    g.cross _ hw _ (g.offset hx hv hs) (segment x v s) rfl
  have all : Icc 0 ε ⊆ f ⁻¹' A.W :=
    ((g.isClosed.preimage cf).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (by simpa [f]) (fun _ h =>
        (edge (Ico_subset_Icc_self h.2) h.1).1.mono fun _ hu => A.sub hu)
  by_contra hn
  have p : ∀ᶠ s in 𝓝[<] t, f s ∈ A.W := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact all ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have h := Ioc_subset_Icc_self ht
  exact p.frequently ((edge h (all h)).2 hn)

end Inward
end Cut

/-! ## Geometry for all shapes -/

def cap (M : Mold) (u : ℝ) : Cut :=
  ⟨M.cap u, {x | M.f x ≤ u}, fun x h => le_of_lt (show M.f x < u from h)⟩

def lid (M : Mold) (c : View) (i : Dip) : Cut where
  U := {x | ‖c.coord x‖ ≤ M.rad → c.v x < i.bar M (x 0) (c.ρ x)}
  W := {x | ‖c.coord x‖ ≤ M.rad → c.v x ≤ i.bar M (x 0) (c.ρ x)}
  sub := fun _ h p => (h p).le

def domain (M : Mold) (c : View) (i : Dip) (u : ℝ) : Cut :=
  (cap M u).meet (lid M c i)

lemma loc_cap (b : M.Built R) (u : ℝ) (x : V 4) :
    (cap M u).Loc x :=
  let h := b.smooth.continuous.continuousAt (x := x)
  ⟨fun hx => h (Iio_mem_nhds (show M.f x < u from hx)), fun hn =>
    (h.eventually (lt_mem_nhds (show u < M.f x from lt_of_not_ge hn))).mono fun _ hy => hy.not_ge⟩

namespace Tests
variable {c : View} {i : Dip} {x v : V 4} {u w ε : ℝ}

lemma cross_cap (b : M.Built R) (hx : M.f x ≤ u)
    (hd : M.f x = u → grad M.f x ⬝ᵥ v < 0) :
    (cap M u).Cross x v := by
  rcases hx.eq_or_lt with rfl|lt
  · refine Cut.cross_scalar (F := M.f) (hd rfl) ?_ ?_ ?_
    · exact fun _ h => h
    · exact .of_forall fun _ h => h.not_ge
    rintro _ _ e rfl
    rw [grad_dot]
    exact (b.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ e
  exact (loc_cap b u x).cross lt

variable (h : Tests M R c K ε)
include h

lemma mem (hu : |u| ≤ 2) (hx : M.f x ≤ u) : x ∈ R.chamber :=
  mem_ch.mpr (h.built.inside _ (hx.trans (abs_le.mp hu).2)).le

lemma inward_cap (hu : |u| ≤ 2) : (cap M u).Inward ε where
  pos := h.pos
  half := h.half
  loc := loc_cap h.built u
  small x hx := (mem_ch.mp (h.mem hu hx)).trans h.built.ok.small.le
  cross x hx v hv := cross_cap h.built hx fun e =>
    (h.here (h.mem hu hx)).inward (by rwa [e]) v hv

lemma weights : c.r.Weights := h.box.valid.weights
lemma nn (x : V 4) : 0 ≤ c.ρ x := h.weights.rho_nonneg _

variable (g : i.Good M c K)
include g

/-- At the edge of the patch, the lid test is strictly inactive even with the dip. -/
lemma edge (hx : M.f x ≤ 2) (e : ‖c.coord x‖ = M.rad) : i.test M c x < 0 := by
  have t := h.here (mem_ch.mpr (h.built.inside _ hx).le)
  let z := c.ρ x
  have nz : 0 ≤ z := h.nn x
  have hi : c.v x < z * (M.hi + i.w - z ^ M.δ) :=
    (t.edge e hx).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub (by rarith [(abs_le.mp g.hw).1]) le_rfl) nz)
  apply sub_neg.mpr
  rcases le_total (8 * i.d (x 0)) z with l|l
  · rw [Dip.bar, M.bar_large _ _ _ l]
    exact hi
  have small : z ≤ M.R := by
    have a := (g.size (x 0)).2
    unfold Mold.d₀ at a
    rarith [l, a, h.box.small.1]
  by_contra! low
  apply e.not_lt
  apply (t.box _).1
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, small⟩
  · refine le_trans ?_ ((Mold.le_bar (g.level h.built) _ _ nz).trans low)
    have p := Real.rpow_le_one nz (small.trans h.box.small.2.le) h.box.δ_pos.le
    have k : -M.Z ≤ i.l - z ^ M.δ := by rarith [h.box.z_lo, (abs_le.mp g.hl).1, p]
    rarith [nz * k, small * h.box.z_pos]
  · exact (hi.le.trans (h.box.bar_upper g.hw nz)).trans
      (mul_le_mul_of_nonneg_right small h.box.z_pos.le)

lemma touching (hx : M.f x ≤ 2) (hn : x ∉ (lid M c i).U) :
    ‖c.coord x‖ < M.rad ∧ 0 ≤ i.test M c x := by
  obtain ⟨p, w⟩ := Classical.not_imp.mp hn
  have n := sub_nonneg.mpr (le_of_not_gt w)
  exact ⟨p.lt_of_ne (fun e => (h.edge g hx e).not_ge n), n⟩

lemma loc_lid (hx : M.f x ≤ 2) : (lid M c i).Loc x := by
  have d := (h.here (mem_ch.mpr (h.built.inside _ hx).le)).diff
  have n := d.continuousAt.norm
  have t := g.cont_test d h.weights h.box.δ_pos
  constructor
  · intro hu
    rcases le_or_gt ‖c.coord x‖ M.rad with p|p
    · have a : i.test M c x < 0 := sub_neg.mpr (hu p)
      exact (t.eventually (gt_mem_nhds a)).mono fun _ hy _ => sub_neg.mp hy
    exact (n.eventually (lt_mem_nhds p)).mono fun _ hy q => (hy.not_ge q).elim
  · intro hn
    have p := (h.touching g hx fun u => hn ((lid ..).sub u)).1
    have a : 0 < i.test M c x := lt_of_not_ge fun e => hn fun _ => sub_nonpos.mp e
    exact ((n.eventually (gt_mem_nhds p)).and (t.eventually (lt_mem_nhds a))).mono fun _ hy u =>
      (sub_pos.mp hy.2).not_ge (u hy.1.le)

lemma cross_lid (hx : M.f x ≤ 2) (hw : x ∈ (lid M c i).W)
    (hd : ‖c.coord x‖ ≤ M.rad → i.test M c x = 0 → i.slope M c x v < 0) :
    (lid M c i).Cross x v := by
  by_cases hu : x ∈ (lid M c i).U
  · exact (h.loc_lid g hx).cross hu
  obtain ⟨p, n⟩ := h.touching g hx hu
  have e : i.test M c x = 0 := le_antisymm (sub_nonpos.mpr (hw p.le)) n
  have d := (h.here (mem_ch.mpr (h.built.inside _ hx).le)).diff
  refine Cut.cross_scalar (F := i.test M c) (hd p.le e) ?_ ?_ ?_
  · exact fun _ a _ => sub_neg.mp (a.trans_eq e)
  · exact (d.continuousAt.norm.eventually (gt_mem_nhds p)).mono fun _ py a w =>
      (sub_pos.mp (e.symm.trans_lt a)).not_ge (w py.le)
  · exact fun f ef => g.deriv_test d h.weights h.box.δ_pos f ef

lemma inward (hu : |u| ≤ 2) : (domain M c i u).Inward ε where
  pos := h.pos
  half := h.half
  loc x := (loc_cap h.built u x).meet fun hx =>
    h.loc_lid g (le_trans hx (abs_le.mp hu).2)
  small x hx := (h.inward_cap hu).small x hx.1
  cross x hx v hv := Cut.Cross.meet ((h.inward_cap hu).cross x hx.1 v hv)
    (h.cross_lid g (le_trans hx.1 (abs_le.mp hu).2) hx.2 fun p _ =>
      (h.here (h.mem hu hx.1)).dip p i g v hv)

lemma boundary (hu : |u| ≤ 2) :
    M.Boundary c u i.w i.l i.n i.d (domain M c i u).U ε :=
  have d := h.inward g hu
  ⟨d.roomy, fun _ => by rw [d.dense]; rfl, d.regular⟩

omit g

lemma boundaryD (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    M.Boundary c u w M.lo .tip (fun _ => 0) (M.D c u w) ε :=
  h.boundary (Dip.fixed h.clip hw (by simp) ⟨le_rfl, mul_nonneg (by norm_num) h.built.pos.le⟩)
    hu

lemma closedD (hu : |u| ≤ 2) (hw : |w| ≤ 2) (x : V 4) :
    x ∈ closure (M.D c u w) ↔ M.f x ≤ u ∧
      (‖c.coord x‖ ≤ M.rad → c.v x ≤ c.ρ x * (M.hi + w - c.ρ x ^ M.δ)) := by
  simp [(h.boundaryD hu hw).closed]

lemma fit : M.Fit R c ε where
  pos := h.pos
  built := h.built
  valid := h.box.core
  roomy_cap hu := (h.inward_cap hu).roomy
  closed_cap hu x := by
    change x ∈ closure (cap ..).U ↔ _
    rw [(h.inward_cap hu).dense]
    rfl
  dip hu hw hl hd := h.boundary (Dip.fixed h.clip hw hl hd) hu
  moving hu hw hl hp := h.boundary (Dip.moving_good h.built h.clip hw hl hp) hu
  roomy_D hu hw := (h.boundaryD hu hw).toRoomy
  closed_D := h.closedD
  nested {u w u' w' x} hu hw hu' hw' hx hn := by
    obtain ⟨hx, p⟩ := (h.closedD hu hw x).mp hx
    refine (M.mem_D ..).mpr ⟨hx.trans_lt hu', fun r => ?_⟩
    rcases (h.nn x).eq_or_lt with e|pos
    · have p := p r
      rw [← e, zero_mul] at p ⊢
      exact p.lt_of_ne fun n => hn (coord_zero_of_low h.weights e.ge n)
    · exact (p r).trans_lt (mul_lt_mul_of_pos_left (by rarith [hw']) pos)
  patch hx := (h.here hx).patch
  box_fits hx := (h.here hx).box
  box_of_sector := h.box.box_of_sector
  mem_of_sector hu hw _ hx hc := (M.mem_D ..).mpr
    ⟨((h.here hx).box (h.box.box_of_sector hw hc)).2.trans_le (abs_le.mp hu).1,
     fun _ => hc.2.2⟩
  sector_of_mem hu _ _ hx hc :=
    have q := (M.mem_D ..).mp hx
    have t := (h.here (h.mem hu (le_of_lt q.1))).tiny hc
    ⟨t.1, t.2, q.2 (hc.trans h.small)⟩

end Tests

section
variable [ReadingAPI]

lemma close (hr : R.OK) : Close R R.view := close_slot hr (close_slots hr)

lemma fits (b : M.Built R) :
    ∃ ε > 0, ∀ c : Hy View, Close R c → Ev (M.Fit R c ε) := by
  obtain ⟨_, _, p, t⟩ := tests_exist b
  exact ⟨_, p, fun _ h => (t _ h).mono fun q => q.fit⟩

lemma fit (b : M.Built R) : ∃ ε > 0, M.Fit R R.view ε := by
  obtain ⟨_, p, f⟩ := fits b
  exact ⟨_, p, ev_const.mp (f _ (close b.ok))⟩

lemma maps (b : M.Built R) {r : Hy Rates} {s : Hy (ℝ → Slot a)}
    (hs : CloseSlots R r s) : Ev (M.Maps R r s) := by
  have h : Ev (∀ x, (View.slot r s).coord x ∈ M.box (View.slot r s) → x ∈ R.chamber) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun p => ?_
    obtain ⟨_, w⟩ := echo_box_slot b hs p
    exact chamber b ((w.box b p).mono fun q => q.2.le.trans (by norm_num))
  obtain ⟨_, -, f⟩ := fits b
  have ok : Ev (∀ t, (s t).OK) := ev_forall.mpr (slot_ok_ev b.ok hs)
  filter_upwards [h, f _ (close_slot b.ok hs), ok] with _ h f ok
  have e (z) : (View.slot r s).coord (chart s z) = sp z := coord_X s r (ok _) _
  have m {z} (p : sp z ∈ M.box (View.slot r s)) := h (chart s z) (by rwa [e])
  exact ⟨ok, m, fun hu hw _ hz => f.mem_of_sector hu hw
    (m (f.box_of_sector hw hz.2)) (by rw [e]; exact hz.2)⟩

variable {c : Hy View} {x₀ : V 4} {x : Hy (V 4)} {u w : ℝ}

lemma Echo.persists (h : Echo R x₀ x) (b : M.Built R)
    (hu : |u| ≤ 2) (hw : |w| ≤ 2) (hc : Close R c) :
    (x₀ ∈ M.D R.view u w → Ev (x ∈ M.D c u w)) ∧
    (Ev (x ∈ closure (M.D c u w)) → x₀ ∈ closure (M.D R.view u w)) := by
  have f := (h.cap b).val
  have δ := (boxed b).δ_pos
  constructor
  · simp only [M.mem_D, ev_and, ev_imp]
    rintro ⟨hx, q⟩
    have p := f.ev_lt (.const u) hx
    have v := h.sight (chamber b (p.mono fun h => h.le.trans (abs_le.mp hu).2)) hc
    exact ⟨p, fun r => v.v.val.ev_lt (v.bar δ (.const _)) (q (v.patch₀ b r).1)⟩
  · intro hx
    obtain ⟨_, -, e⟩ := fits b
    have p := ((e _ hc).and hx).mono fun h => (h.1.closed_D hu hw _).mp h.2
    obtain ⟨p, q⟩ := ev_and.mp p
    have v := h.sight (chamber b (p.mono fun h => h.trans (abs_le.mp hu).2)) hc
    have a := f.le (.const _) p
    refine ((ev_const.mp (e _ (close b.ok))).closed_D hu hw x₀).mpr ⟨a, fun r => ?_⟩
    rcases r.lt_or_eq with lt|eq
    · exact v.v.val.le (v.bar δ (.const _)) (ev_imp.mp q
        ((v.coord.val.norm.ev_lt (.const _) lt).mono fun h => h.le))
    · exact (b.edge _ eq (a.trans (abs_le.mp hu).2)).le.trans
        (mul_le_mul_of_nonneg_left (by rarith [(abs_le.mp hw).1]) ((weights b.ok).rho_nonneg _))

lemma persists (b : M.Built R)
    (hu : |u| ≤ 2) (hw : |w| ≤ 2) (hc : Close R c) {k : Hy ℤ}
    (he : ‖x - (x₀ + tx (k * R.P) 0)‖ ≺ 1) :
    (x₀ ∈ M.D R.view u w → Ev (x ∈ M.D c u w)) ∧
    (Ev (x ∈ closure (M.D c u w)) → x₀ ∈ closure (M.D R.view u w)) := by
  have n : Echo R x₀ (x₀ + tx (k * R.P) 0) := ⟨b.ok, k, by simp [Near.const]⟩
  exact (n.more he).persists b hu hw hc

end

/-! ## Local outflow test -/

def Cut.Blocks (A : Cut) (g : Met) (x : V 4) :=
  ∀ v, (Cone.ofSlice (g x)).time v → A.Cross x (-v)

lemma reduce_frontier {A : Hy Cut} {g : Hy Met} {x : Hy (V 4)}
    (hx : Ev (x ∈ closure A.U))
    (h : Ev (x ∈ frontier A.U) → Ev (A.Blocks g x)) :
    Ev (PDE.PastStep g (closure A.U) x) := by
  filter_upwards [hx, ev_imp.mpr h] with _ hx b
  intro v p t
  have d := Cut.segment x (-v) 0
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • -v ∈ A.U := by
    by_cases hi : x ∈ interior A.U
    · exact d.continuousAt.continuousWithinAt (by simpa using mem_interior_iff_mem_nhds.mp hi)
    · exact (b ⟨hx, hi⟩ v ⟨t, p⟩ d (by simp)).1
  exact e.mono fun s hs => subset_closure (by simpa [sub_eq_add_neg] using hs)

variable {c : Hy View} {g : Hy Met} {x : Hy (V 4)} {u : Hy ℝ}

lemma cap_blocks (b : M.Built R) (hu : Ev (|u| ≤ 2)) (hx : Ev (M.f x ≤ u))
    (hg : Approx R g x) : Ev ((cap M u).Blocks g x) := by
  have hp : Ev (M.f x = u → (Cone.ofSlice (g x)).temporal (grad M.f x)) :=
    ev_imp.mpr fun he => temporal_approx b hg ((he.and hu).mono fun h => by rw [h.1]; exact h.2)
  have s := sliced b.ok (chamber b ((hx.and hu).mono fun h =>
    h.1.trans (abs_le.mp h.2).2)) hg
  filter_upwards [hx, hp, s] with _ hx hp s
  intro v hv
  exact Tests.cross_cap b hx fun e => by simpa using s.good.temporal_dot_pos (hp e) hv

lemma step_cap (b : M.Built R) (hu : Ev (|u| ≤ 2))
    (hx : Ev (x ∈ closure (M.cap u)))
    (hg : Ev (x ∈ frontier (M.cap u)) → Approx R g x) :
    Ev (PDE.PastStep g (closure (M.cap u)) x) := by
  refine reduce_frontier (A := cap M u) hx fun hf => cap_blocks b hu ?_ (hg hf)
  exact hx.mono fun h => closure_minimal ((cap M u).sub)
    (isClosed_le b.smooth.continuous continuous_const) h

def Dip.covector (i : Dip) (M : Mold) (d : View) (y : V 4) :=
  M.normal d (i.b M (y 0) (d.ρ y)) (i.τ M (y 0) (d.ρ y)) y

variable [InstantAPI] [ZoomAPI] [ReadingAPI]

lemma lid_blocks (b : M.Built R) (hc : Close R c)
    {ε : ℝ} (t : Ev (Tests M R c K ε)) (hx : Ev (M.f x ≤ 2))
    {i : Hy Dip} (hi : Ev (i.Good M c K)) (ha : Ev (i.Accurate c (x 0)))
    (hw : Ev (x ∈ (lid M c i).W)) (hg : Honed R c g x) :
    Ev ((lid M c i).Blocks g x) := by
  have m := chamber b hx
  have h : Ev (‖c.coord x‖ ≤ M.rad → i.test M c x = 0 →
      Faces c x (g x) (i.covector M c x)) :=
    ev_imp.mpr fun hp => ev_imp.mpr fun he =>
      faces b hc m hp hg
        ((hi.and t).mono fun h => h.1.b_range b _ (h.2.nn _))
        (hi.mono fun h => h.shear b _ _)
        (he.mono fun h => sub_eq_zero.mp h)
  filter_upwards [t, hi, ha, hx, m, hw, h, sliced b.ok m hg.toApprox] with _ t hi ha hx m hw h s
  intro v hv
  apply t.cross_lid hi hx hw
  intro p e
  rw [Dip.slope_eq ha, dotProduct_neg, neg_neg_iff_pos]
  refine s.good.mono_dot_pos (h p e).1 ?_ hv
  have a := (t.here m).dip p _ hi (-tx 0 (sp x)) (by simpa using t.pos.le)
  rw [Dip.slope_eq ha] at a
  intro z
  simp [z] at a

lemma step_moving (b : M.Built R) (hc : Close R c)
    {w l p : Hy ℝ} {n : Hy Mold.Shape} (hu : Ev (|u| ≤ 2)) (hw : Ev (|w| ≤ 2))
    (hl : Ev (|l - M.lo| ≤ 2)) (hp : Ev (0 ≤ p))
    (hd : Ev (p * Real.exp (c.r.κ * x 0) ≤ M.d₀))
    (hx : Ev (x ∈ closure (M.moving c u w l n p)))
    (hg : Ev (x ∈ frontier (M.moving c u w l n p)) → Honed R c g x) :
    Ev (PDE.PastStep g (closure (M.moving c u w l n p)) x) := by
  let i : Hy Dip := Dip.moving M c w l n p
  refine reduce_frontier (A := domain M c i u) hx fun hf => ?_
  obtain ⟨k, ε, -, e⟩ := tests_exist b
  have t := e c hc
  have hi : Ev (i.Good M c k) := by
    filter_upwards [t, hw, hl, hp] with _ t hw hl hp
    exact Dip.moving_good b t.clip hw hl hp
  have w : Ev (x ∈ (domain M c i u).W) := by
    filter_upwards [t, hi, hu, hx] with _ t hi hu hx
    rwa [← (t.inward hi hu).dense]
  have cap : Ev (M.f x ≤ u) := w.mono fun h => h.1
  have a := cap_blocks b hu cap (hg hf).toApprox
  have l := lid_blocks b hc t ((cap.and hu).mono fun h => h.1.trans (abs_le.mp h.2).2)
    hi (hd.mono fun h => Dip.moving_accurate b h) (w.mono fun h => h.2) (hg hf)
  exact (a.and l).mono fun h v hv => Cut.Cross.meet (h.1 v hv) (h.2 v hv)

lemma step_D (b : M.Built R) (hc : Close R c) {w : Hy ℝ}
    (hu : Ev (|u| ≤ 2)) (hw : Ev (|w| ≤ 2))
    (hx : Ev (x ∈ closure (M.D c u w)))
    (hg : Ev (x ∈ frontier (M.D c u w)) → Honed R c g x) :
    Ev (PDE.PastStep g (closure (M.D c u w)) x) := by
  have a := step_moving (g := g) (x := x) (l := M.lo) (n := .tip) (p := 0) b hc hu hw
    (ev_const.mpr (by simp)) (ev_const.mpr le_rfl)
    (.of_forall (by intro; simpa using b.pos.le))
  simp only [Mold.moving_zero] at a
  exact a hx hg

end

section

/-! ## Past domains -/

open _root_.Filter _root_.Set Ultra SmoothBranching.Frame Ultra.Frame Geometry Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ} {M : Mold} {R : Ref a}

def locus (g : Met) := {x | Regular g x}

lemma locus_regular (g : Met) : (Lor.ofSlice g).Regular 1 (locus g) :=
  Lor.regular_ofSlice (fun _ h => Regular.sliced h)
    (isOpen_iff_mem_nhds.mpr fun _ h => Regular.eventually h)
    (fun _ h => ((Regular.cd h).of_le (by decide)).contDiffWithinAt)

lemma past_of_step [Lor.PathTheory] [Lor.PushAPI] {g : Met} {D : Set (V 4)}
    (hd : interior (closure D) = D)
    (s : ∀ x ∈ closure D, Regular g x ∧ PDE.PastStep g (closure D) x) :
    (Lor.ofSlice g).PastSet univ D := by
  have r := locus_regular g
  have p := Lor.pastSet_of_pastStep_closure r hd fun x hx => (s x hx.2).2
  obtain ⟨W, o, b, e⟩ := normal_exists_closure_subset isClosed_closure r.isOpen
    (fun x hx => (s x hx).1)
  intro x y h hy
  rcases h.reverse.exit_or o (b (subset_closure hy)) with a|⟨z, f, a, -⟩
  · have k := a.reverse
    rw [Lor.reverse_reverse] at k
    exact p (k.mono fun _ hx => e (subset_closure hx.2)) hy
  · have k := a.reverse
    rw [Lor.reverse_reverse] at k
    have hz := b (subset_closure (p (k.mono fun _ hx => e hx.2) hy))
    exact (f.2 (o.interior_eq.symm ▸ hz)).elim

section
variable [Lor.PathTheory] [Lor.PushAPI]
variable [InstantAPI] [ZoomAPI] [ReadingAPI]

lemma past (b : M.Built R)
    {u w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
    {c : Hy View} (hc : Close R c) {g : Hy Met}
    (hg : ∀ x : Hy (V 4), Ev (x ∈ R.chamber) → Ev (Regular g x) ∧ Honed R c g x) :
    Ev ((Lor.ofSlice g).PastSet univ (M.D c u w)) := by
  obtain ⟨_, _, _, t⟩ := tests_exist b
  have s := t c hc
  have p : Ev (∀ x ∈ closure (M.D c u w), Regular g x ∧
      PDE.PastStep g (closure (M.D c u w)) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have a := hg x ((s.and hx).mono fun h => h.1.mem hu ((h.1.closedD hu hw _).mp h.2).1)
    exact ev_and.mpr ⟨a.1, step_D b hc (ev_const.mpr hu) (ev_const.mpr hw) hx fun _ => a.2⟩
  exact (s.and p).mono fun h => past_of_step (h.1.boundaryD hu hw).interior_closure h.2

lemma past_D (b : M.Built R) {u w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    (Lor.ofSlice R.g).PastSet univ (M.D R.view u w) :=
  ev_const.mp (past b hu hw (close b.ok) fun _ hx =>
    ⟨hx.mono (fun h => regular b.ok h), honed_self b.ok hx⟩)
end

/-! ## Persistence of exterior escape time

Limit argument for possibly discontinuous approximating conefields.
We give the short causal-path compactness argument here. The standard
part of a hyperpath segment in a compact piece defines an ordered trace
satisfying every strict temporal test, hence factors through slicing
time to give a genuine causal curve. (We take standard part modulo
echoes as usual.)
-/

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

def now (x : V 4) := x 0

section
variable {L : Lor (flat 4)} {x : V 4} {f q : V 4 → ℝ}

lemma action (v : V 4) :
    (jac (flat 4) line f x *ᵥ v) 0 = fderiv ℝ f x v := by rw [jac_mulVec]; rfl

lemma test_iff : L.TemporalAt f x ↔
    ContDiffAt ℝ 1 f x ∧ (L.cone x).temporal (grad f x) :=
  ⟨fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mp h.cdAt,
      fun v hv n => by rw [grad_dot, ← action]; exact h.pos v hv n⟩,
    fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr h.1,
      fun v hv n => by rw [action, ← grad_dot]; exact h.2 v hv n⟩⟩

lemma strengthen (hf : L.WTimeAt f x) (hq : L.TemporalAt q x) {ε : ℝ} (he : 0 < ε) :
    L.TemporalAt (fun y => f y + ε * q y) x := by
  have df : ContDiffAt ℝ 1 f x := (cdAt_iff_contDiffAt (flat 4) line).mp hf.cdAt
  have dq := (test_iff.mp hq).1
  refine test_iff.mpr ⟨df.add (contDiffAt_const.mul dq), fun v hv n => ?_⟩
  have a := (df.differentiableAt one_ne_zero).hasFDerivAt
  have b := (dq.differentiableAt one_ne_zero).hasFDerivAt
  rw [grad_dot, (a.fun_add (b.const_mul ε)).fderiv]
  change 0 < fderiv ℝ f x v + ε * fderiv ℝ q x v
  rw [← action, ← action]
  exact add_pos_of_nonneg_of_pos (hf.nonneg v hv) (mul_pos he (hq.pos v hv n))
end

/-- A linearly ordered collection respecting temporal tests. -/
structure Trace {I : Type} (L : Lor (flat 4)) (K : Set (V 4))
    (p : I → V 4) (r : I → I → Prop) : Prop where
  good : L.GoodOn K
  compact : IsCompact K
  time : L.TemporalOn now K
  total (s t) : r s t ∨ r t s
  mem (s) : p s ∈ K
  compare {s t : I} (h : r s t) (f : V 4 → ℝ)
    (test : ∀ u, r s u → r u t → L.TemporalAt f (p u)) : f (p s) ≤ f (p t)

namespace Trace

variable {I : Type} {L : Lor (flat 4)} {K : Set (V 4)} {p : I → V 4} {r : I → I → Prop}
variable (h : Trace L K p r) {s t : I}
include h

lemma globally (st : r s t) {f : V 4 → ℝ} (test : L.TemporalOn f K) :
    f (p s) ≤ f (p t) :=
  h.compare st f fun u _ _ => test _ (h.mem u)

lemma clock (st : r s t) : now (p s) ≤ now (p t) :=
  h.globally st h.time

variable [Lor.PathTheory]

lemma speed (i : Fin 4) : ∃ a : ℝ, 0 < a ∧ ∀ s t,
    |p s i - p t i| ≤ a * |now (p s) - now (p t)| := by
  have d := h.time.perturb (f := fun (x : V 4) => x i) h.good h.compact
    (fun x _ => (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_apply ..))
  have dn := (show Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) by
    simpa using continuous_neg.tendsto (0:ℝ)).eventually d
  obtain ⟨a, pa, ta, tn⟩ := (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) |>.and
    ((d.and dn).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < a at pa
  have one {s t} (st : r s t) :
      |p s i - p t i| ≤ a⁻¹ * |now (p s) - now (p t)| := by
    rw [le_inv_mul_iff₀ pa, ← abs_of_pos pa, ← abs_mul,
      abs_of_nonpos (sub_nonpos.mpr (h.clock st)), abs_le]
    exact ⟨by rarith [h.globally st tn], by rarith [h.globally st ta]⟩
  refine ⟨_, inv_pos.mpr pa, fun s t => (h.total s t).elim one fun ts => ?_⟩
  rw [abs_sub_comm, abs_sub_comm (now _)]
  exact one ts

lemma same (e : now (p s) = now (p t)) : p s = p t := by
  ext i
  obtain ⟨_, _, v⟩ := h.speed i
  simpa [e, sub_eq_zero] using v s t

omit [Lor.PathTheory] in
lemma weak (st : r s t) (f : V 4 → ℝ)
    (test : ∀ u, r s u → r u t → L.WTimeAt f (p u)) :
    f (p s) ≤ f (p t) := by
  have d (x) : Tendsto (fun ε => f x + ε * now x) (𝓝[>] 0) (𝓝 (f x)) := by
    have d : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using tendsto_const_nhds (x := f x) |>.add (d.mul_const (now x))
  exact le_of_tendsto_of_tendsto (d _) (d _) (eventually_mem_nhdsWithin.mono fun ε he =>
    h.compare st (fun x => f x + ε * now x) fun u a b =>
      strengthen (test _ a b) (h.time _ (h.mem u)) he)

lemma causal (st : r s t)
    (all : ∀ z ∈ Icc (now (p s)) (now (p t)), ∃ u, now (p u) = z) :
    L.Causal K (p s) (p t) := by
  let : Nonempty I := ⟨s⟩
  let J := Icc (now (p s)) (now (p t))
  choose! i e using all
  have c : ContinuousOn (p ∘ i) J := by
    refine continuousOn_pi.mpr fun j => ?_
    obtain ⟨k, pk, hk⟩ := h.speed j
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨k, pk.le⟩) ?_).continuousOn
    intro x hx y hy
    simp only [Real.dist_eq]
    have d := hk (i x) (i y)
    rw [e x hx, e y hy] at d
    exact d
  have d : L.CausalOn (p ∘ i) J := by
    refine ⟨c, ?_⟩
    intro f a b ab sub test
    rcases ab.eq_or_lt with rfl|lt
    · exact le_rfl
    have ea := e a (sub (left_mem_Icc.mpr ab))
    have eb := e b (sub (right_mem_Icc.mpr ab))
    rcases h.total (i a) (i b) with o|o
    · refine h.weak o f fun u g k => ?_
      have hu : now (p u) ∈ Icc a b := ⟨ea.symm.trans_le (h.clock g), (h.clock k).trans_eq eb⟩
      have tu := test _ hu
      rwa [Function.comp_apply, h.same (e _ (sub hu))] at tu
    · exact (lt.not_ge (by simpa [ea, eb] using h.clock o)).elim
  have c := d.causal (U := K) (h.clock st) (fun _ _ => h.mem _)
  rwa [Function.comp_apply, Function.comp_apply,
    h.same (e _ (left_mem_Icc.mpr (h.clock st))),
    h.same (e _ (right_mem_Icc.mpr (h.clock st)))] at c

end Trace

structure Weather (R : Ref a) (g : Hy Met) (U : Hy (Set (V 4))) : Prop where
  ok : R.OK
  sub : Ev (U ⊆ R.chamber)
  atPoint (x : Hy (V 4)) : Ev (x ∈ U) → Approx R g x

structure Stamp where
  v : Hy ℝ
  mem : Ev (v ∈ Icc 0 1)

def before (i j : Stamp) := Ev (i.v ≤ j.v)

def start : Stamp := ⟨0, ev_const.mpr ⟨le_rfl, zero_le_one⟩⟩
def finish : Stamp := ⟨1, ev_const.mpr ⟨zero_le_one, le_rfl⟩⟩

namespace Weather
open Cone.Extensions

variable {g : Hy Met} {U : Hy (Set (V 4))} {x y : Hy (V 4)} {x₀ : V 4} {T : ℝ}
variable (h : Weather R g U)
include h

lemma mem (hx : Ev (x ∈ U)) : Ev (x ∈ R.chamber) :=
  (h.sub.and hx).mono fun q => q.1 q.2

lemma temporal : Ev ((Lor.ofSlice g).TemporalOn now U) := by
  have s : Ev (∀ x ∈ U, Sliced (g x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => sliced h.ok (h.mem hx) (h.atPoint _ hx)
  exact s.mono fun q => Lor.temporalOn_ofSlice q

def offset (R : Ref a) (k : ℤ) : V 4 := tx (k * R.P) 0

variable {k : Hy ℤ}

lemma lift (hx : Ev (x ∈ U)) (n : Near (𝓝 x₀) (x - offset R k))
    {f : V 4 → ℝ} (t : (Lor.ofSlice R.g).TemporalAt f x₀) :
    Ev ((Lor.ofSlice g).TemporalAt (fun z => f (z - offset R k)) x) := by
  obtain ⟨cd, p⟩ := test_iff.mp t
  have e : Echo R x₀ x := ⟨h.ok, k, n⟩
  have c := e.cone (e.mem (h.mem hx)) (h.atPoint _ hx)
  have q := c.tendsto.eventually_temporal (first_of_cd cd n).near_grad.tendsto p
  filter_upwards [n.ev (cd.eventually (by decide)), q] with _ d q
  apply test_iff.mpr
  refine ⟨d.comp x (contDiffAt_id.sub contDiffAt_const), ?_⟩
  have a := ((d.differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const _)).fderiv
  have e : grad (fun z => f (z - offset R k)) x = grad f (x - offset R k) := by
    change fderiv ℝ (fun z => f (z - offset R k)) x = _ at a
    ext
    unfold grad pd
    rw [a]
    rfl
  rw [e]
  exact q

lemma makeTrace {arc : Hy (ℝ → V 4)} {K : Set (V 4)} {p : Stamp → V 4}
    (compact : IsCompact K) (sub : K ⊆ R.chamber)
    (causal : Ev ((Lor.ofSlice g).CausalOn arc (Icc 0 1)))
    (m : ∀ s : Stamp, Ev (arc s.v ∈ U)) (mem : ∀ s, p s ∈ K)
    (n : ∀ s : Stamp, Near (𝓝 (p s)) (arc s.v - offset R k)) :
    Trace (Lor.ofSlice R.g) K p before where
  compact := compact
  mem := mem
  good := (locus_regular R.g).toGoodOn.mono fun _ hx => regular h.ok (sub hx)
  time := Lor.temporalOn_ofSlice fun _ hx => (regular h.ok (sub hx)).sliced
  total s t := ev_or.mp (.of_forall (by intro; exact le_total _ _))
  compare {s t} st f test := by
    have j : Ev (Icc s.v t.v ⊆ Icc 0 1) :=
      (s.mem.and t.mem).mono fun q => Icc_subset_Icc q.1.1 q.2.2
    have a : Ev (∀ u ∈ Icc s.v t.v, (Lor.ofSlice g).TemporalAt
        (fun z => f (z - offset R k)) (arc u)) := by
      refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
      let i : Stamp := ⟨u, (j.and hu).mono fun q => q.1 q.2⟩
      exact h.lift (m i) (n i) (test i (hu.mono fun q => q.1) (hu.mono fun q => q.2))
    have v (u : Stamp) (l : before s u) (r : before u t) :=
      (n u).map_nhds (test_iff.mp (test u l r)).1.continuousAt
    have refl (i : Stamp) : before i i := .of_forall (by intro; exact le_rfl)
    apply (v s (refl s) st).le (v t st (refl t))
    unfold before at st
    filter_upwards [causal, j, a, st] with _ c j a st
    exact c.test_le (fun z => f (z - offset R k)) st j fun u hu => (a u hu).wTimeAt

omit h in
lemma hits {arc : Hy (ℝ → V 4)} {p : Stamp → V 4}
    (causal : Ev ((Lor.ofSlice g).CausalOn arc (Icc 0 1)))
    (n : ∀ s : Stamp, Near (𝓝 (p s)) (arc s.v - offset R k))
    (z : ℝ) (hz : z ∈ Icc (now (p start)) (now (p finish))) :
    ∃ s, now (p s) = z := by
  rcases hz.1.eq_or_lt with e|l
  · exact ⟨_, e⟩
  rcases hz.2.eq_or_lt with e|r
  · exact ⟨_, e.symm⟩
  have a := ((n start).apply 0).ev_lt (.const _) l
  have b := (Near.const _).ev_lt ((n finish).apply 0) r
  have e : Ev (∃ t ∈ Icc 0 1, (arc t - offset R k) 0 = z) := by
    filter_upwards [causal, a, b] with _ c a b
    have f : ContinuousOn (fun t => (arc t - offset R k) 0) (Icc 0 1) :=
      (continuous_apply _).comp_continuousOn (c.continuousOn.sub continuousOn_const)
    exact intermediate_value_Icc zero_le_one f ⟨a.le, b.le⟩
  obtain ⟨t, e⟩ := ev_exists.mp e
  let i : Stamp := ⟨t, (ev_and.mp e).1⟩
  exact ⟨i, (((n i).apply 0).congr (ev_and.mp e).2).unique (.const _)⟩

omit h in
lemma compact_tube (u v d : ℝ) : IsCompact (tube 0 d (Icc u v)) := by
  let f : ℝ × V 3 → V 4 := fun z => tx z.1 z.2
  have c := (isCompact_Icc (a := u) (b := v)).prod (isCompact_closedBall (0 : V 3) d)
  refine (c.image (f := f) (continuous_fst.tx continuous_snd)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))
  · intro x hx
    exact ⟨(x 0, sp x), ⟨hx.1, mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hx.2.2)⟩, tx_sp x⟩

variable [Lor.PathTheory]

lemma limit (n : Echo R x₀ x)
    (c : Ev ((Lor.ofSlice g).Causal U x y))
    (d : Ev (y 0 - x 0 ≤ T)) :
    ∃ y₀, Echo R y₀ y ∧ Near (𝓝 (y₀ 0 - x₀ 0)) (y 0 - x 0) ∧
      (Lor.ofSlice R.g).Causal R.chamber x₀ y₀ := by
  obtain ⟨k, n⟩ := n.near
  change Near _ (x - offset R k) at n
  obtain ⟨arc, e⟩ := ev_exists.mp c
  simp only [ev_and] at e
  obtain ⟨ca, ma, l, r⟩ := e
  let K := tube 0 R.R (Icc (x₀ 0 - 1) (x₀ 0 + 1 + T))
  have mem (s : Stamp) : Ev (arc s.v ∈ U) := (ma.and s.mem).mono fun q => q.1 q.2
  have inK (s : Stamp) : Ev (arc s.v - offset R k ∈ K) := by
    filter_upwards [ca, ma, l, r, d, h.temporal, h.mem (mem s), s.mem,
      (n.apply 0).ev (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
      with _ ca ma l r d t m s' b
    have v := (ca.causal_of_le ma s'.1 (Icc_subset_Icc le_rfl s'.2)).temporal_le t
    have w := (ca.causal_of_le ma s'.2 (Icc_subset_Icc s'.1 le_rfl)).temporal_le t
    rw [l] at v
    rw [r] at w
    unfold now at v w
    rw [Pi.sub_apply] at b
    constructor
    · rw [Pi.sub_apply]
      exact ⟨by rarith [b.1, v], by rarith [b.2, w, d]⟩
    · rw [sp_sub, offset, sp_tx, sub_zero]
      exact m
  have u : IsCompact K := compact_tube ..
  have sub : K ⊆ R.chamber := fun _ hz => hz.2
  choose p m v using fun s => u.exists_near (inK s)
  have a := (v start).congr (l.mono fun h => congrArg (· - offset R k) h)
  have b := (v finish).congr (r.mono fun h => congrArg (· - offset R k) h)
  refine ⟨_, ⟨h.ok, k, b⟩, ?_, ?_⟩
  · simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using (b.apply 0).sub (n.apply 0)
  · rw [← a.unique n]
    exact ((h.makeTrace u sub ca mem m v).causal
      (show before start finish from ev_const.mpr zero_le_one)
      (hits ca v)).mono sub

end Weather

lemma cut {g : Met} {U : Set (V 4)} {x y : V 4} {T : ℝ} (p : 0 ≤ T)
    (c : (Lor.ofSlice g).Causal U x y) (d : T ≤ y 0 - x 0) :
    ∃ z, (Lor.ofSlice g).Causal U x z ∧ z 0 - x 0 = T := by
  obtain ⟨a, c, m, rfl, rfl⟩ := c
  have f := ((continuous_apply 0).comp_continuousOn c.continuousOn).sub
    (continuousOn_const (c := a 0 0))
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one f (show T ∈ _ from ⟨by simpa, d⟩)
  exact ⟨_, c.causal_of_le m hs.1 (Icc_subset_Icc le_rfl hs.2), e⟩

lemma standard (P : Hy (ℝ → Prop)) (h : ∀ t : Hy ℝ, Near (𝓝 0) t → Ev (P t)) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (P ε) := by
  by_contra! b
  obtain ⟨n, g, d⟩ := overspill (fun n => ¬ P (1 / (n + 1)))
    (fun n => ev_not.mpr (b _ (by positivity)))
  exact ev_not.mp d (h _ (g.map tendsto_one_div_add_atTop_nhds_zero_nat))

lemma lifetime [Sheet.BasinAPI] [Lor.PathTheory] (hr : R.OK) {δ : ℝ} (hd : 0 < δ)
    {g : Hy Met} {U : Hy (Set (V 4))}
    (hU : Ev (U ⊆ R.chamber))
    (hg : ∀ x : Hy (V 4), Ev (x ∈ U) → Approx R g x) :
    ∃ T : ℝ, ∃ η > 0, Ev (∀ x y : V 4, δ ≤ R.h.gap x →
      (Lor.ofSlice g).Causal U x y → η ≤ R.h.gap y ∧ y 0 - x 0 ≤ T) := by
  have w : Weather R g U := ⟨hr, hU, hg⟩
  obtain ⟨_, gentle⟩ := hr.gentle
  obtain ⟨t, b⟩ := hr.setting.lifetime (.inl rfl) (Sheet.BasinAPI.gentle_strict gentle)
    (by simpa [Sheet.exterior, Ref.chamber] using hr.only) _ hd
  let T := max 0 (t + 1)
  have bigger : t < T := (lt_add_one t).trans_le (le_max_right ..)
  refine ⟨T, standard (fun η => ∀ x y : V 4, δ ≤ R.h.gap x →
      (Lor.ofSlice g).Causal U x y → η ≤ R.h.gap y ∧ y 0 - x 0 ≤ T)
    fun η hy => ev_forall.mpr fun x => ev_forall.mpr fun y =>
    ev_imp.mpr fun d => ev_imp.mpr fun c => ?_⟩
  obtain ⟨x₀, n⟩ := echo hr (w.mem (c.mono fun h => h.left_mem))
  have pos := n.le_gap hd d
  have dur : Ev (y 0 - x 0 ≤ T) := by
    by_contra f
    obtain ⟨z, h⟩ := ev_exists.mp ((c.and (ev_not.mpr f)).mono fun q =>
      cut (T := T) (le_max_left ..) q.1 (le_of_not_ge q.2))
    obtain ⟨cz, e⟩ := ev_and.mp h
    obtain ⟨z₀, -, a, r⟩ := w.limit n cz (e.mono fun h => h.le)
    have k := b _ _ r (fun _ => pos) (by norm_num)
    rw [(a.congr e).unique (.const _)] at k
    exact bigger.not_ge k
  obtain ⟨y₀, m, -, r⟩ := w.limit n c dur
  refine ev_and.mpr ⟨?_, dur⟩
  by_contra f
  have a := m.gap_le hy le_rfl ((ev_not.mpr f).mono fun q => le_of_not_ge q)
  exact (hd.trans_le pos).not_ge ((hr.setting.valid.gap_causal hr.setting.facing r).2 a)

/-! ## Geometry contract -/

theorem provider [InstantAPI] [ZoomAPI] [ReadingAPI] [Lor.PathTheory] [Lor.PushAPI]
    [Sheet.BasinAPI] : MoldAPI where
  close_slots := close_slots
  close := close
  close_slot hr _ _ hs := close_slot hr hs
  fits := fits
  fit := fit
  maps := maps
  wValid b _ hc _ hw := wValid b hc hw
  tight b _ ht _ hc := tight b ht hc
  persists b _ _ hu hw _ hc _ _ _ he := persists b hu hw hc he
  temporal_approx b _ _ hg hx := temporal_approx b hg hx
  step_cap b _ hu _ _ hx hg := step_cap b hu hx hg
  step_D b _ hc _ _ hu hw _ _ hx hg := step_D b hc hu hw hx hg
  step_moving b _ hc _ _ _ _ _ hu hw hl hp _ _ hd hx hg := step_moving b hc hu hw hl hp hd hx hg
  past_D := past_D
  lifetime := lifetime

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.Molding.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding
