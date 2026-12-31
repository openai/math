module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Cylinder music: the metric tests

From the segment tests on a realization to kernel hypotheses. V.D13,
Xd3. We work here after rescaling by any overall scale; bounds are
on the annulus of subpower radius (away from zero at subpower scale).

This includes a check of the required Ricci bounds. Essentially,
gravitational stress control gives us that Ricci varies slowly,
after which interpolation gives us the needed jets.

Roadmap:

* `Here` restricts positions to subpower annuli; `Slow` describes
  quantities varying by ≲ₛ W on distances ≲ₛ W, where W = N^(-.08).
  `Fast` describes jet bounds with high derivatives downweighted
  using N. `sharpen` is interpolation: a slow field which is fast
  with size N² through 1900 is fast with size 1 through 50.

* In rescaled windows, the metric increment equals a musical wave
  up to an error, small even in the fast jets. For Ricci the metric
  bound only gives crude N² control. But Ricci is slow by algebraic
  decoding of the gravitational stress, and we apply `sharpen`.

* We transfer single and paired segment tests to metric increments,
  again in rescaled windows. This is also where slowness (on a much
  larger scale already) gives us the corresponding Ricci tests.

* `Data` gathers the estimates. We extract finite kernel tests
  uniformly over the family by dominating the jet bounds at subpower
  cost (`tests`).
* Also `fade`: passing gradient cancellation through a small perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Music

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Cyl Render EAlg Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "G" => Mat 4 4
local notation "T" => Ten ℝ
local notation "N" => Freq.N
local notation "W" => (N ^ (-0.08 : ℝ))

section Stress
open SmoothBranching.Extensions

/-- Ricci (up to a radial factor) from gravitational stress. -/
def decode (p : T × T) : G :=
  (2 : ℝ)⁻¹ • mat ((dewitt p.1)⁻¹ *ᵥ p.2)

theorem decode_cd {p : T × T} (h : (mat p.1).det ≠ 0) :
    ContDiffAt ℝ 1 decode p :=
  (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (mat.contDiff.comp_contDiffAt p
    (((dewitt_cd contDiffAt_fst h).matrix_inv (dewitt_det h)).matrix_mulVec contDiffAt_snd))

theorem decode_eq [GeometryAPI] [CurvatureAPI] {f : Tensor} {x : X} (hx : x ≠ 0)
    (h : (mat (f x)).det ≠ 0) (hc : ContDiffAt ℝ 2 f x) :
    decode (f x, grav f x) = rad x ^ 2 • Coord.ricci (met f) x := by
  have hm : Coord.IsMetricAt 2 (met f) x :=
    ⟨mat.contDiff.comp_contDiffAt _ hc, .of_forall fun y => isSymm_mat _, h⟩
  dsimp only [decode]
  rw [grav, puncture, indicator_of_mem (by exact hx), rj2, ein_scale_zero,
    ein_ricci hc h, zero_smul, sub_zero, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (dewitt_det h)),
    Matrix.one_mulVec, map_smul, map_smul]
  unfold met at hm ⊢
  rw [mat_ten_of_isSymm hm.isSymm_ricci]
  module

end Stress

variable [Freq]
variable {x y : Hy X}

lemma product {n : ℕ} {f g : Hy (X → ℝ)} (hf : JetAt subpow n 1 f x)
    (hg : JetAt subpow n 1 g x) :
    JetAt subpow n 1 (fun y => f y * g y) x := by
  simpa only [one_mul] using hf.mul hg (.const _)

/-- Ricci jets from metric jets at ordinary unit scale. -/
lemma ricci [Later] {n : ℕ} {g : Hy (X → G)} (hg : JetAt subpow (n+1+1) 1 g x)
    (hx : Halo 2 {m : G | m.det ≠ 0} (g x)) :
    JetAt subpow n 1 (Coord.ricci g) x := by
  have hi : JetAt subpow (n+1) 1 (fun x => (g x)⁻¹) x :=
    (hg.of_le (.of_forall (Nat.le_succ (n+1)))).comp_left
      ((hx.jetAt fun _ h => contDiffAt_matrix_inv h).mono_budget sharp_le) (.const _)
  have hc : JetAt subpow (n+1) 1 (Coord.christ g) x := by
    refine .pi fun i => .pi fun j => .pi fun k => ?_
    unfold Coord.christ
    refine product (.const (.const _)) (.sum fun l _ => ?_)
    have h (a b c : Fin 4) := ((hg.pd a).apply b).apply c
    exact product ((hi.apply i).apply l) (((h ..).add (h ..)).sub (h ..))
  have c (a b d : Fin 4) := (((hc.of_le (.of_forall (Nat.le_succ n))).apply a).apply b).apply d
  have p (t a b d : Fin 4) := (((hc.pd t).apply a).apply b).apply d
  refine .pi fun j => .pi fun l => ?_
  simp only [Coord.ricci, Matrix.of_apply, Coord.riemannUp]
  exact .sum fun _ _ => ((p ..).sub (p ..)).add (.sum fun _ _ =>
    (product (c ..) (c ..)).sub (product (c ..) (c ..)))

/-! ## Window bookkeeping -/

section Window

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The annular windows. -/
abbrev Here (x : Hy X) := rad x ≐ₛ 1

lemma Here.more (hx : Here x) (hy : ‖y-x‖ ≺ₛ 1) : Here y := by
  unfold Here at *
  have hn : ‖y-x‖ ≺ₛ rad x := by ugrow [hx, hy]
  ugrow [Pay.rad_same_of_near hn, hx]

lemma Here.ne (hx : Here x) : Ev (x ≠ 0) := Pay.ne_of_rad hx.2

/-- Jets boosted to N resolution. -/
def Fast (n : ℕ) (a : Hy ℝ) (f : Hy (X → E)) : Prop :=
  ∀ x : Hy X, Here x → JetAt subpow n a (fun z => f (x + N⁻¹ • z)) 0

/-- Slow on the short-segment and shift scales. -/
structure Slow (f : Hy (X → E)) : Prop where
  val (x : Hy X) : Here x → ‖f x‖ ≲ₛ 1
  shift (x y : Hy X) : Here x → ‖y-x‖ ≲ₛ W → ‖f y - f x‖ ≲ₛ W

open Metric

/-- Mean value estimate, only asking estimates throughout an infinitesimal halo. -/
public lemma lip {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {x y : Hy D} {a : Hy ℝ} {f : Hy (D → E)}
    (hf : ∀ z : Hy D, ‖z-x‖ ≺ₛ 1 → JetAt subpow 1 a f z)
    (hy : ‖y-x‖ ≺ₛ 1) :
    ‖f y - f x‖ ≲ₛ a * ‖y-x‖ := by
  obtain ⟨C, hC, -, h⟩ := jetAt_uniform subpow (· ∈ closedBall x ‖y-x‖) (fun _ => 1)
    (fun _ => a) (fun _ => f) (fun z => z) fun z hz => hf z (by
      simp only [mem_closedBall, dist_eq_norm] at hz
      ugrow [hz, hy])
  have h' : Ev (‖f y - f x‖ ≤ C*|a| * ‖y-x‖) :=
    h.mono fun h => (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (h z hz).1.differentiableAt (by simp))
      (fun z hz => (fderiv_le_jnorm le_rfl).trans (h z hz).2)
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  ugrow [hC, h']

lemma rates : Ev (0 < N) ∧ 1 ≺ₛ N := ⟨Freq.huge.pos, Freq.large⟩
lemma small : W ≺ₛ 1 := by ugrow [rates]

variable {f : Hy (X → E)}

lemma slow (hf : ∀ x : Hy X, Here x → JetAt subpow 1 1 f x) : Slow f where
  val x hx := (hf x hx).val
  shift x y hx hy := by
    have hy' : ‖y-x‖ ≺ₛ 1 := by ugrow [small, hy]
    have h := lip (fun z hz => hf z (hx.more hz)) hy'
    ugrow [h, hy]

omit [NormedSpace ℝ E] in
lemma Slow.error {g : Hy (X → E)} (hf : Slow f)
    (he : ∀ x : Hy X, Here x → ‖g x - f x‖ ≲ₛ W) :
    Slow g where
  val x hx := by vgrow! [he x hx, small, hf.val x hx]
  shift x y hx hy := by
    have h := hx.more (y := y) (by ugrow [hy, small])
    have e : Ev (g y - g x = g y - f y + (f y - f x) - (g x - f x)) := .of_forall (by intro; abel)
    vgrow [e, he x hx, he y h, hf.shift _ _ hx hy]

lemma fast {n : ℕ} (hf : ∀ x : Hy X, Here x → JetAt subpow n 1 f x) :
    Fast n 1 f := by
  intro x hx
  apply JetAt.comp_centered (g := f) (f := fun z => x + N⁻¹ • z)
    (by simpa using hf x hx) _ (.const _)
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  simpa only [one_mul] using (JetAt.id (.const _)).const_smul
    (show N⁻¹ ≲ₛ 1 by ugrow [rates])

lemma interpolate (hv : ∀ x : Hy X, ‖x‖ ≲ₛ 1 → ‖f x‖ ≲ₛ W)
    (hf : ∀ x : Hy X, ‖x‖ ≲ₛ 1 → JetAt subpow 1900 (N^2) f x) :
    JetAt subpow 50 1 f 0 := by
  let r : Hy ℝ := N ^ (-0.0012 : ℝ)
  have er : Ev (r = N ^ (-0.0012 : ℝ)) := .of_forall rfl
  have hr : Ev (0 < r ∧ r ≤ 1) := by ugrow [er, rates]
  have b (x : Hy X) (hx : Ev (x ∈ ball 0 r)) : ‖x‖ ≲ₛ 1 := by
    simp only [mem_ball, dist_zero_right] at hx
    ugrow [hr, hx]
  obtain ⟨A, ha, -, h₁⟩ := subpow.uniform (· ∈ ball (0 : X) r)
    (fun x => ‖f x‖) (fun _ => W) fun _ h => hv _ (b _ h)
  obtain ⟨B, hB, -, h₂⟩ := jetAt_uniform subpow (· ∈ ball (0 : X) r)
    (fun _ => 1900) (fun _ => N^2) (fun _ => f) (fun x => x) fun _ h => hf _ (b _ h)
  have j := (hf 0 (.const _)).of_le (j := 50) (.of_forall (by intro; decide))
  refine JetAt.of_iter j.1 (fun i hi => ?_)
  have he : Ev (‖iteratedFDeriv ℝ i f 0‖ ≤
      (interpC 1900 * (A*|W|) + B*|N^2| * r^1900) / r^i ∧ r^50 ≤ r^i) := by
    simp only [abs_norm] at h₁
    filter_upwards [h₁, h₂, hr, hi] with _ h₁ h₂ hr hi
    refine ⟨norm_iteratedFDeriv_on_ball hr.1 h₁
        (fun x hx => (iteratedFDeriv_le_jnorm le_rfl).trans (h₂ x hx).2)
        (fun x hx => (h₂ x hx).1.contDiffWithinAt) (hi.trans (by decide)),
      pow_le_pow_of_le_one hr.1.le hr.2 hi⟩
  have hA : A ≲ₛ 1 := subpow.bound_one.mpr ha
  ugrow [he, hA, hB, rates, er]

lemma sharpen (hs : Slow f) (hf : Fast 1900 (N^2) f) : Fast 50 1 f := by
  intro x hx
  let d : Hy (X → E) := fun z => f (x + N⁻¹ • z) - f x
  have h (z : Hy X) (hz : ‖z‖ ≲ₛ 1) : ‖x + N⁻¹ • z - x‖ ≲ₛ W := by
    simp only [add_sub_cancel_left, norm_smul]
    ugrow [hz, rates]
  have j : JetAt subpow 50 1 d 0 := by
    refine interpolate (fun z hz => hs.shift _ _ hx (h z hz)) (fun z hz => ?_)
    have more := hx.more (y := x + N⁻¹ • z) (by ugrow [h z hz, small])
    have j := (hf _ more).congr_point (y := -z + z) (.of_forall (by simp))
    have jc := j.comp_add_left (-z)
    simp only [smul_add, smul_neg, ← add_assoc, add_neg_cancel_right] at jc
    exact jc.sub (.const (by ugrow [hs.val _ hx, rates]))
  simpa only [d, sub_add_cancel] using j.add (.const (hs.val _ hx))

end Window

/-! ## Bounds in rescaled windows -/

omit [Freq] in
lemma scC_zoom {n r c : ℝ} (hn : 0 < n) (hr : 0 < r)
    {k : ℕ} {f : Tensor} (hf : scC n k f c) {x : X} (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun z => f (r • (x + n⁻¹ • z))) 0 ∧
    jnorm k (fun z => f (r • (x + n⁻¹ • z))) 0 ≤ (1 + (rad x)⁻¹)^k * c := by
  have h : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  have hx' := rad_pos_iff.mpr hx
  have hj (i) (hi : i ≤ k) : CdBall i f (n^i * c) := (scC_ball hn).mp hf i hi
  constructor
  · refine ContDiffAt.comp (g := f) (f := fun z => r • (x + n⁻¹ • z)) _ ?_
      ((contDiffAt_const (c := r)).smul
        (contDiffAt_const.add ((contDiffAt_const (c := n⁻¹)).smul contDiffAt_id)))
    simpa using (hj k le_rfl).isCd.contDiffAt h
  let a := (rad x)⁻¹ * n⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : rad (r • x) * a = r * n⁻¹ := by
    rw [rad_smul, abs_of_pos hr, mul_assoc, show a = (rad x)⁻¹*n⁻¹ from rfl,
      mul_inv_cancel_left₀ hx'.ne']
  let g (v : X) := f (rad (r • x) • v)
  have e : (fun z => f (r • (x + n⁻¹ • z))) = fun z => g (dir (r • x) + a • z) := by
    funext z
    dsimp only [g]
    rw [smul_add, smul_add, rad_smul_dir, smul_smul, smul_smul, ha']
  rw [jnorm_le_iff, e]
  intro i hi
  rw [iter_rescale i g _ ha.ne', norm_smul_of_nonneg (pow_nonneg ha.le _)]
  refine (mul_le_mul_of_nonneg_left (jnorm_le_iff.mp ((hj i hi).bound h) i le_rfl)
    (pow_nonneg ha.le _)).trans ?_
  rw [← mul_assoc, ← mul_pow, show a*n = (rad x)⁻¹ from inv_mul_cancel_right₀ hn.ne' _]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp [hx'.le]) hi)) hf.1

structure Plays (d : Hy Core) (h a : Hy Tensor) : Prop extends Tuned d h where
  music : Music a
  error : ∃ δ : ℝ, 0 < δ ∧ h - d.g - a ≲g[subpow, scC N 2000] N ^ (-1 - δ)

variable {d : Hy Core} {h a : Hy Tensor}

lemma plays (ht : Tuned d h) : ∃ a, Plays d h a := by
  obtain ⟨a, δ, ha, hδ, he⟩ := ht.wave
  exact ⟨a, ht, ha, δ, hδ, he⟩

variable {r : Hy ℝ} (hr : Ev (0 < r))
include hr

def res (r : ℝ) (f : Tensor) (x : X) := f (r • x)

lemma nice_res {p b : Hy ℝ} {f : Hy Tensor} (hp : Ev (0 < p))
    (hf : CNice subpow p b f) (hx : Here x) :
    NiceAt subpow p b (res r f) x := by
  have h := (hf.rescale hr).niceAt hx.ne
  unfold Here at hx
  exact h.mono_freq (by ugrow [hp, hx]) (by ugrow [hx])

lemma background [Later] {f : Hy Tensor} (hf : CNice sharp 1 1 f) (hx : Here x) :
    AllJetAt subpow 1 (res r f) x :=
  NiceAt.one_iff.mp (nice_res hr (.of_forall zero_lt_one) (hf.mono_budget sharp_le) hx)

omit hr in
lemma Fast.val {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Hy ℝ} {n : ℕ} {f : Hy (X → E)}
    (hf : Fast n b f) (hx : Here x) : ‖f x‖ ≲ₛ b := by
  simpa using (hf _ hx).val

namespace Plays
open scoped MGrow

variable (hp : Plays d h a)
include hp

lemma error_fast : ∃ b : Hy ℝ, b ≺ₛ N⁻¹ ∧
    Fast 2000 b (fun x => res r h x - res r d.g x - res r a x) := by
  obtain ⟨δ, hδ, c, hc, hb⟩ := hp.error
  have hδ' : N ^ (-1 - δ) ≺ₛ N⁻¹ := by
    simp only [← Real.rpow_neg_one]
    exact (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall (sub_lt_self _ hδ))
  refine ⟨c, fun hh => hδ' (hh.trans hb), fun x hx => ?_⟩
  apply JetAt.of_bound (B := (1 + (rad x)⁻¹)^2000 * c) (by unfold Here at hx; ugrow [hx])
  filter_upwards [hc, hr, rates.1, hx.ne] with _ he hr hn hx using scC_zoom hn hr he hx

lemma wave_fast : Fast 2000 N⁻¹ (res r a) :=
  fun _ hx => nice_res hr rates.1 hp.music.nice hx 2000

lemma fast_sub : Fast 2000 N⁻¹ (fun x => res r h x - res r d.g x) := by
  intro x hx
  obtain ⟨_, hb, he⟩ := hp.error_fast hr
  simpa using ((he x hx).mono hb.bound).add (hp.wave_fast hr x hx)

lemma g_halo (hx : Here x) :
    Halo 2 {m | (mat m).det ≠ 0} (res r d.g x) :=
  (hp.bg.metric (by
    filter_upwards [hx.ne, hr] with _ hx hr using smul_ne_zero hr.ne' hx)).mono
    (fun _ hy => (Sliced.toLorentz hy).det_ne)

variable [Later]

lemma h_halo (hx : Here x) :
    Halo 2 {m | (mat m).det ≠ 0} (res r h x) :=
  (hp.g_halo hr hx).perturb_norm (by ugrow [(hp.fast_sub hr).val hx, rates, sharp_le])

lemma h_fast : Fast 2000 1 (res r h) := by
  intro x hx
  simpa using ((hp.fast_sub hr x hx).mono (by ugrow [rates])).add
    (fast (fun _ hx => background hr hp.bg.g hx 2000) x hx)

/-- The smooth substitute for Ricci: invert on the background fields. -/
def template (d : Core) (r : ℝ) (x : X) : G :=
  ((rad x)⁻¹ ^ 2) • decode (res r d.g x, res r d.stress x)

omit hp hr [Later] in
lemma jet_inv (hx : Here x) :
    JetAt subpow 1 1 (fun x : X => (rad x)⁻¹ ^ 2) x := by
  have j : NiceAt subpow (1 / rad x) 1 rad x :=
    (niceAt_rad hx.ne (.refl _)).mono hx.1
  have jr : NiceAt subpow 1 1 (fun x => (rad x)⁻¹) x :=
    (j.mono_freq (by ugrow [hx.2]) (by ugrow [hx.2])).reciprocal hx.2
  have h := NiceAt.one_iff.mp jr 1
  simpa only [sq] using product h h

lemma decode_jet (hx : Here x) {p : Hy (T × T)}
    (hp' : ‖p - (res r d.g x, res r d.stress x)‖ ≺ₛ 1) :
    JetAt subpow 1 1 decode p := by
  have h := (hp.g_halo hr hx).prod
    (Halo.univ_of_norm (show ‖res r d.stress x‖ ≲[sharp] 1 from hp.bg.stress.val _))
  have hh := h.perturb_norm (y := p) (fun h' => hp' (h'.mono sharp_le))
  apply JetAt.mono_budget _ sharp_le
  apply hh.jetAt
  intro q hq
  simpa using decode_cd hq.1

lemma slow_template : Slow (template d r) := by
  refine slow fun x hx => ?_
  have hi := (background hr hp.bg.g hx 1).prodMk (background hr hp.bg.stress hx 1)
  have hj := hi.comp_left (g := decode) (hp.decode_jet hr hx (by
    simp only [sub_self, norm_zero]; ugrow [])) (.const _)
  exact ((jet_inv hx).smul hj (.const _)).mono (by ugrow [])

omit [Later] in
lemma stress_val (hx : Here x) : ‖res r (grav h) x - res r d.stress x‖ ≲ₛ W := by
  obtain ⟨c, hc, hcost⟩ := hp.toTuned.stress
  have he : Ev (‖res r (grav h) x - res r d.stress x‖ ≤ c) := by
    filter_upwards [hc, hx.ne, hr] with _ hc hx hr
    exact (norm_le_cnorm 0 (grav h - d.stress) _).trans (CdBall.bound hc (smul_ne_zero hr.ne' hx))
  ugrow [he, hcost, rates]

omit hr [Later] in
lemma cd : Ev (IsCd 2 h) := by
  obtain ⟨_, _, _, he, _⟩ := hp.error
  filter_upwards [he, rates.1, hp.music.nice.cd (by ugrow [rates]) 2,
    hp.bg.g.cd (.of_forall one_ne_zero) 2] with _ he hn ha hg
  simpa using ((CdBall.isCd ((scC_ball hn).mp he 2 (by decide))).add ha).add hg

omit [Later] in
lemma eval [GeometryAPI] [CurvatureAPI] (hx : Here x) :
    Ev (Coord.ricci (met (res r h)) x =
      ((rad x)⁻¹ ^ 2) • decode (res r h x, res r (grav h) x)) := by
  filter_upwards [hr, hx.ne, hp.cd, hp.good] with _ hr hx cd good
  have hn := smul_ne_zero hr.ne' hx
  change Coord.ricci (fun x => met h (r • x)) x = _ • decode (h _, grav h _)
  rw [Coord.ricci_comp_smul, decode_eq hn (good _ hn).det_ne (cd.contDiffAt hn),
    smul_smul, rad_smul, abs_of_pos hr, ← mul_pow, mul_comm r (rad x),
    inv_mul_cancel_left₀ (rad_pos_iff.mpr hx).ne']

lemma ric_slow [GeometryAPI] [CurvatureAPI] : Slow (Coord.ricci (met (res r h))) := by
  refine (hp.slow_template hr).error fun x hx => ?_
  let p : Hy (T × T) := (res r d.g x, res r d.stress x)
  let q : Hy (T × T) := (res r h x, res r (grav h) x)
  have hdiff : ‖q-p‖ ≲ₛ W := by
    simp only [Prod.norm_def, p, q, Prod.fst_sub, Prod.snd_sub]
    mgrow [rates, hp.stress_val hr hx, (hp.fast_sub hr).val hx]
  have hd : ‖decode q - decode p‖ ≲ₛ 1 * ‖q-p‖ :=
    lip (fun _ hz => hp.decode_jet hr hx hz) (by ugrow [hdiff, small])
  have e : Ev (Coord.ricci (met (res r h)) x - template d r x =
      ((rad x)⁻¹ ^ 2) • (decode q - decode p)) :=
    (hp.eval hr hx).mono fun e => by rw [e, smul_sub]; rfl
  vgrow [hd, hdiff, e, hx.2]

omit [Freq] [Later] hp hr in
lemma affine_ricci (g : X → G) (x z : X) {c : ℝ} (hc : c ≠ 0) :
    Coord.ricci g (x + c⁻¹ • z) =
      c^2 • Coord.ricci (fun y => g (x + c⁻¹ • y)) z := by
  simp only [add_comm x]
  rw [Coord.ricci_comp_smul (fun y => g (y + x)), Coord.ricci_comp_add_right,
    smul_smul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_smul]

lemma ric_fast : Fast 1900 (N^2) (Coord.ricci (met (res r h))) := by
  intro x hx
  have j : JetAt subpow 1900 1 (Coord.ricci (fun z => met (res r h) (x + N⁻¹ • z))) 0 := by
    apply ricci
    · exact ((hp.h_fast hr x hx).of_le (.of_forall (by intro; decide))).map mat
    · simp only [smul_zero, add_zero]
      exact (hp.h_halo hr hx).map (fun _ _ => mat.continuous.continuousAt) fun _ h => h
  have j' := j.const_smul (c := N^2) (.refl _)
  simp only [mul_one] at j'
  exact j'.congr (rates.1.mono fun hn => .of_forall fun z => affine_ricci _ _ z hn.ne')

lemma g_ricci (k : ℕ) (hx : Here x) :
    JetAt subpow k 1 (Coord.ricci (met (res r d.g))) x :=
  ricci ((background hr hp.bg.g hx _).map mat)
    ((hp.g_halo hr hx).map (fun _ _ => mat.continuous.continuousAt) fun _ h => h)

end Plays
omit hr

/-! ## Segment averages -/

open MeasureTheory

public lemma integral_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
      Ev (ContinuousAt f t) ∧ Ev (ContinuousAt g t) ∧ ‖f t - g t‖ ≺ₛ 1) :
    ‖(∫ t in Ioc (0 : ℝ) 1, f t) - (∫ t in Ioc (0 : ℝ) 1, g t)‖ ≺ₛ 1 := by
  have hex : Ev (∃ t ∈ Icc (0 : ℝ) 1, ‖(∫ t in Ioc (0 : ℝ) 1, f t) -
      (∫ t in Ioc (0 : ℝ) 1, g t)‖ ≤ ‖f t - g t‖) := by
    have cf : Ev (ContinuousOn f (Icc (0 : ℝ) 1)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        (h t ht).1.mono fun hx => hx.continuousWithinAt
    have cg : Ev (ContinuousOn g (Icc (0 : ℝ) 1)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        (h t ht).2.1.mono fun hx => hx.continuousWithinAt
    filter_upwards [cf, cg] with _ cf cg
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      ((cf.sub cg).norm)
    refine ⟨t, ht, ?_⟩
    rw [← integral_sub (cf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine (norm_setIntegral_le_of_norm_le_const (C := ‖f t - g t‖) (by simp)
      (fun t ht => hm (Ioc_subset_Icc_self ht))).trans ?_
    simp
  obtain ⟨t, ht⟩ := ev_exists.mp hex
  obtain ⟨ht, hle⟩ := ev_and.mp ht
  ugrow [hle, (h t ht).2.2]

local notation "L" => (N ^ (-1 + gap))
local notation "R" => (N ^ (-1 + 2*gap))

variable {f g : Hy (X → ℝ)} {v : Hy X}

theorem Fast.cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Hy ℝ} {n : ℕ} {f : Hy (X → E)}
    (hf : Fast n b f) (hx : Here x) :
    Ev (ContinuousAt f x) := by
  filter_upwards [(hf _ hx).1, rates.1] with _ h hn
  have hc : ContinuousAt (fun y => f (x + N⁻¹ • y)) (N • (x - x)) := by
    simpa using h.continuousAt
  simpa only [Function.comp_def, inv_smul_smul₀ hn.ne', add_sub_cancel]
    using hc.comp (f := fun y => N • (y - x))
      (by fun_prop)

lemma close (hx : Here x) (hy : Here y) (hv : ‖v‖ ≐ₛ L)
    (h : ∀ x' y' : Hy X, Here x' → Here y' → Ev (y'-x' = y-x) →
      Ev (ContinuousAt f x') ∧ Ev (ContinuousAt g y') ∧ f x' - g y' ≺ₛ 1) :
    line f v x - line g v y ≺ₛ 1 := by
  have near (z : Hy X) (hz : Here z) (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
      Here (z + t • v) := by
    apply hz.more
    simp only [add_sub_cancel_left, norm_smul]
    simp only [mem_Icc] at ht
    unfold gap at hv
    ugrow [hv, ht, rates]
  have h' : ‖line f v x - line g v y‖ ≺ₛ 1 := by
    refine integral_close (f := fun t => f (x+t • v)) (g := fun t => g (y+t • v))
      fun t ht => ?_
    obtain ⟨cf, cg, he⟩ := h _ _ (near x hx t ht) (near y hy t ht)
      (.of_forall (add_sub_add_right_eq_sub ..))
    exact ⟨cf.mono fun hc => hc.comp (f := fun t => x+t • v) (by fun_prop),
      cg.mono fun hc => hc.comp (f := fun t => y+t • v) (by fun_prop),
      by ugrow [he]⟩
  ugrow [h']

/-- Short segment stability in rescaled windows. -/
def Steady (f : Hy (X → ℝ)) :=
  ∀ ⦃x y v : Hy X⦄, Here x → Here y → ‖y-x‖ ≲ₛ W → ‖v‖ ≐ₛ L →
    line f v y - line f v x ≺ₛ 1

/-- Replacing an integrand by a good approximation. -/
structure Copy (f g : Hy (X → ℝ)) : Prop where
  left {x : Hy X} : Here x → Ev (ContinuousAt f x) ∧ f x ≲ₛ 1
  right {x : Hy X} : Here x → Ev (ContinuousAt g x) ∧ g x ≲ₛ 1
  diff {x : Hy X} : Here x → f x - g x ≺ₛ 1

lemma Copy.steady (h : Copy f g) (hg : Steady g) : Steady f := by
  intro x y v hx hy he hv
  have hh (z : Hy X) (hz : Here z) : line f v z - line g v z ≺ₛ 1 := by
    apply close hz hz hv
    intro x' y' hx' hy' he
    refine ⟨(h.left hx').1, (h.right hy').1, ?_⟩
    simp only [sub_self, sub_eq_zero] at he
    have he' : Ev (f x' - g y' = f x' - g x') := he.mono fun e => by rw [e]
    ugrow [he', h.diff hx']
  have e : Ev (line f v y - line f v x = line f v y - line g v y
      + (line g v y - line g v x) - (line f v x - line g v x)) :=
    .of_forall (by intro; abel)
  ugrow [e, hg hx hy he hv, hh x hx, hh y hy]

lemma Copy.pair {f' g' : Hy (X → ℝ)} (h : Copy f g) (h' : Copy f' g')
    {b : Hy X} (hb : ‖b‖ ≲ₛ R) :
    Copy (fun z => f z * f' (z+b)) (fun z => g z * g' (z+b)) := by
  have more {x : Hy X} (hx : Here x) : Here (x+b) := by
    apply hx.more
    simp only [add_sub_cancel_left]
    unfold gap at hb
    ugrow [rates, hb]
  constructor
  · intro x hx
    obtain ⟨c, j⟩ := h.left hx
    obtain ⟨c', j'⟩ := h'.left (more hx)
    exact ⟨(c.and c').mono fun p => p.1.mul (p.2.comp (f := fun z => z+b)
      (continuousAt_id.add continuousAt_const)), by ugrow [j, j']⟩
  · intro x hx
    obtain ⟨c, j⟩ := h.right hx
    obtain ⟨c', j'⟩ := h'.right (more hx)
    exact ⟨(c.and c').mono fun p => p.1.mul (p.2.comp (f := fun z => z+b)
      (continuousAt_id.add continuousAt_const)), by ugrow [j, j']⟩
  · intro x hx
    have e : Ev (f x * f' (x+b) - g x * g' (x+b) =
        (f x - g x) * f' (x+b) + g x * (f' (x+b) - g' (x+b))) :=
      .of_forall (by intro; ring)
    ugrow [e, h.diff hx, h'.diff (more hx), (h.right hx).2, (h'.left (more hx)).2]

variable {m : Hy (X → G)}

lemma Fast.entry {k : ℕ} {c : Hy ℝ} (h : Fast k c m) (i j : Fin 4) :
    Fast k c (fun z => m z i j) :=
  fun _ hx => ((h _ hx).apply i).apply j

lemma Slow.steady (hs : Slow m) (hf : Fast 50 1 m) (i j : Fin 4) :
    Steady (fun z => m z i j) := by
  intro x y v hx hy he hv
  apply close hy hx hv
  intro z z' hz hz' he'
  refine ⟨(hf.entry i j).cont hz, (hf.entry i j).cont hz', ?_⟩
  have hd : ‖z-z'‖ ≲ₛ W := by
    have e : Ev (z-z' = y-x) := he'.mono fun e => by simpa using congrArg Neg.neg e
    vgrow [e, he]
  have hle : Ev (‖m z i j - m z' i j‖ ≤ ‖m z - m z'‖) :=
    .of_forall ((norm_le_pi_norm ((m z - m z') i) j).trans (norm_le_pi_norm _ _))
  ugrow [hs.shift z' z hz' hd, hle, small]

def swing (n r : ℝ) (a : Tensor) (x : X) : G := n • met (res r a) x

omit [Freq] in
lemma swing_eq_read {n r : ℝ} {a : Tensor} (ha : a 0 = 0) (x : X) (i j : Fin 4) :
    swing n r a x i j = read n a (.val, ix i j) (r • x) := by
  change n * a (r • x) (ix i j) = n * (Mass.jetS n a (r • x)).part .val (ix i j)
  rw [Mass.jetS, Jets.part_scale, show DiffSlot.val.order = 0 from rfl, pow_zero, one_smul]
  by_cases h : r • x = 0
  · rw [h, jPhys_origin, ha]; rfl
  · rw [jPhys_pos _ h, jham_val]

include hr

lemma segment (hx : Here x) (hv : ‖v‖ ≐ₛ L) : Segment (r • x) (r • v) := by
  constructor
  · filter_upwards [hr, hx.ne] with _ hr hx using smul_ne_zero hr.ne' hx
  · simp only [rad_smul, norm_smul]
    unfold gap at hv
    ugrow [rates, hr, hx.1, hv]
  · simp only [rad_smul, norm_smul]
    ugrow [hx.2, hv]

lemma swing_steady (ha : Music a) (i j : Fin 4) :
    Steady (fun z => swing N r a z i j) := by
  intro x y v hx hy _ hv
  have h (z : Hy X) (hz : Here z) : line (fun z => swing N r a z i j) v z ≺ₛ 1 := by
    have e : Ev (line (fun z => swing N r a z i j) v z =
        line (read N a (.val, ix i j)) (r • v) (r • z)) :=
      ha.nice.zero.mono fun h => by
        simp only [line, swing_eq_read h, smul_add, smul_comm r]
    ugrow [e, ha.cancel (.val, ix i j) (segment hr hz hv)]
  ugrow [h x hx, h y hy]

lemma swing_pair (ha : Music a) {b : Hy X} (hb : ‖b‖ ≲ₛ R) (i j k l : Fin 4) :
    Steady (fun z => swing N r a z i j * swing N r a (z+b) k l) := by
  intro x y v hx hy he hv
  have e : Ev (∀ z, line (fun z => swing N r a z i j * swing N r a (z+b) k l) v z =
      pair N a (.val, ix i j) (.val, ix k l) (r • b) (r • v) (r • z)) :=
    ha.nice.zero.mono fun h z => by
      simp only [line, pair, swing_eq_read h, smul_add, smul_comm r]
  have h₁ : dist (r • y) (r • x) ≲ₛ rad (r • y) * W := by
    simp only [rad_smul, dist_eq_norm, ← smul_sub, norm_smul]
    ugrow [he, hy.2]
  have h₂ : ‖r • b‖ ≲ₛ rad (r • y) * R := by
    simp only [rad_smul, norm_smul]
    ugrow [hb, hy.2]
  ugrow [ha.stable (.val, ix i j) (.val, ix k l) (segment hr hy hv) h₁ h₂,
    e.mono fun e => congrArg₂ (· - ·) (e y) (e x)]

omit hr

def diff (n r : ℝ) (d : Core) (h : Tensor) (x : X) : G :=
  n • (met (res r h) x - met (res r d.g) x)

lemma Fast.amp {f : Hy Tensor} {b : Hy ℝ} (hf : Fast 2000 b f)
    {g : Hy (X → G)} (h : Ev (∀ x, g x = N • mat (f x))) :
    Fast 50 (N*b) g := by
  intro x hx
  have j := ((hf x hx).map mat).const_smul (c := N) (.refl _)
  exact (j.of_le (.of_forall (by intro; decide))).congr
    (h.mono fun h => .of_forall fun _ => h _)

include hr

lemma Plays.osc_fast (hp : Plays d h a) : Fast 50 1 (diff N r d h) := by
  have h' := (hp.fast_sub hr).amp (g := diff N r d h)
    (.of_forall fun [_i : UIdx] x => by rw [map_sub]; rfl)
  exact fun x hx => (h' x hx).mono (by ugrow [])

lemma Plays.copy (hp : Plays d h a) (i j : Fin 4) :
    Copy (fun z => diff N r d h z i j) (fun z => swing N r a z i j) where
  left hx := by
    have hf := (hp.osc_fast hr).entry i j
    exact ⟨hf.cont hx, by ugrow [hf.val hx]⟩
  right hx := by
    have hf := ((hp.wave_fast hr).amp (g := swing N r a)
      (.of_forall (by intros; rfl))).entry i j
    exact ⟨hf.cont hx, by ugrow [hf.val hx]⟩
  diff {x} hx := by
    obtain ⟨b, hb, hf⟩ := hp.error_fast hr
    have hj := (hf.amp (g := fun x => diff N r d h x - swing N r a x) (.of_forall (by
      intros; rw [map_sub, map_sub, smul_sub]; rfl))).entry i j
    have he : ‖diff N r d h x i j - swing N r a x i j‖ ≲ₛ N*b := hj.val hx
    ugrow [he, hb, rates]

omit hr

/-! ## Collect the estimates -/

open Geometry Geometry.Kernel

structure Data (r : Hy ℝ) (d : Hy Core) (h : Hy Tensor) : Prop where
  fast : Fast 50 1 (diff N r d h)
  ric : Fast 50 1 (ricDiff (met (res r d.g)) (met (res r h)))
  steady (i j : Fin 4) : Steady (fun z => diff N r d h z i j)
  pairs {b : Hy X} (hb : ‖b‖ ≲ₛ R) (i j k l : Fin 4) :
    Steady (fun z => diff N r d h z i j * diff N r d h (z+b) k l)
  slow : Slow (ricDiff (met (res r d.g)) (met (res r h)))

lemma Slow.sub {f g : Hy (X → G)} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => f x - g x) where
  val x hx := by vgrow [hf.val x hx, hg.val x hx]
  shift x y hx hy := by
    have e : Ev (f y - g y - (f x - g x) = (f y - f x) - (g y - g x)) :=
      .of_forall (sub_sub_sub_comm ..)
    vgrow [e, hf.shift _ _ hx hy, hg.shift _ _ hx hy]

include hr in
lemma data [GeometryAPI] [CurvatureAPI] [Later] (ht : Tuned d h) : Data r d h := by
  obtain ⟨a, hp⟩ := plays ht
  exact {
    fast := hp.osc_fast hr
    ric := fun x hx => (sharpen (hp.ric_slow hr) (hp.ric_fast hr) x hx).sub
      (fast (fun _ => hp.g_ricci hr 50) x hx)
    steady := fun i j => (hp.copy hr i j).steady (swing_steady hr hp.music i j)
    pairs := fun hb i j k l => ((hp.copy hr i j).pair (hp.copy hr k l) hb).steady
      (swing_pair hr hp.music hb i j k l)
    slow := (hp.ric_slow hr).sub (slow (fun _ => hp.g_ricci hr 1)) }

/-! ## Finite test extraction -/

def expense (n r : ℝ) (d : Core) (h : Tensor) (x : X) :=
  jnorm 50 (fun z => diff n r d h (x + n⁻¹ • z)) 0 +
  jnorm 50 (fun z => ricDiff (met (res r d.g)) (met (res r h)) (x + n⁻¹ • z)) 0

lemma Data.expense (hd : Data r d h) (hx : Here x) :
    expense N r d h x ≲ₛ 1 :=
  (hd.fast x hx).2.add (hd.ric x hx).2

def stage (K e : Hy ℝ) : Hy Geometry.Kernel.Scale :=
  ⟨N⁻¹, L, K, e⟩

variable {K e : Hy ℝ}

lemma Steady.stable (hf : Steady f) (hx : Here x)
    (he : Ev (0 < e) ∧ 1 ≲ₛ e) :
    Ev (Kernel.Stable (stage K e) x f) := by
  simp only [Kernel.Stable, mean, stage, intervalIntegral.integral_of_le zero_le_one,
    mul_smul, Geometry.Kernel.Scale.shiftRadius]
  refine ev_forall.mpr fun v => ev_forall.mpr fun u => ev_imp.mpr fun hv =>
    ev_imp.mpr fun hv' => ev_imp.mpr fun hu => ?_
  change Ev (|line f (L • v) (x+u) - line f (L • v) x| < e)
  have hu' : ‖x+u-x‖ ≲ₛ W := by simp only [add_sub_cancel_left]; ugrow [hu, rates]
  have hy : Here (x+u) := hx.more (by ugrow [hu', small])
  have hv'' : ‖L • v‖ ≐ₛ L := by simp only [norm_smul]; ugrow [hv, hv']
  ugrow [hf hx hy hu' hv'', he]

lemma Data.test (hd : Data r d h) (hx : Here x)
    (he : Ev (0 < e) ∧ 1 ≲ₛ e) (hk : Ev (Music.expense N r d h x < K)) :
    Ev (Kernel.Test (stage K e) (met (res r d.g)) (met (res r h)) x) := by
  have ho : Ev (∀ i j, Kernel.Stable (stage K e) x fun z => diff N r d h z i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hd.steady i j).stable hx he
  have hr : Ev (∀ i j, Kernel.Stable (stage K e) x fun z =>
      ricDiff (met (res r d.g)) (met (res r h)) z i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hd.slow.steady hd.ric i j).stable hx he
  have hp : Ev (∀ w, ‖w‖ ≤ (stage K e).pairRadius → ∀ i j k l,
      Kernel.Stable (stage K e) x fun z => diff N r d h z i j * diff N r d h (z+w) k l) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    apply (hd.pairs _ i j k l).stable hx he
    simp only [Kernel.Scale.pairRadius, stage] at hw
    unfold gap at *
    ugrow [hw, rates]
  filter_upwards [hk, ho, hr, hp] with _ hk ho hr hp
  have ed : osc (stage K e) (met (res r d.g)) (met (res r h)) = diff N r d h := by
    funext z
    simp only [osc, stage, diff, inv_inv]
  constructor
  · rw [ed]
    exact ⟨(le_add_of_nonneg_right (jnorm_nonneg ..)).trans_lt hk, ho⟩
  · exact ⟨(le_add_of_nonneg_left (jnorm_nonneg ..)).trans_lt hk, hr⟩
  · rw [ed]
    exact hp

lemma stage_exists (k : ℕ) {M C : Hy ℝ} (hM : Ev (2 ≤ M))
    (hM' : M ≲ₛ 1) (hc : C ≲ₛ 1) :
    ∃ K e : Hy ℝ, (Ev (0 < e) ∧ 1 ≲ₛ e) ∧
      Ev ((stage K e).Good k ∧ M < K ∧
        (stage K e).reach < 1/(100*M) ∧ C < K) := by
  let K : Hy ℝ := 1 + |C| + |Real.log N| + M
  let e : Hy ℝ := (K^k)⁻¹ / 2
  have hl : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  have hk : K ≲ₛ 1 := by unfold K; ugrow [hl, hM', hc]
  have hp : K^k ≲ₛ 1 := (Budget.PowClosed.const k) hk
  have h : Ev (1 < K ∧ M < K ∧ C < K ∧ |Real.log N⁻¹| ≤ K) := by
    unfold K
    simp only [Real.log_inv, abs_neg]
    filter_upwards [hM] with _ hm
    have a := le_abs_self C
    have b := abs_nonneg C
    have l := abs_nonneg (Real.log N)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [a, b, l, hm]
  have hp' : Ev (0 < K^k) := h.mono fun h => pow_pos (zero_lt_one.trans h.1) _
  have he : Ev (0 < e) ∧ 1 ≲ₛ e := by unfold e; ugrow [hp, hp']
  refine ⟨K, e, he, ?_⟩
  have hg : Ev (0 < N⁻¹ ∧ N⁻¹ < 1 ∧ N⁻¹ * K^k < L ∧
      L ≤ N⁻¹ ^ (0.99 : ℝ)) := by
    unfold gap; ugrow [rates, hp]
  have hr : Ev ((stage K e).reach < 1/(100*M)) := by
    simp only [Kernel.Scale.reach, Kernel.Scale.pairRadius, Kernel.Scale.shiftRadius, stage]
    unfold gap
    ugrow [rates, hM, hM']
  filter_upwards [h, he.1, hg, hr, hp'] with _ h he hg hr hp
  refine ⟨⟨h.1, hg.1, hg.2.1, h.2.2.2, hg.2.2.1, hg.2.2.2, he, ?_⟩, h.2.1, hr, h.2.2.1⟩
  change (K^k)⁻¹ / 2 * K^k < 1
  rw [div_mul_eq_mul_div, inv_mul_cancel₀ hp.ne']
  norm_num

public theorem tests [GeometryAPI] [CurvatureAPI] [Later] {I : Type} [Nonempty I]
    {J : Hy (Set I)} {d : Hy (I → Core)} {h : Hy (I → Tensor)}
    (ht : ∀ i : Hy I, Ev (i ∈ J) → Tuned (d i) (h i))
    (k : ℕ) (M : Hy ℝ) (hM : Ev (2 ≤ M)) (hM' : M ≲ₛ 1) :
    Ev (∃ s : Kernel.Scale, s.Good k ∧ M < s.K ∧ s.reach < 1 / (100 * M) ∧
      ∀ i ∈ J, ∀ r : ℝ, 0 < r → ∀ z, rad z ∈ Set.Icc M⁻¹ M →
        Kernel.Test s (met (d i).g ∘ (r • ·)) (met (h i) ∘ (r • ·)) z) := by
  have hx {x : Hy X} (h : Ev (rad x ∈ Set.Icc M⁻¹ M)) : Here x := by
    simp only [mem_Icc] at h
    unfold Here
    ugrow [h, hM, hM']
  obtain ⟨C, hc, -, he⟩ := subpow.uniform
    (fun p : I × ℝ × X => p.1 ∈ J ∧ 0 < p.2.1 ∧ rad p.2.2 ∈ Icc M⁻¹ M)
    (fun p => expense N p.2.1 (d p.1) (h p.1) p.2.2) (fun _ => 1)
    fun p hp => (data (hp.mono fun q => q.2.1) (ht p.1 (hp.mono fun q => q.1))).expense
      (hx (hp.mono fun q => q.2.2))
  obtain ⟨K, e, he', hs⟩ := stage_exists k hM hM' (subpow.bound_one.mpr hc)
  simp only [abs_one, mul_one] at he
  refine ev_exists.mpr ⟨stage K e, ?_⟩
  rw [ev_and, ev_and, ev_and]
  refine ⟨hs.mono fun s => s.1, hs.mono fun s => s.2.1, hs.mono fun s => s.2.2.1,
    ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun r => ev_imp.mpr fun hr =>
    ev_forall.mpr fun x => ev_imp.mpr fun hm => (data hr (ht i hi)).test (hx hm) he' ?_⟩
  filter_upwards [hs, he, hi, hr, hm] with _ hs he hi hr hm
  exact ((le_abs_self _).trans (he (i, r, x) ⟨hi, hr, hm⟩)).trans_lt hs.2.2.2

/-! ## Cancellation for gradients

The `LineFade` condition involves first derivatives on segment
scales within the range of `Music`. -/

omit [Freq] in
lemma grad (i : Fin 4) (j : SymIx) (z : X) {n : ℝ} (hn : n ≠ 0)
    {a : Tensor} (ha : IsCd 2 a) :
    read n a (.grad i, j) z = rpd i a z j := by
  change n * ((Mass.jetS n a z).part (.grad i)) j = _
  rw [Mass.jetS, Jets.part_scale, show DiffSlot.order (.grad i) = 1 from rfl,
    pow_one, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hn]
  by_cases hz : z = 0
  · rw [hz, jPhys_origin, rpd_at_zero]; rfl
  rw [jPhys_eq hz (ha.contDiffAt hz),
    show DiffSlot.order (.grad i) = 1 from rfl, pow_one]
  rfl

public lemma point_ne (hx : Segment x v) {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    Ev (x + t • v ≠ 0) := by
  have hd : ‖t • v‖ ≺ₛ ‖x‖ := by
    have hv := hx.short
    unfold gap at hv
    simp only [mem_Icc] at ht
    vgrow [hx.ne, hv, ht, rates, Pay.rad_same (b := subpow) x]
  have h : Ev (0 < ‖x + t • v‖) := by vgrow! [hd]
  exact h.mono fun hi => norm_pos_iff.mp hi

lemma cancel_grad (ha : Music a) (hx : Segment x v) (i : Fin 4) :
    ‖∫ t in Ioc (0 : ℝ) 1, rpd i a (x + t • v)‖ ≺ₛ 1 := by
  let u : Hy T := ∫ t in Ioc (0 : ℝ) 1, rpd i a (x + t • v)
  have hm : ∃ j, Ev (‖u‖ ≤ ‖u j‖) := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun k =>
      let ⟨j, h⟩ := Finite.exists_max fun j => ‖@u k j‖
      ⟨j, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h⟩
  obtain ⟨j, hj⟩ := hm
  have h : Ev (‖u‖ ≤ |line (read N a (.grad i, j)) v x|) := by
    filter_upwards [hj, rates.1, ha.nice.cd (by ugrow [rates]) 2] with _ hj hn hc
    have hc' : IsCd 2 a := by simpa using hc
    simp only [line, grad _ _ _ hn.ne' hc']
    by_cases hi : IntegrableOn (fun t => rpd i a (x + t • v)) (Ioc (0 : ℝ) 1) volume
    · have e : (∫ t in Ioc (0 : ℝ) 1, rpd i a (x+t • v) j) = u j :=
        (ContinuousLinearMap.proj j : T →L[ℝ] ℝ).integral_comp_comm hi
      rw [e]; exact hj
    · rw [show u = 0 from integral_undef hi, norm_zero]
      exact abs_nonneg _
  change ‖u‖ ≺ₛ 1
  ugrow [h, ha.cancel (.grad i, j) hx]

lemma on_trace {b : Hy ℝ} (ha : CNice subpow N b a)
    (hx : Segment x v) (i : Fin 4)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    Ev (ContinuousAt (fun s => rpd i a (x+s • v)) t) := by
  filter_upwards [(ha.rpd Freq.large.bound i).cd (by ugrow [rates]) 1,
    point_ne hx ht] with _ h hne
  exact (h.contDiffAt hne).continuousAt.comp (f := fun s => x + s • v) (by fun_prop)

public theorem fade {a y : Hy Tensor} {δ : ℝ}
    (ha : Music a) (hδ : 0 < δ) (hy : CNice subpow N (N ^ (-1-δ)) (y-a)) :
    LineFade y := by
  have he : N ^ (-1-δ) ≺ₛ N⁻¹ := by
    simp only [← Real.rpow_neg_one]
    exact (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall (sub_lt_self _ hδ))
  have hny : CNice subpow N N⁻¹ y := by simpa using (hy.mono he.bound).add ha.nice
  intro ζ hlo hhi i x v hx hv
  have hs : Segment x (rad x • v) := by
    have hp : Ev (0 < rad x) := hx.mono fun hi => rad_pos_iff.mpr hi
    have h₁ : N⁻¹ ≺ₛ N ^ (-1 + ζ) := by
      simp only [← Real.rpow_neg_one]
      exact (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr
        (.of_forall (lt_add_of_pos_right _ hlo))
    have h₂ : N ^ (-1 + ζ) ≺ₛ L := (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr
      (.of_forall (by intro; gcongr))
    exact ⟨hx, by vgrow [hp, hv, h₁], by vgrow [hv, h₂]⟩
  have hdiff := integral_close (f := fun t => rpd i y (x+t • rad x • v))
    (g := fun t => rpd i a (x+t • rad x • v)) fun t ht =>
      ⟨on_trace hny hs i ht, on_trace ha.nice hs i ht, by
        let z : Hy X := x+t • rad x • v
        have e : Ev (rpd i (y-a) z = rpd i y z - rpd i a z) := by
          have hn : Ev (N ≠ 0) := by ugrow [rates]
          filter_upwards [hny.cd hn 1, ha.nice.cd hn 1] with _ h h'
          rw [rpd_sub i (by simpa using h) (by simpa using h')]
          rfl
        change ‖rpd i y z - rpd i a z‖ ≺ₛ 1
        vgrow [e, (hy.rpd Freq.large.bound i).val z, he, rates]⟩
  simp only [mul_smul]
  vgrow! [hdiff, cancel_grad ha hs i]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Music
