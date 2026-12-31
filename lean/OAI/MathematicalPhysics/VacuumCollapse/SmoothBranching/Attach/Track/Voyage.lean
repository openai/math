module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pace.AnalysisPaceBlend

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Moving gauge and limits for actual voyages

Roll along the family according to the schedule. Use a blended
center and scale. We have three small quantities (besides the
parameter):

* splitting height, of order square root of initial parameter δ;
* `mid`, of order `δ^(3/4)`;
* an *elastic* scale `slack`, tending to zero arbitrarily slowly.

We will bound jets at elastic scale, but value more tightly, via
barriers roughly 1.5 splitting heights out in each direction. Early
on, a slow increase in width absorbs errors small at `mid` scale.
Far out, the frozen barriers already suffice because errors are
small at `δ` scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set _root_.Filter Graph
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Blending and pace -/

open Graph.HJ (shift)

def roll (r : Run) (P : ℝ) (L : Knob → Q → ℝ) :=
  Pace.blend P (fun i => L (r.u i.1 i.2))

namespace Drive.RegularFamily

variable {d : Drive} {L} (h : d.RegularFamily L)
include h

lemma cd (u) : ContDiff ℝ (d.k + 4 : ℕ) (L u) :=
  contDiff_iff_contDiffAt.mpr fun q => (h.tends u q).contDiffAt

lemma roll_cd (hp : 0 < d.P) (r : Run) (j) :
    ContDiff ℝ (d.k + 4 : ℕ) (roll r d.P L j) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  obtain ⟨n, hn⟩ := Pace.near_cycle hp q
  refine ((h.cd (r.u j n)).add (((Pace.weight_cd d.P n).of_le (ceiling _)).mul
    ((h.cd (r.u j (n+1))).sub (h.cd (r.u j n))))).contDiffAt.congr_of_eventuallyEq ?_
  exact hn.mono fun _ => Pace.blend_formula hp _ j n _

end Drive.RegularFamily

def Fine (d : Drive) (L : Knob → Q → ℝ) (δ pace : ℝ) :=
  ∀ k ≤ d.k + 4, ∀ u v, dist u v ≤ pace →
    ∀ q ∈ Metric.closedBall 0 (δ⁻¹),
      dist (iteratedFDeriv ℝ k (L u) q) (iteratedFDeriv ℝ k (L v) q) ≤ δ * δ

namespace Drive.RegularFamily

variable {d : Drive} {L} (h : d.RegularFamily L)
include h

lemma fine (δ : ℝ) (hp : 0 < δ) : ∀ᶠ pace in 𝓝 0, Fine d L δ pace := by
  apply (eventually_all_finite (finite_le_nat (d.k + 4))).mpr
  intro k hk
  have c : Continuous (fun p : Knob × Q => iteratedFDeriv ℝ k (L p.1) p.2) := by
    refine continuous_iff_continuousAt.mpr fun ⟨u,q⟩ => ?_
    rw [ContinuousAt, nhds_prod_eq]
    exact (h.tends u q).tendsto_jet k (by exact_mod_cast (show k ≤ d.k + 4 from hk))
  obtain ⟨r, hr, hc⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod (isCompact_closedBall 0 δ⁻¹)).uniformContinuousOn_of_continuous
      c.continuousOn)) _ (mul_pos hp hp)
  refine (gt_mem_nhds hr).mono fun p hp u v huv q hq =>
    (hc (u,q) ⟨mem_univ _, hq⟩ (v,q) ⟨mem_univ _, hq⟩ ?_).le
  simpa [Prod.dist_eq] using huv.trans_lt hp

variable {r : Run} {pace} (hr : r.OK d pace)
  (hf : ∀ δ : Knob, 0 < δ → Fine d L δ (pace δ))
  {ι : Type} {l : Filter ι} {j : ι → ℕ} (hj : Tendsto j l atTop) (n : ι → ℤ)
include hr hf hj

lemma neighbor (q) :
    TendsCAt (d.k + 4 : ℕ) l
      (fun i => (r.δ (j i) : ℝ)⁻¹ • (L (r.u (j i) (n i + 1)) - L (r.u (j i) (n i)))) 0 q := by
  refine ⟨contDiffAt_const, fun le _ => .of_forall fun _ =>
    (((h.cd _).sub (h.cd _)).const_smul (_ : ℝ)).contDiffAt.of_le le, fun k hk => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  have xt : Tendsto (fun p => (r.δ (j p.1) : ℝ)) (l ×ˢ 𝓝 q) (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      ((hr.δ_lim.mono_right nhdsWithin_le_nhds).comp (hj.comp tendsto_fst))
  refine squeeze_zero_norm' ?_ xt
  filter_upwards [(tendsto_snd.norm.mul xt).eventually
    (gt_mem_nhds (show ‖q‖ * (0:ℝ) < 1 by simp))] with ⟨i,x⟩ hp
  have pos : 0 < (r.δ (j i) : ℝ) := hr.δ_pos _
  have cd u := ((h.cd u).of_le hk).contDiffAt (x := x)
  have cs u v : ContDiffAt ℝ k (L u - L v) x := (cd u).sub (cd v)
  rw [iteratedFDeriv_const_smul_apply (cs _ _), iteratedFDeriv_sub_apply (cd _) (cd _),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos, ← dist_eq_norm_sub,
    dist_comm]
  refine hf _ (hr.δ_pos _) k (by exact_mod_cast hk) _ _ (hr.slow _ _) _ ?_
  rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ pos]
  exact hp.le

lemma offset (q) (k : ℤ) :
    TendsCAt (d.k + 4 : ℕ) l
      (fun i => (r.δ (j i) : ℝ)⁻¹ • (L (r.u (j i) (n i + k)) - L (r.u (j i) (n i)))) 0 q := by
  induction k using Int.inductionOn' with
  | b => exact 0
  | zero =>
      simp
      exact tendsCAt_fixed
  | succ k _ ih =>
      refine ((h.neighbor hr hf hj (fun i => n i + k) q).add ih).congr (.of_forall fun p => ?_)
        (.of_forall fun _ => zero_add _)
      simp only [← add_assoc, ← Pi.add_apply, ← smul_add, sub_add_sub_cancel]
  | pred k _ ih =>
      refine (ih.sub (h.neighbor hr hf hj (fun i => n i + (k - 1)) q)).congr
        (.of_forall fun p => ?_) (.of_forall fun _ => sub_zero _)
      rw [add_assoc, sub_add_cancel]
      simp only [← Pi.sub_apply, ← smul_sub, sub_sub_sub_cancel_left]

lemma roll_error (hp : 0 < d.P) (q) :
    TendsCAt (d.k + 4 : ℕ) l
      (fun i => (r.δ (j i) : ℝ)⁻¹ •
        (shift (n i * d.P) (roll r d.P L (j i)) - L (r.u (j i) (n i)))) 0 q := by
  obtain ⟨k, e⟩ := Pace.near_cycle hp q
  let T := h.offset hr hf hj n q
  refine ((T k).add (((Pace.weight_cd d.P k).of_le (ceiling _)).contDiffAt.tendsCAt.mul
    ((T (k+1)).sub (T k)))).congr ?_ (.of_forall fun _ => by simp)
  filter_upwards [tendsto_snd.eventually e] with ⟨i,x⟩ hx
  have s := Pace.shift_blend (f := fun p => L (r.u p.1 p.2)) hp (fun _ => h.period _) (j i, n i)
    k x hx
  simp only [Pace.shiftPanel, Pace.offset] at s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, HJ.shift_eq, roll]
  rw [add_comm (_, _) x, s]
  ring

end Drive.RegularFamily

lemma roll_seam {P} (hp : 0 < P) (r) (L) (j) (x) :
    roll r P L j (0, x) = L (r.u j 0) (0, x) := by
  have w : Pace.weight P 0 (0, x) = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  rw [roll, Pace.blend_formula hp _ _ 0 _ (by simp [hp]), w, zero_mul, add_zero]

lemma Guide.OK.familyR {d : Drive} {g : Guide d} (h : g.OK) : d.RegularFamily d.r :=
  ⟨fun u q => (h.drive.r_tends u q).of_le (by norm_cast; omega), h.drive.sheet⟩

/-! ## Setting the scales -/

structure Voyage (d : Drive) where
  g : Guide d
  pace : Knob → ℝ
  r : Run
  slack : ℕ → ℝ

namespace Voyage

variable {d : Drive} (v : Voyage d)

abbrev h (j) := v.g.seed.ht (v.r.δ j)

structure OK : Prop where
  guide : v.g.OK
  fineR (δ : Knob) : 0 < δ → Fine d d.r δ (v.pace δ)
  fineL (δ : Knob) : 0 < δ → Fine d v.g.L δ (v.pace δ)
  run : v.r.OK d v.pace
  slack_pos (j) : 0 < v.slack j
  slack_lim : Tendsto v.slack atTop (𝓝 0)
  room : Tendsto (fun j => v.h j / v.slack j) atTop (𝓝 0)
  initial_err (q) : TendsCAt (d.k + 4 : ℕ) atTop
    (fun j => (v.slack j)⁻¹ • (d.r (v.r.δ j) - d.r 0)) 0 q

private lemma magnify {F : ℕ → Q → ℝ} {k : ℕ}
    (h : ∀ q, TendsCAt k atTop F 0 q) :
    ∀ᶠ p in Pace.sluggish, ∀ q, TendsCAt k atTop (fun j => (p.d (j,0))⁻¹ • F j) 0 q := by
  have k := Pace.accelC isOpen_univ (fun q _ => (h q).reindex Pace.tendsto_depth) 1
  have e : Tendsto (fun j => (j, (0:ℤ))) atTop deep := tendsto_deeper_of_fst tendsto_id
  refine k.mono fun p hp q => ?_
  simpa [Pace.depth] using! (hp q (mem_univ _)).reindex e

theorem prepare {g : Guide d} (h : g.OK) :
    ∃ pace : Knob → ℝ, (∀ x, 0 < pace x) ∧ ∀ r : Run, r.OK d pace →
      ∃ slack, (Voyage.mk g pace r slack).OK := by
  have fine (x : Knob) : ∃ p > 0, 0 < x → Fine d d.r x p ∧ Fine d g.L x p := by
    by_cases hp : 0 < x
    · obtain ⟨p, pp, f⟩ := ((show ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p from self_mem_nhdsWithin).and
        (((h.familyR.fine x hp).and (h.reg.fine x hp)).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨p, pp, fun _ => f⟩
    · exact ⟨1, one_pos, fun e => (hp e).elim⟩
  choose pace pos f using fine
  refine ⟨pace, pos, fun r hr => ?_⟩
  have height := (h.seed.ht_lim.comp hr.δ_lim).mono_right nhdsWithin_le_nhds
  have err (q) : TendsCAt (d.k + 4 : ℕ) atTop (fun j => d.r (r.δ j) - d.r 0) 0 q := by
    have k := (h.familyR.tends _ q).reindex (hr.δ_lim.mono_right nhdsWithin_le_nhds)
    simpa using! k.sub k.contDiffAt.tendsCAt
  obtain ⟨p, room, initial⟩ := ((magnify (k := 0) (fun _ => tendsCAt_const height)).and
    (magnify err)).exists
  refine ⟨fun j => p.d (j,0), h, fun x hx => (f x hx).1, fun x hx => (f x hx).2, hr,
    fun j => p.d_pos _, p.tendsto_d.comp (tendsto_deeper_of_fst tendsto_id), ?_, initial⟩
  simpa [div_eq_inv_mul] using! (room 0).tendsto_apply tendsto_const_nhds

def logistic (t : ℝ) := 1 / (1 + Real.exp (-t))
def taper (t : ℝ) := logistic t - 1 / 2

def tiny (δ : Knob) := Real.sqrt (Real.sqrt δ)

def swell (j) (t : ℝ) := 1 + tiny (v.r.δ j) * taper t

/-- Barrier width (in units of the guide). -/
def w (j) (t : ℝ) := 1.5 * v.h j * v.swell j t

def sheet (j) := roll v.r d.P d.r j
def L (j) := roll v.r d.P v.g.L j

def gauge (j : ℕ) : Gauge where
  center q := v.sheet j q - v.w j q.1 ^ 2 * v.g.seed.D q
  scale q := v.slack j * v.swell j q.1 * v.L j q

/-- Barrier at constant height ±A. -/
def A (j) := 1.5 * v.h j / v.slack j

lemma tiny_cont : Continuous tiny := continuous_subtype_val.sqrt.sqrt

lemma tiny_lim : Tendsto tiny (𝓝[>] 0) (𝓝 0) := by
  simpa [tiny] using (tiny_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi _))

lemma tiny_le (δ) : tiny δ ≤ 1 := by simpa [tiny] using δ.property.2

lemma tiny_pos {δ} (h : 0 < δ) : 0 < tiny δ :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)

lemma mid_lim : Tendsto mid (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous mid := continuous_subtype_val.sqrt.mul tiny_cont
  simpa [mid] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi _))

lemma mid_pos {δ} (h : 0 < δ) : 0 < mid δ :=
  mul_pos (Real.sqrt_pos.mpr h) (tiny_pos h)

lemma mid_tiny (δ) : mid δ * tiny δ = δ := by
  rw [mid, tiny, mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _),
    Real.mul_self_sqrt δ.property.1]

lemma logistic_range (t) : logistic t ∈ Icc 0 1 := by
  unfold logistic
  exact ⟨by positivity, div_le_self zero_le_one (by simp; positivity)⟩

lemma taper_zero : taper 0 = 0 := by norm_num [taper, logistic]

lemma taper_cd {n} : ContDiff ℝ n taper :=
  (contDiff_const.div (contDiff_const.add contDiff_id.neg.exp)
    (fun _ => by dsimp; positivity)).sub contDiff_const

lemma taper_deriv (t) : 0 < deriv taper t := by
  have k := ((hasDerivAt_const t (1:ℝ)).div
    ((hasDerivAt_const _ 1).add (hasDerivAt_id' t).neg.exp)
    (by dsimp; positivity)).sub_const ((1:ℝ) / 2)
  exact k.deriv.symm ▸ (by simp; positivity)

lemma taper_limit {ι : Type} (l : Ultrafilter ι) (t : ι → ℝ) (n) :
    ∃ f, ∀ x, TendsCAt n l (fun i y => taper (t i + y)) f x := by
  let F (u x : ℝ) := u / (u + (1 - u) * Real.exp (-x)) - 1 / 2
  have e (t x) : taper (t + x) = F (logistic t) x := by
    unfold taper F logistic
    rw [neg_add, Real.exp_add]
    rw [sub_left_inj, show 1 - 1 / (1 + Real.exp (-t)) = Real.exp (-t) / (1 + Real.exp (-t)) by
      field_simp; ring]
    field_simp
  obtain ⟨u, hu, k⟩ := compact_lim (u := l) isCompact_Icc (.of_forall fun i => logistic_range (t i))
  refine ⟨F u, fun x => ?_⟩
  have pos : 0 < u + (1 - u) * Real.exp (-x) := by
    have nn := sub_nonneg.mpr hu.2
    rcases hu.1.eq_or_lt with rfl|lt
    · simpa using Real.exp_pos (-x)
    · positivity
  simp_rw [e]
  exact ((tendsCAt_const k).div ((tendsCAt_const k).add
    ((tendsCAt_fixed.sub (tendsCAt_const k)).mul
      (contDiff_id.neg.exp.contDiffAt.tendsCAt))) pos.ne').sub tendsCAt_fixed

lemma swell_pos (j t) : 0 < v.swell j t := by
  have lt := mul_nonneg (Real.sqrt_nonneg _) (logistic_range t).1
    (a := tiny (v.r.δ j))
  unfold swell taper
  linarith [tiny_le (v.r.δ j)]

lemma swell_zero (j) : v.swell j 0 = 1 := by simp [swell, taper_zero]

lemma swell_cd (j) {n} : ContDiff ℝ n (v.swell j) :=
  contDiff_const.add (contDiff_const.mul taper_cd)

lemma w_cd (j) {n} : ContDiff ℝ n (v.w j) := contDiff_const.mul (v.swell_cd j)

lemma w_deriv (j t) :
    deriv (v.w j) t = mid (v.r.δ j) * (1.5 * v.g.seed.factor * deriv taper t) := by
  have k := ((hasDerivAt_const t (1:ℝ)).add
    (((taper_cd (n := 1)).differentiable one_ne_zero t).hasDerivAt.const_mul
      (tiny (v.r.δ j)))).const_mul (1.5 * v.h j)
  refine k.deriv.trans ?_
  unfold h Seed.ht tiny mid
  ring

namespace OK

variable {v} (ok : v.OK)
include ok

lemma drive : d.OK := ok.guide.drive
lemma h_pos (j) : 0 < v.h j := ok.guide.seed.ht_pos (ok.run.δ_pos j)
lemma h_lim : Tendsto v.h atTop (𝓝 0) :=
  (ok.guide.seed.ht_lim.comp ok.run.δ_lim).mono_right nhdsWithin_le_nhds

lemma A_pos (j) : 0 < v.A j := div_pos (mul_pos (by norm_num) (ok.h_pos j)) (ok.slack_pos j)

lemma A_lim : Tendsto v.A atTop (𝓝 0) := by
  unfold A
  simpa [mul_div_assoc] using ok.room.const_mul 1.5

lemma w_pos (j t) : 0 < v.w j t :=
  mul_pos (mul_pos (by norm_num) (ok.h_pos _)) (v.swell_pos _ _)

lemma dw_pos (j t) : 0 < deriv (v.w j) t := by
  rw [w_deriv]
  exact mul_pos (mid_pos (ok.run.δ_pos j)) (mul_pos
    (mul_pos (by norm_num) ok.guide.seed.factor_pos) (taper_deriv _))

lemma L_pos (j) (q : Q) (hq : rad q.2 = 1) : 0 < v.L j q :=
  (convex_Ioi (0 : ℝ)).add_smul_sub_mem ((ok.guide.width _).pos _ hq)
    ((ok.guide.width _).pos _ hq)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma scale_pos (j) (q : Q) (hq : rad q.2 = 1) : 0 < (v.gauge j).scale q :=
  mul_pos (mul_pos (ok.slack_pos _) (v.swell_pos _ _)) (ok.L_pos _ _ hq)

lemma sheet_cd (j) : ContDiff ℝ (d.k + 4 : ℕ) (v.sheet j) :=
  ok.guide.familyR.roll_cd ok.drive.P_pos _ _

lemma L_cd (j) : ContDiff ℝ (d.k + 4 : ℕ) (v.L j) :=
  ok.guide.reg.roll_cd ok.drive.P_pos _ _

lemma center_cd (j) : ContDiff ℝ (d.k + 4 : ℕ) (v.gauge j).center :=
  (ok.sheet_cd j).sub ((((v.w_cd j).comp contDiff_fst).pow 2).mul ok.guide.seed.D_cd)

lemma scale_cd (j) : ContDiff ℝ (d.k + 4 : ℕ) (v.gauge j).scale :=
  (contDiff_const.mul ((v.swell_cd j).comp contDiff_fst)).mul (ok.L_cd j)

end OK

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {l : Filter ι} {n : ℕ∞ω}
  {a b : ι → ℝ} {U V : ι → E → F} {x : E}

private lemma restore {W} (hp : ∀ i, 0 < a i) (ha : Tendsto a l (𝓝 0))
    (hv : TendsCAt n l V W x)
    (he : TendsCAt n l (fun i => (a i)⁻¹ • (U i - V i)) 0 x) :
    TendsCAt n l U W x := by
  refine (((tendsCAt_const ha).smul he).add hv).congr (.of_forall fun p => ?_)
    (.of_forall fun _ => by simp)
  rw [Pi.smul_apply, smul_inv_smul₀ (hp _).ne', Pi.sub_apply, sub_add_cancel]

private lemma rebase {c} (hp : ∀ i, 0 < a i)
    (k : Tendsto (fun i => a i / b i) l (𝓝 c))
    (he : TendsCAt n l (fun i => (a i)⁻¹ • U i) 0 x) :
    TendsCAt n l (fun i => (b i)⁻¹ • U i) 0 x := by
  refine ((tendsCAt_const k).smul he).congr (.of_forall fun p => ?_) (.of_forall fun _ => smul_zero _)
  rw [Pi.smul_apply, div_eq_inv_mul, mul_smul, smul_inv_smul₀ (hp _).ne']; rfl

end

/-! ## Limits with respect to epoch shifts -/

structure Frame {ι : Type} (l : Ultrafilter ι) where
  ok : v.OK
  j : ι → ℕ
  n : ι → ℤ
  u₀ : Knob
  late : Tendsto j l atTop
  knob : Tendsto (fun i => v.r.u (j i) (n i)) l (𝓝 u₀)

namespace Frame

variable {v} {ι : Type} {l : Ultrafilter ι} (f : v.Frame l)

abbrev t (i) := f.n i * d.P
abbrev u (i) := v.r.u (f.j i) (f.n i)
abbrev δ (i) := v.r.δ (f.j i)

def point (i : ι) (q : Q) : Q := (f.t i + q.1, q.2)
def G (i) := slide (f.t i) (v.r.g (f.j i))
def R (i) := shift (f.t i) (v.sheet (f.j i))
def L (i) := shift (f.t i) (v.L (f.j i))
def W (i) (q) := v.w (f.j i) (f.point i q).1
def S (i) (q) := v.swell (f.j i) (f.point i q).1
def gauge (i) := (v.gauge (f.j i)).shift (f.t i)

/-- Which scale to use for error comparison. -/
def Test (z : Knob → ℝ) := z = mid ∨ z = (↑) ∧ Tendsto f.n l atTop

lemma δ_pos (i) : 0 < f.δ i := f.ok.run.δ_pos _
lemma δ_lim : Tendsto f.δ l (𝓝[>] 0) := f.ok.run.δ_lim.comp f.late

lemma D (i q) : v.g.seed.D (f.point i q) = v.g.seed.D q := by
  have e : f.point i q = q + f.n i • (d.P, (0:Ang)) := by
    cases q; simp [point, t, add_comm]
  rw [e, f.ok.guide.seed.gauge.D_period.zsmul]

lemma S_lim (q) : TendsCAt (d.k + 4 : ℕ) l f.S (fun _ => 1) q := by
  obtain ⟨g, hg⟩ := taper_limit l f.t (d.k + 4 : ℕ)
  simpa using! (tendsCAt_fixed (c := 1)).add
    ((tendsCAt_const (tiny_lim.comp f.δ_lim)).mul
      (tendsCAt_fst.andThen (x := q) (hg q.1)))

lemma W_lim (q) : TendsCAt (d.k + 4 : ℕ) l f.W 0 q := by
  simpa using! ((tendsCAt_fixed (c := (1.5:ℝ))).mul
    (tendsCAt_const (f.ok.h_lim.comp f.late))).mul (f.S_lim q)

lemma W_sq (i q) :
    f.W i q ^ 2 = (f.δ i : ℝ) * (1.5 * v.g.seed.factor * f.S i q) ^ 2 := by
  unfold W S w h
  rw [mul_pow, mul_pow, Seed.ht_sq]
  unfold δ
  ring

lemma W_small (q) : TendsCAt (d.k + 4 : ℕ) l
    (fun i p => (mid (f.δ i))⁻¹ * (f.W i p)^2) 0 q := by
  refine ((tendsCAt_const (tiny_lim.comp f.δ_lim)).mul
    (((tendsCAt_fixed (c := 1.5 * v.g.seed.factor)).mul (f.S_lim q)).pow 2)).congr
      (.of_forall fun p => ?_) (.of_forall fun _ => zero_mul _)
  rw [W_sq, ← mid_tiny, mul_assoc (mid _), inv_mul_cancel_left₀ (mid_pos (f.δ_pos _)).ne']
  rfl

variable {z : Knob → ℝ}

lemma ratio (hz : f.Test z) :
    ∃ c, Tendsto (fun i => (f.δ i : ℝ) / z (f.δ i)) l (𝓝 c) := by
  rcases hz with rfl|⟨rfl, -⟩
  · exact ⟨0, (tiny_lim.comp f.δ_lim).congr (fun i => by
      rw [← mid_tiny, mul_div_cancel_left₀ _ (mid_pos (f.δ_pos _)).ne']; rfl)⟩
  · exact ⟨1, tendsto_const_nhds.congr fun i =>
      (div_self (show 0 < (f.δ i : ℝ) from f.δ_pos i).ne').symm⟩

lemma G_err (hz : f.Test z) (p) : TendsCAt (d.k + 4 : ℕ) l
    (fun i => (z (f.δ i))⁻¹ • (f.G i - d.g (f.u i))) 0 p :=
  f.ok.run.err l f.j f.n z f.late hz p

lemma R_err (hz : f.Test z) (q) : TendsCAt (d.k + 4 : ℕ) l
    (fun i => (z (f.δ i))⁻¹ • (f.R i - d.r (f.u i))) 0 q := by
  obtain ⟨_, k⟩ := f.ratio hz
  exact rebase (a := fun i => (f.δ i : ℝ)) f.δ_pos k (f.ok.guide.familyR.roll_error
    f.ok.run f.ok.fineR f.late f.n f.ok.drive.P_pos q)

lemma L_err (hz : f.Test z) (q) : TendsCAt (d.k + 4 : ℕ) l
    (fun i => (z (f.δ i))⁻¹ • (f.L i - v.g.L (f.u i))) 0 q := by
  obtain ⟨_, k⟩ := f.ratio hz
  exact rebase (a := fun i => (f.δ i : ℝ)) f.δ_pos k (f.ok.guide.reg.roll_error
    f.ok.run f.ok.fineL f.late f.n f.ok.drive.P_pos q)

lemma center_err (q) : TendsCAt (d.k + 4 : ℕ) l
    (fun i => (mid (f.δ i))⁻¹ • ((f.gauge i).center - d.r (f.u i))) 0 q := by
  refine ((f.R_err (Or.inl rfl) q).sub
    ((f.W_small q).mul f.ok.guide.seed.D_cd.contDiffAt.tendsCAt)).congr
      (.of_forall fun p => ?_) (.of_forall fun _ => by simp)
  obtain ⟨i,p⟩ := p
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change _ = _ * (f.R i p - f.W i p ^ 2 * v.g.seed.D (f.point i p) - _)
  rw [f.D]
  ring

lemma G_ref (p) : TendsCAt (d.k + 4 : ℕ) l (fun i => d.g (f.u i)) (d.g f.u₀) p :=
  ((f.ok.drive.g_tends _ _).of_le (by norm_cast; omega)).reindex f.knob

lemma R_ref (p) : TendsCAt (d.k + 4 : ℕ) l (fun i => d.r (f.u i)) (d.r f.u₀) p :=
  (f.ok.guide.familyR.tends _ _).reindex f.knob

lemma L_ref (p) : TendsCAt (d.k + 4 : ℕ) l (fun i => v.g.L (f.u i)) (v.g.L f.u₀) p :=
  (f.ok.guide.reg.tends _ _).reindex f.knob

lemma G_lim (p) : TendsCAt (d.k + 4 : ℕ) l f.G (d.g f.u₀) p :=
  restore (fun _ => mid_pos (f.δ_pos _)) (mid_lim.comp f.δ_lim) (f.G_ref _) (f.G_err (Or.inl rfl) _)

lemma R_lim (p) : TendsCAt (d.k + 4 : ℕ) l f.R (d.r f.u₀) p :=
  restore (fun _ => mid_pos (f.δ_pos _)) (mid_lim.comp f.δ_lim) (f.R_ref _) (f.R_err (Or.inl rfl) _)

lemma L_lim (p) : TendsCAt (d.k + 4 : ℕ) l f.L (v.g.L f.u₀) p :=
  restore (fun _ => mid_pos (f.δ_pos _)) (mid_lim.comp f.δ_lim) (f.L_ref _) (f.L_err (Or.inl rfl) _)

lemma center_lim (q) :
    TendsCAt (d.k + 4 : ℕ) l (fun i => (f.gauge i).center) (d.r f.u₀) q :=
  restore (fun _ => mid_pos (f.δ_pos _)) (mid_lim.comp f.δ_lim) (f.R_ref _) (f.center_err q)

lemma scale_lim (q) :
    TendsCAt (d.k + 4 : ℕ) l (fun i => (f.gauge i).scale) 0 q := by
  simpa using! ((tendsCAt_const (f.ok.slack_lim.comp f.late)).mul (f.S_lim q)).mul (f.L_lim q)

lemma width_lim (q) : TendsCAt (d.k + 4 : ℕ) l
    (fun i => (v.slack (f.j i))⁻¹ • (f.gauge i).scale) (v.g.L f.u₀) q := by
  refine ((f.S_lim q).mul (f.L_lim q)).congr (.of_forall fun p => ?_)
    (.of_forall fun _ => one_mul _)
  rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (f.ok.slack_pos _).ne', ← mul_assoc]
  rfl

lemma mid_room : Tendsto (fun i => mid (f.δ i) / v.slack (f.j i)) l (𝓝 0) := by
  have k := ((f.ok.room.comp f.late).mul (tiny_lim.comp f.δ_lim)).div_const v.g.seed.factor
  rw [zero_mul, zero_div] at k
  refine k.congr fun i => ?_
  simp only [Function.comp, h, Seed.ht, mid, tiny, δ]
  have hp := f.ok.guide.seed.factor_pos.ne'
  field_simp

variable [SpeedAPI]

lemma residual (q : Q) (hq : rad q.2 = 1) : TendsCAt (d.k + 3 : ℕ) l
    (fun i => (v.slack (f.j i))⁻¹ •
      (Aj.res (speed (f.G i)) (f.gauge i).center ∘ Aj.proj)) 0 q := by
  have le : (↑(d.k + 3 : ℕ) : ℕ∞ω) ≤ ↑(d.k + 4 : ℕ) := by norm_cast; omega
  have k := res_negligible (ceiling (d.k+3)) (nz hq) (f.ok.drive.pos f.u₀ hq) (f.ok.drive.sliced _ _)
    (f.center_lim q) (f.R_ref q) (c := fun i => (mid (f.δ i))⁻¹) (f.center_err q)
    ((f.G_lim _).of_le le) (f.G_ref _) ((f.G_err (Or.inl rfl) _).of_le le)
  refine rebase (fun i => mid_pos (f.δ_pos i)) f.mid_room ?_
  have c : TendsCAt (d.k+3 : ℕ) (l : Filter ι) (fun _ => Aj.proj) Aj.proj q :=
    (Aj.cd_proj hq).tendsCAt
  rw [← Aj.proj_eq hq] at k
  refine (c.andThen k).congr (.of_forall fun p => ?_) .rfl
  have e : Aj.res (speed (d.g (f.u p.1))) (d.r (f.u p.1)) (Aj.proj p.2) = 0 :=
    f.ok.drive.null _ _ (Aj.proj_mem _)
  rw [e, sub_zero]
  rfl

theorem blowup : Gauge.Blowup (d.k + 3 : ℕ) l f.gauge f.G (d.Γ f.u₀)
    (d.g f.u₀) (v.g.L f.u₀) (fun i => v.slack (f.j i)) where
  le := ceiling _
  width _ := f.ok.drive.rim _
  pos := (f.ok.guide.width _).pos
  sliced _ _ := f.ok.drive.sliced _ _
  small := tendsto_nhdsWithin_iff.mpr ⟨f.ok.slack_lim.comp f.late,
    .of_forall fun _ => f.ok.slack_pos _⟩
  metric _ _ := f.G_lim _
  center _ _ := f.center_lim _
  scale _ _ := f.width_lim _
  residual := f.residual

end Frame

/-! ## Barriers -/

def H (K τ : ℝ) (j) := (v.gauge j).elastic (v.r.g j) K τ

namespace Frame

variable {v} {ι : Type} {l : Ultrafilter ι} (f : v.Frame l)

lemma H_shift (i K τ) :
    shift (f.t i) (v.H K τ (f.j i)) = (f.gauge i).elastic (f.G i) K τ := by
  rw [H, Gauge.elastic_shift]
  have e : (fun p => v.r.g (f.j i) (tx (f.t i) 0 + p)) = f.G i := by
    ext p; rw [add_comm]; rfl
  rw [e]; rfl

lemma radius_lim {q q₀} (hq : Tendsto q l (𝓝 q₀)) {a a₀} (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i => (f.gauge i).radius (q i).1 (q i).2 (a i)) l (𝓝 (d.r f.u₀ q₀)) := by
  simpa using! ((f.center_lim _).tendsto_apply hq).sub (((f.scale_lim _).tendsto_apply hq).mul ha)

def actual (i) := Aj.sheet (f.R i) (f.L i) v.g.seed.D
def frozen (i) := Aj.sheet (d.r (f.u i)) (v.g.L (f.u i)) v.g.seed.D

def act (i x) := Aj.res (speed (f.G i)) (f.actual i x)
def fr (i x) := Aj.res (speed (d.g (f.u i))) (f.frozen i x)

lemma error [SpeedAPI] {x} (hx : Tendsto x l (𝓝 0)) {q} {q₀ : Q}
    (hq : Tendsto q l (𝓝 q₀)) (hp₀ : rad q₀.2 = 1) {z} (hz : f.Test z) :
    Tendsto (fun i => (f.act i (x i) (q i) - f.fr i (x i) (q i)) / z (f.δ i)) l (𝓝 0) := by
  have r : TendsCAt (d.k+4 : ℕ) l (fun i => f.actual i (x i)) (d.r f.u₀) q₀ := by
    simpa using! ((f.R_lim q₀).sub ((tendsCAt_const hx).mul (f.L_lim q₀))).sub
      (((tendsCAt_const hx).pow 2).mul f.ok.guide.seed.D_cd.contDiffAt.tendsCAt)
  have s : TendsCAt (d.k+4 : ℕ) l (fun i => f.frozen i (x i)) (d.r f.u₀) q₀ := by
    simpa using! ((f.R_ref q₀).sub ((tendsCAt_const hx).mul (f.L_ref q₀))).sub
      (((tendsCAt_const hx).pow 2).mul f.ok.guide.seed.D_cd.contDiffAt.tendsCAt)
  have e : TendsCAt (d.k+4 : ℕ) l
      (fun i p => (z (f.δ i))⁻¹ • (f.actual i (x i) p - f.frozen i (x i) p)) 0 q₀ := by
    refine ((f.R_err hz q₀).sub ((tendsCAt_const hx).mul (f.L_err hz q₀))).congr
      (.of_forall fun p => ?_) (.of_forall fun _ => by simp)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, actual, frozen, Aj.sheet]
    ring
  have le : (↑(d.k + 3 : ℕ) : ℕ∞ω) ≤ ↑(d.k + 4 : ℕ) := by norm_cast; omega
  have k := res_negligible (ceiling (d.k+3)) (nz hp₀) (f.ok.drive.pos _ hp₀) (f.ok.drive.sliced _ _)
    r s e ((f.G_lim _).of_le le) (f.G_ref _) ((f.G_err hz _).of_le le)
  simpa [div_eq_inv_mul] using! k.tendsto_apply hq

section
open scoped RealArith

variable {σ : ℝ} (sg : |σ| = 1)

def level (σ : ℝ) (i q) := σ * f.W i q
def bonusFactor (i x) (q : Q) := f.L i q + 2 * x * v.g.seed.D q
def bonus (σ : ℝ) (i q) :=
  f.bonusFactor i (f.level σ i q) q * deriv (v.w (f.j i)) (f.point i q).1
def radius (σ : ℝ) (i) (q : Q) := (f.gauge i).radius q.1 q.2 (σ * v.A (f.j i))

include sg in
lemma radius_eq (i q) : f.radius σ i q = f.actual i (f.level σ i q) q := by
  have e : (f.level σ i q)^2 = (f.W i q)^2 := by rw [level, mul_pow, ← sq_abs, sg, one_pow, one_mul]
  change f.R i q - f.W i q ^ 2 * v.g.seed.D (f.point i q)
    - v.slack (f.j i) * f.S i q * f.L i q * (σ * v.A (f.j i)) = _
  rw [f.D, actual, Aj.sheet, e]
  unfold level W S w A
  have hp := (f.ok.slack_pos (f.j i)).ne'
  field_simp; ring

private lemma level_df (i q) :
    HasFDerivAt (f.level σ i)
      ((σ * deriv (v.w (f.j i)) (f.point i q).1) • ContinuousLinearMap.fst ℝ ℝ Ang) q := by
  have k := ((v.w_cd (f.j i) (n := 1)).differentiable one_ne_zero (f.point i q).1).hasDerivAt
  convert! ((k.hasFDerivAt.comp q (hasFDerivAt_fst.const_add (f.t i))).const_mul σ) using 1
  apply ContinuousLinearMap.ext; intro
  simp
  ring

private lemma diff_shift {F : Q → ℝ} (hc : ContDiff ℝ (d.k + 4 : ℕ) F)
    (t q) : DifferentiableAt ℝ (shift t F) q :=
  (hc.differentiable (by norm_cast) _).comp q
    (((differentiableAt_const _).add differentiableAt_fst).prodMk differentiableAt_snd)

include sg

lemma moving [SpeedAPI] (i q) (hp : 0 < f.radius σ i q) :
    Aj.res (speed (f.G i)) (f.radius σ i) q =
      f.act i (f.level σ i q) q - σ * f.bonus σ i q := by
  let x := f.level σ i q
  let B p := f.L i p + (f.level σ i p + x) * v.g.seed.D p
  let C p := f.level σ i p - x
  have e : f.radius σ i = f.actual i x - B * C := by
    ext p
    rw [f.radius_eq sg]
    simp only [actual, Aj.sheet, Pi.sub_apply, Pi.mul_apply, B, C]
    ring
  have dr : DifferentiableAt ℝ (f.R i) q := diff_shift (f.ok.sheet_cd _) _ _
  have dl : DifferentiableAt ℝ (f.L i) q := diff_shift (f.ok.L_cd _) _ _
  have dd := f.ok.guide.seed.D1.differentiable one_ne_zero q
  have da : DifferentiableAt ℝ (f.actual i x) q :=
    (dr.sub (dl.const_mul _)).sub (dd.const_mul _)
  have lev := f.level_df (σ := σ) i q
  have db : DifferentiableAt ℝ B q := dl.add ((lev.differentiableAt.add_const _).mul dd)
  have dc : HasFDerivAt C _ q := lev.sub_const x
  rw [f.radius_eq sg] at hp
  rw [Aj.res, f.radius_eq sg, e, fderiv_sub da (db.mul dc.differentiableAt), sub_eq_add_neg,
    sub_eq_add_neg (f.act _ _ _)]
  refine speed_add (g := f.G i) (q := q) hp (f.ok.run.sliced _ _) _ _ _ (fun y _ => ?_)
  rw [fderiv_mul db dc.differentiableAt, show C q = 0 from sub_self _, zero_smul, add_zero, dc.fderiv]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.coe_fst', B, x, bonus, bonusFactor,
    smul_eq_mul]
  ring

variable {q : ι → Q} {q₀ : Q} (hq : Tendsto q l (𝓝 q₀))
  (hp : ∀ᶠ i in l, rad (q i).2 = 1) (hp₀ : rad q₀.2 = 1)
include hq

lemma level_lim : Tendsto (fun i => f.level σ i (q i)) l (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun i => ?_⟩
  · simpa using! ((f.W_lim _).tendsto_apply hq).const_mul σ
  · exact mul_ne_zero (abs_ne_zero.mp (by rw [sg]; exact one_ne_zero)) (f.ok.w_pos _ _).ne'

lemma level_small :
    ∀ᶠ i in l, |f.level σ i (q i)| ≤ 1.6 * v.g.seed.ht (f.u i) := by
  have k := ((f.S_lim _).tendsto_apply hq).const_mul (1.5:ℝ)
  filter_upwards [k.eventually (gt_mem_nhds (show (1.5:ℝ)*1 < 1.6 by norm_num))] with i hi
  rw [level, abs_mul, sg, one_mul, W, abs_of_pos (f.ok.w_pos _ _)]
  change 1.5 * _ * f.S i (q i) ≤ _
  rw [mul_right_comm]
  exact mul_le_mul hi.le (f.ok.guide.seed.ht_mono (f.ok.run.lower _ _))
    (f.ok.h_pos _).le (by norm_num)

lemma bonus_factor_lim :
    Tendsto (fun i => f.bonusFactor i (f.level σ i (q i)) (q i)) l
      (𝓝 (v.g.L f.u₀ q₀)) := by
  simpa using! ((f.L_lim _).tendsto_apply hq).add
    ((((f.level_lim sg hq).mono_right nhdsWithin_le_nhds).const_mul 2).mul
      (f.ok.guide.seed.D_cd.continuous.continuousAt.tendsto.comp hq))

include hp₀
lemma bonus_pos : ∀ᶠ i in l, 0 < f.bonus σ i (q i) := by
  filter_upwards [(f.bonus_factor_lim sg hq).eventually
    (lt_mem_nhds ((f.ok.guide.width _).pos _ hp₀))] with i hi
  exact mul_pos hi (f.ok.dw_pos _ _)

lemma early_bonus {t₀} (ht : Tendsto f.t l (𝓝 t₀)) :
    ∃ c > 0, Tendsto (fun i => f.bonus σ i (q i) / mid (f.δ i)) l (𝓝 c) := by
  have td := (taper_cd (n := 1)).continuous_deriv le_rfl
  have c := (((td.tendsto _).comp (ht.add hq.fst_nhds)).const_mul (1.5 * v.g.seed.factor))
  refine ⟨_, ?_, ((f.bonus_factor_lim sg hq).mul c).congr ?_⟩
  · exact mul_pos ((f.ok.guide.width _).pos _ hp₀)
      (mul_pos (mul_pos (by norm_num) f.ok.guide.seed.factor_pos) (taper_deriv _))
  · intro i
    rw [bonus, w_deriv, mul_left_comm _ (mid _), mul_div_cancel_left₀ _ (mid_pos (f.δ_pos i)).ne']
    rfl

include hp
variable [SpeedAPI]

lemma margin :
    ∃ c > 0, ∀ᶠ i in l, σ * f.fr i (f.level σ i (q i)) (q i) < -c * f.δ i := by
  obtain ⟨c, hc, m⟩ := f.ok.guide.margin f.knob
    (.of_forall fun i => (f.δ_pos i).trans_le (f.ok.run.lower _ _)) hq hp hp₀
    (f.level_lim sg hq) (f.level_small sg hq)
  let a := 1.5 * v.g.seed.factor
  have ap : 0 < a := mul_pos (by norm_num) f.ok.guide.seed.factor_pos
  obtain ⟨b, bp, bl⟩ := exists_between (show 0 < c * (a * 1)^2 by positivity)
  refine ⟨b, bp, ?_⟩
  have k := ((((f.S_lim _).tendsto_apply hq).const_mul a).pow 2).const_mul c
  filter_upwards [m, k.eventually (lt_mem_nhds bl)] with i mi bi
  let F := f.fr i (f.level σ i (q i)) (q i)
  let w := f.W i (q i)
  have wp : 0 < w := f.ok.w_pos _ _
  change F / (σ * w) < -c * |σ * w| at mi
  rw [abs_mul, sg, abs_of_pos wp, one_mul] at mi
  calc
    σ * F = (F / (σ * w)) * w := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp sg with e|e <;> rw [e] <;> field_simp
    _ < -c * w * w := mul_lt_mul_of_pos_right mi wp
    _ = -(c * (a * f.S i (q i))^2) * f.δ i := by
      unfold w a
      rw [mul_assoc, ← sq, W_sq]
      ring
    _ < -b * f.δ i := mul_lt_mul_of_pos_right (neg_lt_neg bi) (f.δ_pos i)

lemma act_sign (hn : ∀ᶠ i in l, 0 ≤ f.n i) :
    ∀ᶠ i in l, σ * f.act i (f.level σ i (q i)) (q i) < f.bonus σ i (q i) := by
  obtain ⟨c, hc, m⟩ := f.margin sg hq hp hp₀
  have e {z} (hz : f.Test z) :
      Tendsto (fun i => σ * (f.act i (f.level σ i (q i)) (q i) -
        f.fr i (f.level σ i (q i)) (q i)) / z (f.δ i)) l (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (f.error
      ((f.level_lim sg hq).mono_right nhdsWithin_le_nhds) hq hp₀ hz).const_mul σ
  by_cases far : Tendsto f.n l atTop
  · filter_upwards [m, (e (Or.inr ⟨rfl, far⟩)).eventually (gt_mem_nhds hc),
      f.bonus_pos sg hq hp₀] with i mi ei bi
    rarith [mi, (div_lt_iff₀ (show 0 < (f.δ i : ℝ) from f.δ_pos i)).mp ei, bi]
  · rw [tendsto_atTop] at far
    obtain ⟨b, hb⟩ := not_forall.mp far
    have k : ∀ᶠ i in l, ¬b ≤ f.n i := Ultrafilter.eventually_not.mpr hb
    obtain ⟨n, -, lim⟩ := compact_lim isCompact_Icc (hn.and (k.mono fun i h => le_of_not_ge h))
    obtain ⟨_, cp, cl⟩ := f.early_bonus sg hq hp₀
      ((continuous_of_discreteTopology (f := fun n : ℤ => n * d.P)).continuousAt.tendsto.comp lim)
    filter_upwards [m, (e (Or.inl rfl)).eventually_lt cl cp] with i mi ei
    rarith [mi, (div_lt_div_iff_of_pos_right (mid_pos (f.δ_pos i))).mp ei,
      mul_pos hc (show 0 < (f.δ i : ℝ) from f.δ_pos i)]

lemma H_sign (hn : ∀ᶠ i in l, 0 ≤ f.n i) (K τ) :
    ∀ᶠ i in l, σ * v.H K τ (f.j i)
      ((f.point i (q i)).1, (q i).2, σ * v.A (f.j i), 0) < 0 := by
  have hr : Tendsto (fun i => f.radius σ i (q i)) l (𝓝 (d.r f.u₀ q₀)) :=
    f.radius_lim hq ((f.ok.A_lim.comp f.late).const_mul _)
  filter_upwards [hp, f.act_sign sg hq hp hp₀ hn,
    hr.eventually (lt_mem_nhds (f.ok.drive.rim f.u₀ hp₀)),
    hr.eventually (lt_mem_nhds (f.ok.drive.pos f.u₀ hp₀))] with i hi ha hr pos
  have ps : 0 < (f.gauge i).scale (q i) := f.ok.scale_pos _ (f.point i (q i)) hi
  have H :
      (f.gauge i).elastic (f.G i) K τ ((q i).1, (q i).2, σ * v.A (f.j i), 0) =
        Aj.res (speed (f.G i)) (f.radius σ i) (q i) / (f.gauge i).scale (q i) :=
    Gauge.elastic_res (s := f.gauge i) (t := (q i).1) hi hr.le (diff_shift (f.ok.center_cd _) _ _)
      (diff_shift (f.ok.scale_cd _) _ _)
  rw [f.moving sg i _ pos, ← f.H_shift] at H
  change σ * shift (f.t i) (v.H K τ (f.j i)) ((q i).1, (q i).2, σ * v.A (f.j i), 0) < _
  rw [H, ← mul_div_assoc, mul_sub, ← mul_assoc, ← sq, ← sq_abs, sg, one_pow, one_mul]
  exact div_neg_of_neg_of_pos (sub_neg.mpr ha) ps

end
end Frame

namespace OK

variable {v} (ok : v.OK)
include ok

lemma ev_shell {P : ℕ → Q → Prop}
    (h : ∀ (l : Ultrafilter ℕ) (f : v.Frame l) (q : ℕ → Q) (q₀ : Q),
      Tendsto q l (𝓝 q₀) → (∀ᶠ i in l, (q i).1 ∈ Ico 0 d.P ∧ rad (q i).2 = 1) →
      rad q₀.2 = 1 → ∀ᶠ i in l, P (f.j i) (f.point i (q i))) :
    ∀ᶠ j in atTop, ∀ q : Q, rad q.2 = 1 → P j q := by
  refine ev_all_ultra fun l hl x => Ultrafilter.eventually_imp.mpr fun hx => ?_
  let n i := cycle d.P (x i).1
  let q i := (phase d.P (x i).1, (x i).2)
  have hp (i) : (q i).1 ∈ Ico 0 d.P := phase_mem ok.drive.P_pos _
  obtain ⟨q₀, h₀, lim⟩ := compact_lim (x := q) (Aj.compact_cycle d.P)
    (hx.mono fun i hi => ⟨Ico_subset_Icc_self (hp i), hi⟩)
  obtain ⟨u, -, knob⟩ := compact_lim (u := l) (x := fun i => v.r.u i (n i))
    isCompact_univ (.of_forall fun _ => mem_univ _)
  let f : v.Frame l := ⟨ok, id, n, u, tendsto_id.mono_left hl, knob⟩
  refine (h l f q q₀ lim ((.of_forall hp : ∀ᶠ i in l, _).and hx) h₀.2).mono fun i hi => ?_
  rw [show f.point i (q i) = x i from Prod.ext (cycle_add_phase ..) rfl] at hi
  exact hi

lemma range :
    ∀ᶠ j in atTop, ∀ q : Q, rad q.2 = 1 → ∀ z ∈ Icc (-2 : ℝ) 2,
      (v.gauge j).radius q.1 q.2 z ∈ bounds := by
  refine ok.ev_shell fun l f q q₀ hq _ hp₀ => ev_all fun z =>
    Ultrafilter.eventually_imp.mpr fun hz => ?_
  obtain ⟨_, -, k⟩ := compact_lim isCompact_Icc hz
  exact (f.radius_lim hq k).eventually (isOpen_Ioo.mem_nhds (ok.drive.range _ hp₀))

variable [SpeedAPI]

lemma sphere_sign (K τ) {σ : ℝ} (sg : |σ| = 1) :
    ∀ᶠ j in atTop, ∀ q : Q, rad q.2 = 1 → 0 ≤ q.1 →
      σ * v.H K τ j (q.1, q.2, σ * v.A j, 0) < 0 := by
  refine ok.ev_shell fun l f q q₀ hq hp hp₀ => Ultrafilter.eventually_imp.mpr fun ht => ?_
  refine f.H_sign sg hq (hp.mono fun _ e => e.2) hp₀ ?_ K τ
  filter_upwards [hp, ht] with i hi ti
  have e : cycle d.P (f.point i (q i)).1 = f.n i := cycle_mul_add _ hi.1
  rw [← e]
  exact Int.floor_nonneg.mpr (div_nonneg ti ok.drive.P_pos.le)

open Graph.HJ.Ambient in
lemma barrier {K : ℝ} (hK : 0 < K) (τ) {σ : ℝ} (sg : |σ| = 1) :
    ∀ᶠ j in atTop, ∀ t x, 0 ≤ t →
      σ * v.H K τ j (t, x, σ * v.A j, 0) < 0 := by
  filter_upwards [ok.sphere_sign K τ sg] with j hj t x ht
  by_cases e : rad x = 1
  · exact hj (t,x) e ht
  have p : 0 < err x := (err_nonneg x).lt_of_ne' (mt err_zero.mp e)
  have m : σ * (K * err x * (σ * v.A j)) = K * err x * v.A j := by
    rw [mul_left_comm, ← mul_assoc σ, ← sq, ← sq_abs, sg, one_pow, one_mul]
  rw [H, Gauge.elastic_zero_momentum, mul_sub, m, mul_left_comm σ]
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (chi_nonneg _)
    (hj (t, angle x) (rad_angle _) ht).le).trans_lt (mul_pos (mul_pos hK p) (ok.A_pos _)))

lemma H_cd (K τ j) : ContDiff ℝ (d.k+3 : ℕ) (v.H K τ j) :=
  Gauge.elastic_cd (ceiling _) _ _
    (fun _ _ => (ok.center_cd _).contDiffAt) (fun _ _ => (ok.scale_cd _).contDiffAt)
    (ok.scale_pos _) ((ok.run.cd j).of_le (by norm_cast; omega)) (ok.run.sliced _)

end OK

/-! ## Initial height -/

open Graph.HJ.Ambient (chi chi_eq_one chi_zero_nhds contDiff_chi)

/-- Desired height near unit angles. -/
def seam (j) (x : Ang) :=
  let q : Q := (0, x)
  let u := v.r.δ j
  ((v.slack j)⁻¹ * (d.r u q - d.r 0 q) - (v.A j * (1.5 * v.h j)) * v.g.seed.D q) / v.g.L u q

def start (j) (x : Ang) :=
  Real.smoothTransition (chi x) * v.seam j (angle x)

lemma start_eq (j) {x} (hx : rad x = 1) : v.start j x = v.seam j x := by
  simp [start, angle_eq hx, chi_eq_one hx]

namespace OK

variable {v} (ok : v.OK)
include ok

lemma start_radius :
    ∀ᶠ j in atTop, ∀ x, rad x = 1 → (v.gauge j).radius 0 x (v.start j x) = d.r 0 (0,x) := by
  filter_upwards [ok.run.early 0] with j hj x hx
  rw [start_eq _ _ hx]
  simp only [Gauge.radius, gauge, sheet, L, w, swell_zero, roll_seam ok.drive.P_pos, hj _ le_rfl,
    seam, A]
  have lp := ((ok.guide.width (v.r.δ j)).pos (0,x) hx).ne'
  have sp := (ok.slack_pos j).ne'
  field_simp
  ring

lemma seam_lim (x) (hx : rad x = 1) :
    TendsCAt (d.k+4 : ℕ) atTop v.seam 0 x := by
  have k := ((ok.initial_err (0,x)).sub
    ((tendsCAt_const (ok.A_lim.mul (ok.h_lim.const_mul 1.5))).mul
      ok.guide.seed.D_cd.contDiffAt.tendsCAt)).div
    ((ok.guide.reg.tends 0 (0,x)).reindex (ok.run.δ_lim.mono_right nhdsWithin_le_nhds))
    ((ok.guide.width 0).pos _ hx).ne'
  simpa using! ((tendsCAt_fixed (c := (0:ℝ))).prodMk tendsCAt_id).andThen k

lemma start_lim (x) : TendsCAt (d.k+4 : ℕ) atTop v.start 0 x := by
  by_cases e : x = 0
  · subst x
    refine (contDiffAt_const.tendsCAt (f₀ := fun _ => 0)).congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually chi_zero_nhds] with ⟨j,y⟩ hy
    simp [start, hy]
  have t := (contDiffAt_angle e).tendsCAt.andThen (ok.seam_lim _ (rad_angle _))
  simpa using! (Real.smoothTransition.contDiff.comp (contDiff_chi.of_le (ceiling _)))
    |>.contDiffAt.tendsCAt.mul t

lemma seam_ratio (j) (x) (hx : rad x = 1) :
    v.seam j x / v.A j =
      -(v.g.seed.v (v.r.δ j) (0, x) * (v.g.seed.L (0, x) / 1.5)
        + (1.5 * v.h j) * v.g.seed.D (0,x)) / v.g.L (v.r.δ j) (0,x) := by
  rw [seam, Seed.v_eq _ _ (q := (0,x)) hx, Seed.gap]
  dsimp only [A]
  have l := (ok.guide.seed.gauge.pos (0,x)).ne'
  have sp := (ok.slack_pos j).ne'
  have hp := (ok.h_pos j).ne'
  unfold h at *
  field_simp
  ring

lemma start_bound [SpeedAPI] : ∀ᶠ j in atTop, ∀ x, |v.start j x| < v.A j := by
  refine ev_all_ultra fun l hl x => ?_
  let y j := angle (x j)
  obtain ⟨z, hz, yz⟩ := compact_lim (u := l) (x := y) (isCompact_rad_eq 1)
    (.of_forall fun _ => rad_angle _)
  have p := (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds yz
  have u := ok.run.δ_lim.mono_left hl
  obtain ⟨a, ha, va⟩ := compact_lim (x := fun j => v.g.seed.v (v.r.δ j) (0, y j))
    isCompact_Icc ((u.eventually (ok.guide.seed.bound (M := 1.2) (by norm_num))).mono
      fun j hj => abs_le.mp (hj (y j)).le)
  have w := ((ok.guide.reg.tends _ _).reindex (u.mono_right nhdsWithin_le_nhds)).tendsto_apply p
  rw [ok.guide.initial] at w
  have lp := (ok.guide.seed.gauge.pos (0,z)).ne'
  have r : Tendsto (fun j => v.seam j (y j) / v.A j) l (𝓝 (-a / 1.5)) := by
    have k := ((va.mul
      ((ok.guide.seed.L1.continuous.continuousAt.tendsto.comp p).div_const 1.5)).add
      (((ok.h_lim.mono_left hl).const_mul 1.5).mul
        (ok.guide.seed.D_cd.continuous.continuousAt.tendsto.comp p))).neg.div w lp
    rw [mul_zero, zero_mul, add_zero, show -(a * (v.g.seed.L (0,z) / 1.5)) /
      v.g.seed.L (0,z) = -a / 1.5 by field_simp] at k
    exact k.congr fun j => (ok.seam_ratio j _ (rad_angle _)).symm
  have lt : |-a / 1.5| < 1 := by
    have pos : (0:ℝ) < 1.5 := by norm_num
    rw [abs_div, abs_neg, abs_of_pos pos, div_lt_one pos]
    exact (abs_le.mpr ha).trans_lt (by norm_num)
  filter_upwards [r.abs.eventually (gt_mem_nhds lt)] with j hj
  rw [abs_div, abs_of_pos (ok.A_pos _), div_lt_one (ok.A_pos _)] at hj
  rw [start, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) hj

end OK
end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
