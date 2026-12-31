module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global gauge energy

Combine local calculations `DZWeak` with a flux argument.
Pass to every shifted frame; each has reference data and approximate solutions
as in that file.

The flux through a unit annulus in such a frame is bounded there,
and consecutive sufficiently separated frames have flux almost monotone,
since its increase measures limiting energy in a window between them.
If three successive frames have approximately the same flux, the energy
near the measuring annulus in the middle frame must be small,
so all three fluxes are small. Thus **all** fluxes are small
(apply to frames of almost maximum and minimum flux).
Hence all local energy is small as well.

Combined with appropriate normalization this gives an a priori
estimate or uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Energy Energy.Size EAlg EAlg.Weak Ultra Cyl _root_.Matrix MeasureTheory _root_.Set Metric _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4
local notation "vol" s:max => volume.restrict s

/-! ## Flux lemma -/

def Below (x y : Hy ℝ) : Prop :=
  ∃ t : Hy ℝ, Cost tiny t ∧ Ev (x ≤ y + t)

namespace Below
variable {x y z : Hy ℝ}

theorem trans (xy : Below x y) (yz : Below y z) : Below x z := by
  obtain ⟨t, ht, e⟩ := xy
  obtain ⟨s, hs, d⟩ := yz
  exact ⟨_, ht.add hs, (e.and d).mono fun h => by linarith [h.1, h.2]⟩

theorem antisymm (xy : Below x y) (yx : Below y x) : Cost tiny (x-y) := by
  obtain ⟨t, ht, e⟩ := xy
  obtain ⟨s, hs, d⟩ := yx
  refine (ht.abs.add hs.abs).down (.of_abs_le ?_)
  filter_upwards [e, d] with i e d
  rw [abs_of_nonneg (add_nonneg (abs_nonneg t) (abs_nonneg s)), abs_le]
  constructor
  · linarith [le_abs_self s, abs_nonneg t]
  · linarith [le_abs_self t, abs_nonneg s]

theorem maximum {f : Hy (ℤ → ℝ)} (h : ∀ i : Hy ℤ, Cost big (f i)) :
    ∃ j : Hy ℤ, ∀ i : Hy ℤ, Below (f i) (f j) := by
  obtain ⟨t, ht, pt, -⟩ := small (fun _ => True) (fun _ _ => .of_forall trivial)
  have hb : Ev (BddAbove (range f)) := by
    have hb : Ev (∀ i, f i ≤ t⁻¹) := by
      refine ev_forall.mpr fun i => ?_
      filter_upwards [pt, (ht.mul (h i)).strict.lt] with u pt hi
      rw [← one_div, le_div_iff₀ pt.1, mul_comm]
      rw [abs_one] at hi
      exact (le_abs_self _).trans hi.le
    filter_upwards [hb] with u hb
    exact ⟨_, forall_mem_range.mpr hb⟩
  have ex : Ev (∃ j, ∀ i, f i ≤ f j + t) := by
    filter_upwards [hb, pt] with u hb pt
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (sub_lt_self _ pt.1)
    exact ⟨j, fun i => (le_csSup hb (mem_range_self i)).trans (by linarith)⟩
  obtain ⟨j, hj⟩ := ev_exists.mp ex
  exact ⟨j, fun i => ⟨_, ht, hj.all i⟩⟩

theorem minimum {f : Hy (ℤ → ℝ)} (h : ∀ i : Hy ℤ, Cost big (f i)) :
    ∃ j : Hy ℤ, ∀ i : Hy ℤ, Below (f j) (f i) := by
  obtain ⟨j, hj⟩ := maximum (f := fun i => -f i) (fun i => (h i).neg)
  refine ⟨j, fun i => ?_⟩
  obtain ⟨t, ht, e⟩ := hj i
  exact ⟨_, ht, e.mono fun h => by linarith⟩

end Below

theorem stagnant {f : Hy (ℤ → ℝ)} (h : ∀ i : Hy ℤ, Cost big (f i))
    (mono : ∀ (i : Hy ℤ) (m n : ℤ), m < n → Below (f (i+m)) (f (i+n)))
    (flat : ∀ (i : Hy ℤ) (m k n : ℤ), m < k → k < n →
      Cost tiny (f (i+n) - f (i+m)) → Cost tiny (f (i+k)))
    (i : Hy ℤ) : Cost tiny (f i) := by
  obtain ⟨u, up⟩ := Below.maximum h
  obtain ⟨l, lo⟩ := Below.minimum h
  have hi : Below (f i) 0 := by
    have up (j : Hy ℤ) : Below (f j) (f (u+0)) := by simpa using up j
    refine (up i).trans ((mono u 0 1 (by decide)).trans ?_)
    have e := flat u 0 1 2 (by decide) (by decide)
      ((up _).antisymm (mono u 0 2 (by decide)))
    exact ⟨_, e, .of_forall (by intro; simp)⟩
  have low : Below 0 (f i) := by
    have lo (j : Hy ℤ) : Below (f (l+0)) (f j) := by simpa using lo j
    refine Below.trans ?_ ((mono l (-1) 0 (by decide)).trans (lo i))
    have e := flat l (-2) (-1) 0 (by decide) (by decide)
      ((lo _).antisymm (mono l (-2) 0 (by decide)))
    exact ⟨_, e.neg, .of_forall (by intro; simp)⟩
  simpa using hi.antisymm low

/-! ## Logarithmic shells -/

variable {m n : ℤ} {x : T}

def cut (n : ℤ) (x : T) : ℝ := Real.smoothTransition (2 - rad x / 2^n)

theorem cut_one (h : rad x ≤ 2^n) : cut n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : rad x / 2^n ≤ 1 := (div_le_one (by positivity)).mpr h
  linarith

theorem cut_zero (h : 2^(n+1) ≤ rad x) : cut n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  rw [zpow_add_one₀ (by norm_num), mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

theorem cut_in (h : rad x < 2^n) : cut n =ᶠ[𝓝 x] fun _ => 1 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => cut_one h.le

theorem cut_out (h : 2^(n+1) < rad x) : cut n =ᶠ[𝓝 x] fun _ => 0 :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => cut_zero h.le

theorem cut_cd (n : ℤ) : ContDiff ℝ 1 (cut n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · apply contDiffAt_const.congr_of_eventuallyEq (cut_in (by rw [hx, rad_zero]; positivity))
  exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp x
    (contDiffAt_const.sub ((contDiffAt_rad hx).div_const _))

theorem cut_mono (h : m < n) (x : T) : cut m x ≤ cut n x := by
  rcases le_total (2^(m+1)) (rad x) with hx | hx
  · rw [cut_zero hx]
    exact Real.smoothTransition.nonneg _
  rw [cut_one (hx.trans (zpow_right_mono₀ (by norm_num) (show m+1 ≤ n by omega)))]
  exact Real.smoothTransition.le_one _

theorem inside_band {f : T → ℝ} {a b} (h : Function.support f ⊆ band a b) :
    Inside X f := by
  have sub := closure_minimal h (isCompact_band ..).isClosed
  exact ⟨(isCompact_band ..).of_isClosed_subset isClosed_closure sub,
    sub.trans (band_subset_X ..)⟩

theorem pd_support (i : Ix) (n : ℤ) :
    Function.support (pd i (cut n)) ⊆ band (shift n) (shift (n+1)) := by
  intro x hx
  rw [mem_band_iff, exp_shift, exp_shift]
  constructor <;> by_contra! he
  · exact hx ((cut_in he).pd_eq.trans (pd_const _))
  · exact hx ((cut_out he).pd_eq.trans (pd_const _))

theorem pd_cut (i : Ix) (n : ℤ) : Test 0 X (pd i (cut n)) :=
  ⟨(cut_cd _).pd i (by decide), inside_band (pd_support ..)⟩

theorem window_test (h : m < n) : Test 1 X (cut n - cut m) := by
  refine ⟨(cut_cd _).sub (cut_cd _), inside_band (a := shift m) (b := shift (n+1)) ?_⟩
  intro x hx
  rw [mem_band_iff, exp_shift, exp_shift]
  constructor <;> by_contra! he <;> apply hx <;> rw [Pi.sub_apply]
  · rw [cut_one he.le, cut_one (he.le.trans (zpow_right_mono₀ (by norm_num) h.le)), sub_self]
  · rw [cut_zero he.le, cut_zero ((zpow_right_mono₀ (by norm_num) (add_le_add_left h.le 1)).trans he.le),
      sub_self]

theorem window_full (hx : x ∈ band (shift (m+1)) (shift n)) :
    (cut n - cut m) x = 1 := by
  rw [mem_band_iff, exp_shift, exp_shift] at hx
  rw [Pi.sub_apply, cut_one hx.2, cut_zero hx.1, sub_zero]

theorem shift_mono : Monotone shift :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) (Real.log_pos (by norm_num)).le

variable {p : ℕ}

theorem window_large (hp : 0 < p) {K : Set T} (hk : IsCompact K) (hs : K ⊆ X) :
    ∃ m n : ℤ, m < n ∧ K ⊆ band (shift (m*p+1)) (shift (n*p)) := by
  obtain ⟨b, hb⟩ := hk.bddAbove_image (f := fun x => |ell x|) fun _ hx =>
    ((contDiffAt_ell (m := 0) (hs hx)).continuousAt.abs).continuousWithinAt
  obtain ⟨n, hn⟩ := exists_nat_gt (b / shift p)
  have h : b ≤ shift (n*p) := by
    rw [shift_mul, Int.cast_natCast]
    exact ((div_lt_iff₀ (shift_pos (by omega))).mp hn).le
  refine ⟨-n-1, n, by omega, fun x hx => ?_⟩
  have h1 : (-n-1)*p+1 ≤ -(n*p : ℤ) := by rw [sub_mul, neg_mul, one_mul]; omega
  have he := abs_le.mp (hb (mem_image_of_mem _ hx))
  refine ⟨hs hx, (shift_mono h1).trans ?_, he.2.trans h⟩
  rw [shift_neg]
  exact (neg_le_neg h).trans he.1

/-! ## Local flux comparison -/

def flux (y : VField) (s : Tensor) (n : ℤ) : ℝ :=
  ∑ i, ∫ x, pd i (cut n) x * current y s i x

theorem flux_cost {a : Size} {y : Hy VField} {s : Hy Tensor}
    (hy : LL big 2 y)
    (hs : LP a (vol (band (shift n) (shift (n+1)))) 2 s) :
    Cost a (flux y s n) := by
  unfold flux
  induction Finset.univ (α := Ix) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Cost.zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    refine Cost.add (LP.int ?_) ih
    let K : Set T := band (shift n) (shift (n+1))
    have hk : IsCompact K := isCompact_band ..
    have sub : K ⊆ X := band_subset_X ..
    apply LP.whole _ hk.measurableSet
    · exact .of_forall fun hx => pd_support i n (fun he => hx (by simp [he]))
    · cases a <;> exact (LL.reg ∞ (pd_cut i n).reg K hk sub).mul
        (((LL.const ∞ (q i) K hk sub).mv (r := 2) hs).dot (r := 1) (hy K hk sub))

theorem flux_test {y : VField} {s : Tensor} (hc : ∀ i, Weak.Reg 1 X (current y s i))
    (hn : m < n) :
    test (cut n - cut m) (fun x => ∑ i, pd i (current y s i) x) =
      -(flux y s n - flux y s m) := by
  rw [show (fun x => ∑ i, pd i (current y s i) x) = ∑ i, pd i (current y s i) from
    funext fun _ => (Finset.sum_apply ..).symm]
  rw [map_sum, flux, flux, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [test_pd (hc i) (window_test hn)]
  change -Tube.hamInt volume (pd i (cut n - cut m) * current y s i) = _
  have hi (j) : Integrable (pd i (cut j) * current y s i) volume :=
    (((pd_cut i j).inside.post fun _ he => by rw [Pi.mul_apply, he, zero_mul]).integrable
      (fun x hx => (pd_cut i j).cd.contDiffAt.mul ((hc i x hx).of_le zero_le_one)))
  rw [show pd i (cut n - cut m) = pd i (cut n) - pd i (cut m) from
      funext fun x => pd_sub ((cut_cd _).differentiable one_ne_zero x)
        ((cut_cd _).differentiable one_ne_zero x),
    sub_mul, map_sub, Tube.hamInt_of_integrable _ (hi n), Tube.hamInt_of_integrable _ (hi m)]
  rfl

def density (g₀ : Connection) (b₀ : BlockField) (y : VField) (x : T) : ℝ :=
  killOp g₀ y x ⬝ᵥ B b₀ x *ᵥ killOp g₀ y x

variable {δ : Hy ℝ}

namespace Local
variable {g₀ : Connection} {b₀ : BlockField} {hr : Basis p g₀ b₀}
  {g : Hy Connection} {b : Hy BlockField} {y : Hy VField} {s : Hy Tensor}
  (h : Local hr δ g b y s)
include h

theorem gain (hn : m < n) :
    Cost tiny (test (cut n - cut m) (density g₀ b₀ y) - (flux y s n - flux y s m)) := by
  have hc : Ev (∀ i, Weak.Reg 1 X (current y s i)) := eventually_all.mpr h.currentReg
  refine (h.balance _ (window_test hn)).congr ?_
  filter_upwards [hc] with j hc
  rw [sub_eq_add_neg, ← flux_test hc hn, ← map_add]
  rfl

theorem rising (hn : m < n) : Below (flux y s m) (flux y s n) := by
  have hn' : LL big 1 (density g₀ b₀ y) :=
    h.killingBound.dot (h.pos.bound.mv (s := 2) h.killingBound)
  refine ⟨_, h.gain hn, ?_⟩
  filter_upwards [test_nonneg hn' (window_test hn)
    (fun x => sub_nonneg.mpr (cut_mono hn x)) h.pos.nonneg]
  intros; linarith

theorem quiet {K : Set T} (hn : m < n)
    (he : Cost tiny (flux y s n - flux y s m))
    (hk : IsCompact K) (hs : K ⊆ band (shift (m+1)) (shift n)) :
    LP tiny (vol K) 2 (killOp g₀ y) :=
  h.pos.energy h.killingBound (window_test hn) (fun x => sub_nonneg.mpr (cut_mono hn x))
    (((h.gain hn).add he).congr (.of_forall (sub_add_cancel ..).symm))
    hk (hs.trans (band_subset_X ..)) (fun _ hx => window_full (hs hx))

theorem plateau {k : ℤ} (hk : m < k) (hn : k < n)
    (he : Cost tiny (flux y s n - flux y s m)) :
    Cost tiny (flux y s k) := by
  apply flux_cost h.bounds.zero
  have sub : band (n := 4) (shift k) (shift (k+1)) ⊆ band (shift (m+1)) (shift n) :=
    fun _ hx => ⟨hx.1, (shift_mono (by omega)).trans hx.2.1, hx.2.2.trans (shift_mono (by omega))⟩
  exact ((h.defect _ (isCompact_band ..) (band_subset_X ..)).add
    ((h.pos.bound _ (isCompact_band ..) (band_subset_X ..)).mv
      (h.quiet (hk.trans hn) he (isCompact_band ..) sub))).congr
      (.of_forall (funext fun _ => (sub_add_cancel ..).symm))

end Local

/-! ## Scaling -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def unwrap (l : ℕ) (f : T → E) (x : T) : E :=
  (rad x ^ l)⁻¹ • f x

theorem unwrap_scroll (l) (n : ℤ) (f : T → E) :
    unwrap l (scroll n f) = pull l n (unwrap l f) := by
  funext x
  rw [pull, Pi.smul_apply, scroll_apply, unwrap, unwrap, rad_dy, mul_pow,
    mul_inv, mul_smul, smul_inv_smul₀ (by positivity)]
  rfl

theorem pd_scroll (n : ℤ) (i : Ix) (f : T → E) :
    pd i (scroll n f) = (2 : ℝ)^n • scroll n (pd i f) := by
  funext x
  rw [pd, show scroll n f = fun x => f ((2 : ℝ)^n • x) from rfl,
    fderiv_comp_smul]
  rfl

theorem pd_cut_shift (n : ℤ) (i : Ix) (x : T) :
    pd i (cut 0) x = 2^n * pd i (cut n) (dy n x) := by
  have e : cut 0 = scroll n (cut n) := by
    funext x
    rw [scroll_apply, cut, cut, rad_dy, mul_div_cancel_left₀ _ (by positivity),
      zpow_zero, div_one]
  rw [e, pd_scroll]
  rfl

theorem pd_pull (l) (n : ℤ) (i : Ix) (f : T → E) :
    pd i (pull l n f) = pull (l+1) n (pd i f) := by
  funext x
  rw [pull, pd_const_smul, pd_scroll, pull, pow_succ, mul_smul]
  rfl

theorem flux_pull (n : ℤ) (y : VField) (s : Tensor) :
    flux (pull 1 n y) (pull 2 n s) 0 = flux y s n := by
  apply Finset.sum_congr rfl
  intro i _
  let f (x : T) := pd i (cut n) x * current y s i x
  have e (x : T) :
      pd i (cut 0) x * current (pull 1 n y) (pull 2 n s) i x =
      (2^n)^4 * f ((2 : ℝ)^n • x) := by
    unfold f current pull
    rw [pd_cut_shift n, Pi.smul_apply, Pi.smul_apply, scroll_apply, scroll_apply,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dy]
    ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity),
    smul_eq_mul, show Module.finrank ℝ T = 4 by simp, mul_inv_cancel_left₀ (by positivity)]

def frame (p : ℕ) (l : ℕ) (f : T → E) (i : ℤ) : T → E :=
  unwrap l (scroll (i*p) f)

theorem frame_next (l) (f : T → E) (p : ℕ) (i j : ℤ) :
    frame p l f (i+j) = pull l (j*p) (frame p l f i) := by
  rw [frame, add_comm i, add_mul, scroll_add, unwrap_scroll]
  rfl

theorem improve (hp : 0 < p)
    {u : Hy VField} {v : Hy Tensor}
    (h : ∀ i : Hy ℤ, ∃ (g₀ : Connection) (b₀ : BlockField)
      (hr : Basis p g₀ b₀) (g : Hy Connection) (b : Hy BlockField),
      Local hr δ g b (frame p 1 u i) (frame p 2 v i))
    (i : Hy ℤ) : Bounds tiny δ (frame p 1 u i) := by
  let f : Hy (ℤ → ℝ) := fun i => flux (frame p 1 u i) (frame p 2 v i) 0
  have up : StrictMono (fun m : ℤ => m*p) :=
    fun _ _ h => mul_lt_mul_of_pos_right h (by exact_mod_cast hp)
  have cov [UIdx] (i n : ℤ) : f (i+n) = flux (frame p 1 u i) (frame p 2 v i) (n*p) := by
    unfold f
    rw [frame_next, frame_next, flux_pull]
  have hf : ∀ i : Hy ℤ, Cost tiny (f i) := by
    apply stagnant
    · intro j
      obtain ⟨_, _, _, _, _, a⟩ := h j
      exact flux_cost a.bounds.zero (a.stress _ (isCompact_band ..) (band_subset_X ..))
    · intro j m n hn
      obtain ⟨_, _, _, _, _, a⟩ := h j
      simp_rw [cov]
      exact a.rising (up hn)
    · intro j m k n hk hn
      obtain ⟨_, _, _, _, _, a⟩ := h j
      simp_rw [cov]
      exact a.plateau (up hk) (up hn)
  obtain ⟨_, _, _, _, _, a⟩ := h i
  have ht : Tempered p (frame p 1 u i) := by
    refine ⟨a.bounds.zero, fun j => ?_⟩
    obtain ⟨_, _, _, _, _, q⟩ := h (i+j)
    simpa only [frame_next] using q.bounds.zero
  apply a.improve ht
  intro K hk hs
  obtain ⟨m, n, hn, sub⟩ := window_large hp hk hs
  have ht := (hf (i+n)).sub (hf (i+m))
  simp_rw [cov] at ht
  exact a.quiet (up hn) ht hk sub

/-! ## A fixed window for normalization -/

variable {a : Size} {r : ℝ≥0∞}

omit [NormedSpace ℝ E] in
theorem lp_scroll {K : Set T} {f : Hy (T → E)} (hk : MeasurableSet K)
    (h : LP a (vol K) r f) (n : ℤ) :
    LP a (vol (dy n ⁻¹' K)) r (fun x => f (dy n x)) := by
  have hm := (contDiff_dy (n := 4) (m := 0) n).continuous.measurable
  have hp : LP a ((vol (dy n ⁻¹' K)).map (dy n)) r f := by
    rw [← Measure.restrict_map hm hk]
    unfold dy
    rw [Measure.map_addHaar_smul _ (by positivity),
      Measure.restrict_smul]
    let c := |(((2 : ℝ)^n)^Module.finrank ℝ T)⁻¹|.toNNReal
    refine ⟨h.mem.mono fun h => h.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    change Cost a (lpNorm _ _ (c • _))
    simp_rw [lpNorm_smul_measure_of_ne_zero (show c ≠ 0 by unfold c; positivity)]
    exact (Cost.const ((c ^ (r.toReal)⁻¹ : NNReal) : ℝ)).mul h.cost
  exact hp.compare
    (hp.mem.mono fun h => (h.comp_of_map hm.aemeasurable).aestronglyMeasurable)
    (hp.meas.mono fun h => (eLpNorm_map_measure h hm.aemeasurable).ge)

def window (p : ℕ) : Set T := band (-1) (shift p + 1)

theorem window_compact : IsCompact (window p) := isCompact_band ..

theorem window_sub : window p ⊆ X := band_subset_X ..

theorem into (hp : 0 < p) (hx : x ≠ 0) : ∃ n : ℤ, dy (n*p) x ∈ interior (window p) := by
  obtain ⟨n, h⟩ := exists_dy_mem_band hx 0 (show (0 : ℤ) < p by omega)
  rw [zero_add] at h
  refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hi : ell (dy (n*p) x) ∈ Ioo (-1) (shift p + 1) :=
    ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  filter_upwards [isOpen_X.mem_nhds h.1,
    (contDiffAt_ell (m := 0) h.1).continuousAt.eventually (isOpen_Ioo.eventually_mem hi)]
    with y hy hi
  exact ⟨hy, hi.1.le, hi.2.le⟩

theorem LL.pulled (hp : 0 < p) (l : ℕ) {f : Hy (T → E)}
    (h : ∀ j : ℤ, LP a (vol (window p)) r (pull l (j*p) f)) : LL a r f := by
  intro K hk hs
  apply LP.of_local hk.measurableSet hk.closure
  intro x hx
  rw [hk.isClosed.closure_eq] at hx
  obtain ⟨n, hn⟩ := into hp (hs hx)
  refine ⟨_, isOpen_interior.preimage (contDiff_dy (m := 0) _).continuous, hn, ?_⟩

  refine LP.subset ?_ (inter_subset_right.trans (preimage_mono interior_subset))
  refine ((lp_scroll window_compact.measurableSet (h (-n)) (n*p)).scale
    (Cost.const (((2 : ℝ)^(-(n*p)))^l)⁻¹)).congr ?_
  refine .of_forall (funext fun y => ?_)
  rw [neg_mul, pull, Pi.smul_apply, scroll_apply, dy_neg_dy, inv_smul_smul₀ (by positivity)]

abbrev Probe := Option (Ix × Option Ix)

def crop (d : ℝ) (y : VField) : Probe → VField
  | none => y
  | some (i, none) => pd i y
  | some (i, some j) => d • pd j (pd i y)

def depth : Probe → ℕ
  | none => 1
  | some (_, none) => 2
  | some (_, some _) => 3

theorem crop_pull (d : ℝ) (y : VField) (k : Probe) (n : ℤ) :
    crop d (pull 1 n y) k = pull (depth k) n (crop d y k) := by
  rcases k with _|⟨i, _|j⟩
  · rfl
  · exact pd_pull ..
  · rw [crop, crop, depth, pd_pull, pd_pull, pull, pull, map_smul, smul_comm]

theorem bounds_crop {y : Hy VField} : Bounds a δ y ↔ ∀ k, LL a 2 (crop δ y k) := by
  constructor
  · rintro h (_|⟨i, _|j⟩)
    · exact h.zero
    · exact h.one i
    · exact h.two i j
  · exact fun h => ⟨h none, fun i => h (some (i, none)), fun i j => h (some (i, some j))⟩

def Level (p : ℕ) (a : Size) (δ : Hy ℝ) (u : Hy VField) : Prop :=
  ∀ i : Hy ℤ, Bounds a δ (frame p 1 u i)

def Check (p : ℕ) (δ : ℝ) (u : VField) : Prop :=
  ∀ i : ℤ, ∀ k,
    let f := crop δ (frame p 1 u i) k
    MemLp f 2 (vol (window p)) ∧ |lpNorm f 2 (vol (window p))| ≤ 1

variable {u : Hy VField}

theorem Level.check (h : Level p tiny δ u) : Ev (Check p δ u) := by
  refine ev_forall.mpr fun i => eventually_all.mpr fun k => ?_
  have e := bounds_crop.mp (h i) k (window p) window_compact window_sub
  exact e.mem.and (e.cost.strict.lt.mono fun h => by simpa using h.le)

theorem of_check (hp : 0 < p) (h : Ev (Check p δ u)) : Level p big δ u := by
  intro i
  refine bounds_crop.mpr fun k => .pulled hp (depth k) fun j => ?_
  simp_rw [← crop_pull, ← frame_next]
  have e := (h.all (i+j)).all k
  exact ⟨e.left, bound_one_iff.mpr ⟨1, e.right⟩⟩

theorem frame_smul (p l) (f : T → E) (c : ℝ) (i : ℤ) :
    frame p l (c • f) i = c • frame p l f i := by
  funext x
  exact smul_comm ..

theorem crop_smul (d : ℝ) (y : VField) (k : Probe) (c : ℝ) :
    crop d (c • y) k = c • crop d y k := by
  have e (i) (f : VField) : pd i (c • f) = c • pd i f :=
    funext fun _ => pd_const_smul _
  rcases k with _|⟨i, _|j⟩
  · rfl
  · exact e ..
  · rw [crop, crop, e, e, smul_comm]

theorem Level.double (h : Level p big δ u) : Level p big δ ((2 : ℝ) • u) := by
  intro i
  refine bounds_crop.mpr fun k => ?_
  simp_rw [frame_smul, crop_smul]
  exact (bounds_crop.mp (h i) k).scale (.const _)

/-- Continuity argument scaling by hyperfinite powers of two. -/
theorem bootstrap (hp : 0 < p)
    (base : ∃ j : Hy ℕ, Level p big δ (((2 : ℝ)^j)⁻¹ • u))
    (h : ∀ c : Hy ℝ, Cost big c → Level p big δ (c • u) → Level p tiny δ (c • u)) :
    Level p tiny δ u := by
  let v : Hy (ℕ → VField) := fun j => ((2 : ℝ)^j)⁻¹ • u
  have step (j : Hy ℕ) (e : Level p big δ (v j)) : Level p tiny δ (v j) := by
    refine h _ (bound_one_iff.mpr ⟨1, .of_forall ?_⟩) e
    intro
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

  have go : Ev (∀ j, Check p δ (v (j+1)) → Check p δ (v j)) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun e => ?_
    suffices e : Level p big δ (v j) from (step j e).check
    have he [UIdx] : (2 : ℝ) • v (j+1) = v j := by
      unfold v
      rw [pow_succ, _root_.mul_inv_rev, mul_smul, smul_inv_smul₀ (by norm_num)]
    simpa only [he] using (of_check hp e).double
  obtain ⟨j, e⟩ := base
  have e0 : Ev (Check p δ (v 0)) := by
    filter_upwards [go, (step j e).check] with i go e
    exact Nat.decreasingInduction (motive := fun n _ => Check p δ (v n))
      (fun k _ => go k) e (Nat.zero_le _)
  simpa [v] using step 0 (of_check hp e0)

def Converge (n : WithTop ℕ∞) (f₀ : T → E) (f : Hy (T → E)) : Prop :=
  TendsCOn n uf @f f₀ X

namespace Converge
variable {n : WithTop ℕ∞} {f₀ : T → E} {f : Hy (T → E)}

theorem pd_right (h : Converge n f₀ f) (i : Ix) {m} (hle : m+1 ≤ n) :
    Converge m (pd i f₀) (pd i f) := fun x hx =>
  ((h x hx).fderiv_right hle).clm_apply tendsCAt_fixed

theorem diff (h : Converge n f₀ f) : LL tiny ∞ (fun x => f x - f₀ x) := by
  intro K hk hs
  unfold Converge at h
  obtain ⟨ε, he, -, hd⟩ := small (fun ε => ∀ x ∈ K, dist (f₀ x) (f x) < ε)
    (fun ε he => Metric.tendstoUniformlyOn_iff.mp ((h.mono hs).tendstoUniformlyOn hk) ε he.1)
  apply LP.sup he
  · filter_upwards [(h.mono hs).eventually_contDiffOn hk (m := 0) zero_le (by decide)] with i c
    exact (c.continuousOn.sub (h.mono hs).contDiffOn.continuousOn).aestronglyMeasurable
      hk.measurableSet
  · filter_upwards [hd] with i hd
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [← dist_eq_norm_sub, dist_comm]
    exact (hd x hx).le

theorem bound (h : Converge n f₀ f) : LL big ∞ f :=
  (h.diff.bound.add (LL.fixed _ (TendsCOn.contDiffOn h).continuousOn)).congr
    (.of_forall fun _ _ => (sub_add_cancel ..).symm)

end Converge

theorem weight_cd (l : ℕ) {n} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun x => (rad x ^ l)⁻¹) x :=
  ((contDiffAt_rad hx).pow _).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')

theorem base (hδ : Cost big δ) (h : Ev ((cdGauge 3).mem u)) (p) :
    ∃ j : Hy ℕ, Level p big δ (((2 : ℝ)^j)⁻¹ • u) := by
  obtain ⟨ε, he, pe, -⟩ := small (fun _ => True) (fun _ _ => .of_forall trivial)
  have h0 : Ev (∃ j : ℕ, CdBall 3 (((2 : ℝ)^j)⁻¹ • u) ε) := by
    filter_upwards [pe, h] with i pe ⟨r, hr⟩
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / ε) (by norm_num : (1:ℝ)<2)
    refine ⟨j, CdBall.mono ((cdGauge_valid _).smul _ hr) ?_⟩
    rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀ pe.1).mp hj).le
  obtain ⟨j, hj⟩ := ev_exists.mp h0
  refine ⟨j, fun i => ?_⟩
  let f : Hy VField := scroll (i*p) (((2 : ℝ)^j)⁻¹ • u)

  have hf : Converge 3 0 f := by
    apply of_cd_small (k := 3)
    intro r hr
    filter_upwards [hj, he.strict.lt_mul hr] with i' hj he
    rw [abs_one, mul_one] at he
    exact (hj.recenter _).mono ((le_abs_self _).trans he.le)
  have hu : Converge 3 (unwrap 1 0) (unwrap 1 f) :=
    fun x hx => (weight_cd _ hx).tendsCAt.smul (hf x hx)
  refine ⟨hu.bound.lower le_top, fun k => (hu.pd_right k (m := 2) (by decide)).bound.lower le_top,
    fun k m => ?_⟩
  exact ((((hu.pd_right k (m := 2) (by decide)).pd_right m (m := 0) (by decide)).bound.lower
    le_top).scale hδ)

theorem frame_reg {l k} {f : T → E} (h : IsCd k f) (i) :
    Weak.Reg k X (frame p l f i) := fun _ hx =>
  (weight_cd _ hx).smul ((h.recenter _).contDiffAt hx)

theorem separate (hp : 0 < p) (hu : Ev (IsCd 3 u))
    (h : ∀ c : Hy ℝ, Level p tiny δ (c • u)) : Ev (u = 0) := by
  have hc : Ev (∀ c : ℝ, Check p δ (c • u)) := ev_forall.mpr fun c => (h c).check
  filter_upwards [hu, hc] with i hu hc
  funext x
  by_cases hx : x = 0
  · rw [hx]; exact hu.at_zero
  obtain ⟨n, hn⟩ := into hp hx
  let f := frame p 1 u (-n)
  let r := lpNorm f 2 (vol (window p))
  have he : f =ᵐ[vol (window p)] 0 := by
    have e := (hc 1 (-n) none).1
    rw [one_smul] at e
    apply (lpNorm_eq_zero e (by norm_num)).mp
    change r = 0
    by_contra hr
    have e := (hc (2 / r) (-n) none).2
    rw [crop, frame_smul, lpNorm_const_smul] at e
    change |‖2 / r‖ * r| ≤ 1 at e
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ← abs_mul, div_mul_cancel₀ _ hr] at e
    norm_num at e

  have cf : ContinuousOn f (interior (window p)) :=
    fun y hy => (frame_reg hu _ _ (window_sub (interior_subset hy))).continuousAt.continuousWithinAt
  have hz := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset he)
    isOpen_interior cf continuousOn_const hn
  unfold f at hz
  rw [frame, unwrap, scroll_apply, neg_mul, dy_neg_dy,
    Pi.zero_apply, smul_eq_zero] at hz
  exact hz.resolve_left (inv_ne_zero (pow_ne_zero _ (rad_pos_iff.mpr
    (window_sub (interior_subset hn))).ne'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
