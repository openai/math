module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spectral cut: contour and dynamics

Implementation for `Contour`; techniques also reused downstream in
`Quasi` and `Floquet`. Suppose the circle of radius `s` avoids the spectrum
throughout some interval just below `r`.

* Abstract dynamics: in the `Cut` setting the forward iterates on the
  inner part grow at an exponential rate strictly less than `r`, while
  on the outer part the negative iterates `N n` grow at any rate greater
  than `r⁻¹` (bounds with constants). These estimates force complementary
  projections, respected by intertwiners.
* Contour: `coef A s k` integrates `z ^ k • R(z)`, where `R` is the resolvent,
  on the circle. These coefficients are independent of `s` on that
  interval. For `k = -n ≤ 0`, we work with
  `N n = (if n = 0 then 1 else 0) - coef A s (-n)`; see `raw` and `negLim`.
  This gives the abstract dynamics by contour calculus:
  multiplication by `A` gives a recurrence using `A R(z) = z R(z) - 1`.
  In particular, `A ^ n * (1 - N 0) = coef A s n`. The forward and backward
  estimates follow directly from contour bounds as `s` ranges below `r`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : E →L[ℂ] E} {B : F →L[ℂ] F} {r : ℝ}
  {N : ℕ → E →L[ℂ] E} {M : ℕ → F →L[ℂ] F}

/-- Abstract dichotomy from contour coefficients. `N 0` is the
outer projection; `N n` its backward iterate. Idempotence follows
from the estimates. -/
structure Cut (A : E →L[ℂ] E) (r : ℝ) (N : ℕ → E →L[ℂ] E) : Prop where
  comm (n : ℕ) : Commute A (N n)
  step (n : ℕ) : A * N (n + 1) = N n
  innerEst : ∃ (q C : ℝ), 0 < q ∧ q < r ∧ 0 < C ∧
    ∀ n : ℕ, ‖A ^ n * (1 - N 0)‖ ≤ C * q ^ n
  outerEst (s : ℝ) (hs : r⁻¹ < s) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖N n‖ ≤ C * s ^ n

def Exponential (q : ℝ) (x : ℕ → E) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖x n‖ ≤ C * q ^ n

variable {σ : ℂ →+* ℂ} [RingHomIsometric σ]

lemma Exponential.map {q : ℝ} {x : ℕ → E} (hx : Exponential q x)
    (f : E →SL[σ] F) : Exponential q (fun n => f (x n)) := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨‖f‖ * C, fun n => ?_⟩
  rw [mul_assoc]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))

/-- Characterizes the inner part: forward orbit grows at rate strictly less than `r`. -/
def Slow (A : E →L[ℂ] E) (r : ℝ) (x : E) : Prop :=
  ∃ q, 0 < q ∧ q < r ∧ Exponential q (fun n => (A ^ n) x)

/-- Characterizes the outer part: arbitrarily long backward orbits with bounds. -/
def Fast (A : E →L[ℂ] E) (r : ℝ) (x : E) : Prop :=
  ∀ s : ℝ, r⁻¹ < s → ∃ y : ℕ → E, (∀ n, (A ^ n) (y n) = x) ∧ Exponential s y

lemma exp_zero {s q : ℝ} (h : 0 ≤ s * q) (h' : s * q < 1)
    {K : ℕ → E →L[ℂ] E} (hK : Exponential s K)
    {x : ℕ → E} (hx : Exponential q x)
    {y : E} (hy : ∀ n, K n (x n) = y) :
    y = 0 := by
  obtain ⟨C, hC⟩ := hK
  obtain ⟨D, hD⟩ := hx
  apply norm_le_zero_iff.mp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h h').const_mul (C * D)
  rw [mul_zero] at ht
  apply ge_of_tendsto' ht
  intro n
  rw [← hy n, mul_pow, mul_mul_mul_comm C D]
  exact (K n).le_of_opNorm_le_of_le (hC n) (hD n)

lemma buffer {q : ℝ} (hq : 0 < q) (h : q < r) :
    ∃ s, r⁻¹ < s ∧ 0 < s ∧ s * q < 1 := by
  have hr := hq.trans h
  obtain ⟨s, hs, hs'⟩ := exists_between (one_div_lt_one_div_of_lt hq h)
  exact ⟨s, by simpa using hs, (one_div_pos.mpr hr).trans hs, (lt_div_iff₀ hq).mp hs'⟩

namespace Cut

lemma pow_step (h : Cut A r N) (m n : ℕ) : A ^ n * N (m + n) = N m := by
  induction n with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ n ih => rwa [pow_succ, ← Nat.add_assoc, mul_assoc, h.step]

lemma slow (h : Cut A r N) (x : E) : Slow A r (x - N 0 x) := by
  obtain ⟨q, C, hq, hqr, _, hb⟩ := h.innerEst
  refine ⟨q, hq, hqr, C * ‖x‖, fun n => ?_⟩
  rw [mul_right_comm]
  exact (A ^ n * (1 - N 0)).le_of_opNorm_le (hb n) x

lemma fast (h : Cut A r N) (m : ℕ) (x : E) : Fast A r (N m x) := by
  intro s hs
  obtain ⟨C, _, hb⟩ := h.outerEst s hs
  refine ⟨fun n => N (m + n) x, fun n => DFunLike.congr_fun (h.pow_step m n) x,
    C * s ^ m * ‖x‖, fun n => ?_⟩
  rw [mul_right_comm, mul_assoc C, ← pow_add]
  exact (N _).le_of_opNorm_le (hb _) x

lemma kill (h : Cut A r N) (m : ℕ) {x : E} (hx : Slow A r x) : N m x = 0 := by
  obtain ⟨q, hq, hqr, hb⟩ := hx
  obtain ⟨s, hs, hs', hsq⟩ := buffer hq hqr
  obtain ⟨C, _, hC⟩ := h.outerEst s hs
  have hK : Exponential s (fun n => N (m + n)) :=
    ⟨C * s ^ m, fun n => by rw [mul_assoc, ← pow_add]; exact hC _⟩
  apply exp_zero (mul_pos hs' hq).le hsq hK hb
  intro n
  exact DFunLike.congr_fun (((h.comm _).pow_left n).eq.symm.trans (h.pow_step m n)) x

lemma preserve (h : Cut A r N) {x : E} (hx : Fast A r x) : N 0 x = x := by
  obtain ⟨q, C, hq, hqr, _, hb⟩ := h.innerEst
  obtain ⟨s, hs, hs', hsq⟩ := buffer hq hqr
  rw [mul_comm] at hsq
  obtain ⟨y, hy, hy'⟩ := hx s hs
  symm
  apply sub_eq_zero.mp
  apply exp_zero (mul_pos hq hs').le hsq (K := fun n => A ^ n * (1 - N 0)) ⟨C, hb⟩ hy'
  intro n
  rw [((Commute.one_right _).sub_right ((h.comm 0).pow_left n)).eq, mul_apply_eq_comp, hy]
  rfl

lemma mul_left (h : Cut A r N) (m : ℕ) : N 0 * N m = N m :=
  ContinuousLinearMap.ext fun x => h.preserve (h.fast m x)

lemma mul_right (h : Cut A r N) (m : ℕ) : N m * N 0 = N m := by
  refine ContinuousLinearMap.ext fun x => ?_
  have := h.kill m (h.slow x)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

lemma pow_eq (h : Cut A r N) (m : ℕ) : N 1 ^ (m + 1) = N (m + 1) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_one]
  | succ m ih =>
    rw [pow_succ', ih, ← h.step (m + 1), ← mul_assoc, ← (h.comm _).eq, h.step 0, h.mul_left]

/-- Functoriality (including for conjugate-linear intertwiners), by the dynamical
characterization: bounded intertwiners send slow to slow and fast to fast. -/
lemma intertwine (h : Cut A r N) (h' : Cut B r M)
    (f : E →SL[σ] F) (hmap : ∀ v, B (f v) = f (A v))
    (n : ℕ) (x : E) :
    M n (f x) = f (N n x) := by
  have hmn (k : ℕ) (v : E) : (B ^ k) (f v) = f ((A ^ k) v) := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, hmap]; rfl
  have hs : Slow B r (f (x - N 0 x)) := by
    obtain ⟨q, hq, hqr, hb⟩ := h.slow x
    refine ⟨q, hq, hqr, ?_⟩
    simp only [hmn]
    exact hb.map f
  have ha : Fast B r (f (N n x)) := by
    intro s hs'
    obtain ⟨y, hy, hb⟩ := h.fast n x s hs'
    exact ⟨fun k => f (y k), fun k => by rw [hmn, hy], hb.map f⟩
  have e := h'.kill n hs
  rw [map_sub, map_sub, sub_eq_zero] at e
  rw [e, ← h.pow_step 0 n, zero_add, mul_apply_eq_comp, ← hmn, ← mul_apply_eq_comp,
    ← ((h'.comm _).pow_left n).eq]
  simpa only [zero_add] using
    (DFunLike.congr_fun (h'.pow_step 0 n) (f (N n x))).trans (h'.preserve ha)

lemma power (h : Cut A r N) (k : ℕ) (hk : 0 < k) :
    Cut (A ^ k) (r ^ k) (fun n => N (k * n)) := by
  obtain ⟨q, C, hq, hqr, hC, hb⟩ := h.innerEst
  refine ⟨fun n => (h.comm _).pow_left k, ?_, ?_, ?_⟩
  · intro n
    rw [mul_add, mul_one, h.pow_step]
  · exact ⟨q ^ k, C, pow_pos hq _, pow_lt_pow_left₀ hqr hq.le hk.ne', hC, fun n => by
      rw [mul_zero, ← pow_mul, ← pow_mul]; exact hb _⟩
  · intro s hs
    rw [← inv_pow] at hs
    obtain ⟨t, ht, ht'⟩ := ((frequently_gt_nhds r⁻¹).and_eventually
      (((continuous_id.pow k).tendsto _).eventually (eventually_lt_nhds hs))).exists
    obtain ⟨D, hD, hb'⟩ := h.outerEst t ht
    refine ⟨D, hD, fun n => (hb' _).trans ?_⟩
    rw [pow_mul]
    have ht0 := (inv_pos.mpr (hq.trans hqr)).trans ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos ht0 k).le ht'.le _) hD.le

end Cut

variable [CompleteSpace E] {z : ℂ}

lemma map_circle [CompleteSpace F] {f : ℂ → E} (L : E →L[ℂ] F)
    (hf : CircleIntegrable f 0 r) :
    L (circleIntegral f 0 r) = circleIntegral (fun z => L (f z)) 0 r := by
  simp only [circleIntegral, ← L.intervalIntegral_comp_comm hf.out, map_smul]

lemma gap_open (h : CircleGap A r) : ∀ᶠ s in 𝓝 r, CircleGap A s := by
  let S := norm '' spectrum ℂ A
  have hc : IsClosed S := ((spectrum.isCompact A).image continuous_norm).isClosed
  have hr : r ∈ Sᶜ := by
    rintro ⟨z, hz, hzr⟩
    exact hz (h.mem z hzr)
  filter_upwards [hc.isOpen_compl.mem_nhds hr, eventually_gt_nhds h.pos] with s hs hs'
  exact ⟨hs', fun w hw => by_contradiction fun hw' => hs ⟨w, hw', hw⟩⟩

local notation "cPi" => (2 * Real.pi * Complex.I : ℂ)

def coef (A : E →L[ℂ] E) (r : ℝ) (k : ℤ) : E →L[ℂ] E :=
  cPi⁻¹ • circleIntegral (fun z => z ^ k • resolvent A z) 0 r

lemma z_ne (hr : 0 < r) (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 :=
  norm_pos_iff.mp ((mem_sphere_zero_iff_norm.1 hz).symm ▸ hr)

lemma dzpow (hz : z ≠ 0) (k : ℤ) : DifferentiableAt ℂ (fun w => w ^ k) z :=
  differentiableAt_id.zpow (Or.inl hz)

lemma deriv_R (h : CircleGap A r) (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    DifferentiableAt ℂ (resolvent A) z :=
  (spectrum.hasDerivAt_resolvent_const_left
    (h.mem z (mem_sphere_zero_iff_norm.1 hz))).differentiableAt

lemma deriv_pow_R (h : CircleGap A r) (hz : z ∈ Metric.sphere (0 : ℂ) r) (k : ℤ) :
    DifferentiableAt ℂ (fun w => w ^ k • resolvent A w) z :=
  (dzpow (z_ne h.pos hz) k).smul (deriv_R h hz)

lemma coef_eq {s : ℝ} (hrs : r ≤ s)
    (h : ∀ t ∈ Set.Icc r s, CircleGap A t) (k : ℤ) :
    coef A s k = coef A r k := by
  have hr := (h r (Set.left_mem_Icc.mpr hrs)).pos
  have hd (w : ℂ) (hw : dist w 0 ∈ Set.Icc r s) := deriv_pow_R (z := w) (h _ hw) rfl k
  unfold coef
  congr 1
  exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrs
    Set.countable_empty
    (fun w hw => (hd w ⟨not_lt.mp hw.2, hw.1⟩).continuousAt.continuousWithinAt)
    (fun w hw => hd w ⟨(lt_of_not_ge hw.1.2).le, le_of_lt hw.1.1⟩)

lemma int_pow_R (h : CircleGap A r) (k : ℤ) :
    CircleIntegrable (fun w => w ^ k • resolvent A w) 0 r :=
  ContinuousOn.circleIntegrable h.pos.le
    (fun _ hz => (deriv_pow_R h hz k).continuousAt.continuousWithinAt)

omit [CompleteSpace E] in
lemma int_pow (hr : 0 < r) (k : ℤ) (x : E) :
    CircleIntegrable (fun w => w ^ k • x) 0 r :=
  ContinuousOn.circleIntegrable hr.le
    (fun _ hz => ((dzpow (z_ne hr hz) k).continuousAt.smul
      continuousAt_const).continuousWithinAt)

lemma residue (hr : 0 < r) (k : ℤ) (x : E) :
    cPi⁻¹ • circleIntegral (fun w => w ^ k • x) 0 r = if k = -1 then x else 0 := by
  rw [circleIntegral.integral_smul_const, smul_smul]
  split_ifs with hk
  · subst k
    have hi := circleIntegral.integral_sub_inv_of_mem_ball
      (Metric.mem_ball_self (x := (0 : ℂ)) hr)
    simp only [sub_zero] at hi
    simp only [zpow_neg, zpow_one, hi, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  · have hi := circleIntegral.integral_sub_zpow_of_ne hk 0 0 r
    simp only [sub_zero] at hi
    rw [hi, mul_zero, zero_smul]

lemma coef_step (h : CircleGap A r)
    (L : (E →L[ℂ] E) →L[ℂ] E →L[ℂ] E)
    (hL : ∀ z ∈ resolventSet ℂ A, z • resolvent A z - L (resolvent A z) = 1)
    (k : ℤ) :
    L (coef A r k) = coef A r (k + 1) - if k = -1 then 1 else 0 := by
  unfold coef
  rw [map_smul, map_circle L (int_pow_R h k), ← residue h.pos, ← smul_sub,
    ← circleIntegral.integral_sub (int_pow_R h _) (int_pow h.pos _ _)]
  congr 1
  apply circleIntegral.integral_congr h.pos.le
  intro w hw
  dsimp only
  rw [map_smul, zpow_add₀ (z_ne h.pos hw), zpow_one, mul_smul, ← smul_sub,
    ← hL w (h.mem w (mem_sphere_zero_iff_norm.1 hw)), sub_sub_cancel]

omit [CompleteSpace E] in
lemma R_right (hz : z ∈ resolventSet ℂ A) : (z • 1 - A) * resolvent A z = 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, spectrum.resolvent_eq hz]
  exact (IsUnit.unit hz).mul_inv

omit [CompleteSpace E] in
lemma R_left (hz : z ∈ resolventSet ℂ A) : resolvent A z * (z • 1 - A) = 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, spectrum.resolvent_eq hz]
  exact (IsUnit.unit hz).inv_mul

lemma mul_coef (h : CircleGap A r) (k : ℤ) :
    A * coef A r k = coef A r (k + 1) - if k = -1 then 1 else 0 :=
  coef_step h (ContinuousLinearMap.mul ℂ _ A) (fun z hz => by
    have e := R_right hz
    rw [sub_mul, smul_mul_assoc, one_mul] at e
    exact e) k

lemma comm_coef (h : CircleGap A r) (k : ℤ) : Commute A (coef A r k) := by
  refine (mul_coef h k).trans
    (coef_step h ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip A) ?_ k).symm
  intro w hw
  have e := R_left hw
  rw [mul_sub, mul_smul_comm, mul_one] at e
  exact e

lemma exists_bound (h : CircleGap A r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C := by
  have hc : ContinuousOn (resolvent A) (Metric.sphere (0 : ℂ) r) :=
    fun _ hz => (deriv_R h hz).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).bddAbove_image hc.norm
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun z hz =>
    (hC ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩).trans (le_max_right _ _)⟩

omit [CompleteSpace E] in
lemma coef_bound (h : CircleGap A r) {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C) (k : ℤ) :
    ‖coef A r k‖ ≤ C * r ^ (k + 1) := by
  rw [zpow_add₀ h.pos.ne', zpow_one, ← mul_assoc, mul_comm _ r, mul_comm C]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h.pos.le
  intro w hw
  have hw' := mem_sphere_zero_iff_norm.1 hw
  rw [norm_smul, norm_zpow, hw']
  exact mul_le_mul_of_nonneg_left (hb w hw') (zpow_pos h.pos k).le

def raw (A : E →L[ℂ] E) (r : ℝ) (n : ℕ) : E →L[ℂ] E :=
  (if n = 0 then 1 else 0) - coef A r (-n : ℤ)

/-- Limit of `raw` as radius approaches from below (pattern matching for
convenient definitionally equal presentations). -/
def negLim (A : E →L[ℂ] E) (r : ℝ) : ℕ → E →L[ℂ] E
  | 0 => outerProj A r
  | 1 => outerInv A r
  | n + 2 => limUnder (𝓝[<] r) fun s => raw A s (n + 2)

omit [CompleteSpace E] in
lemma negLim_def (n : ℕ) : negLim A r n = limUnder (𝓝[<] r) fun s => raw A s n := by
  match n with
  | 0 =>
    change outerProj A r = _
    simp only [outerProj, raw, ↓reduceIte, coef, Nat.cast_zero, neg_zero, zpow_zero, one_smul]
  | 1 =>
    change outerInv A r = _
    simp only [outerInv, raw, one_ne_zero, ↓reduceIte, coef, Nat.cast_one, zpow_neg, zpow_one,
      zero_sub]
  | n + 2 => rfl

lemma negLim_ev (h : ∀ᶠ s in 𝓝[<] r, CircleGap A s) :
    ∀ᶠ s in 𝓝[<] r, CircleGap A s ∧ s < r ∧ negLim A r = raw A s := by
  obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hl] with s hs
  refine ⟨hl' hs, hs.2, funext fun n => ?_⟩
  rw [negLim_def]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  have hg (u : ℝ) (hu : u ∈ Set.Icc s t) : CircleGap A u :=
    hl' ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  unfold raw
  rw [coef_eq ht.1.le hg]

lemma negLim_eq (h : CircleGap A r) : negLim A r = raw A r := by
  obtain ⟨l, u, hr, hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp (gap_open h)
  have hg := negLim_ev ((gap_open h).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s, ⟨_, hs, he⟩, hs'⟩ := (hg.and (Ioo_mem_nhdsLT hr.1)).exists
  rw [he]
  funext n
  unfold raw
  rw [coef_eq hs.le (fun v hv => hl ⟨hs'.1.trans_le hv.1, hv.2.trans_lt hr.2⟩)]

lemma pos_bound (h : CircleGap A r) {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C) (n : ℕ) :
    ‖A ^ n * (1 - raw A r 0)‖ ≤ C * r ^ (n + 1) := by
  have he : A ^ n * (1 - raw A r 0) = coef A r n := by
    induction n with
    | zero =>
      simp only [pow_zero, raw, ↓reduceIte, Nat.cast_zero, neg_zero, sub_sub_cancel, one_mul]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_coef h, ite_eq_right (by omega), sub_zero, Nat.cast_succ]
  rw [he]
  exact_mod_cast coef_bound h hb n

omit [CompleteSpace E] in
lemma neg_bound (h : CircleGap A r) {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C) (n : ℕ) :
    ‖raw A r (n + 1)‖ ≤ C * r⁻¹ ^ n := by
  rw [raw, ite_eq_right (Nat.succ_ne_zero n), zero_sub, norm_neg]
  refine (coef_bound h hb _).trans_eq ?_
  rw [show (-((n + 1 : ℕ) : ℤ) + 1) = -n by omega, zpow_neg, zpow_natCast, inv_pow]

lemma raw_step (h : CircleGap A r) (n : ℕ) : A * raw A r (n + 1) = raw A r n := by
  rw [raw, ite_eq_right (Nat.succ_ne_zero n), zero_sub, mul_neg, mul_coef h, neg_sub, raw,
    show (-((n + 1 : ℕ) : ℤ) + 1) = -n by omega]
  simp only [show (-((n + 1 : ℕ) : ℤ) = -1) = (n = 0) by apply propext; omega]

lemma cut (h : ∀ᶠ s in 𝓝[<] r, CircleGap A s) : Cut A r (negLim A r) := by
  obtain ⟨s, hs, hsr, he⟩ := (negLim_ev h).exists
  obtain ⟨C, hC, hb⟩ := exists_bound hs
  refine ⟨fun n => ?_, fun n => by rw [he, raw_step hs],
    ⟨s, C * s, hs.pos, hsr, mul_pos hC hs.pos, fun n => ?_⟩, fun t ht => ?_⟩
  · rw [he, raw]
    refine Commute.sub_right ?_ (comm_coef hs _)
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · rw [he, mul_assoc, ← pow_succ']
    exact pos_bound hs hb n
  · have hr := hs.pos.trans hsr
    have ht0 := (inv_pos.mpr hr).trans ht
    have hu : ∀ᶠ u in 𝓝[<] r, u⁻¹ ≤ t :=
      ((continuousAt_inv₀ hr.ne').continuousWithinAt).eventually (ge_mem_nhds ht)
    obtain ⟨u, ⟨hu', _, he'⟩, hut⟩ := ((negLim_ev h).and hu).exists
    obtain ⟨D, hD, hb'⟩ := exists_bound hu'
    rw [he']
    refine ⟨max ‖raw A u 0‖ (D / t), (div_pos hD ht0).trans_le (le_max_right _ _), fun n => ?_⟩
    cases n with
    | zero => rw [pow_zero, mul_one]; exact le_max_left _ _
    | succ n =>
      refine (neg_bound hu' hb' n).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_pos.mpr hu'.pos).le hut n) hD.le).trans ?_
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht0).mp (le_max_right _ _)) (pow_pos ht0 n).le

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral
