module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchProof

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Proof of the sharp patch estimate for re-seeding

Guide:

* Sharp bounds and jet energy. Estimates throughout are uniform over indexed
  families. Budget `d` is for the norm, not squared norm. `Local` uses
  integrals of squared jet norm through level m; equivalence with energy in
  `local_iff`. The bounds localize (e.g. `Local.mask`).
* Sharp torus bridge: for smooth periodic fields these budgets on a fundamental
  cube are equivalent to the Fourier-Sobolev bounds on the torus (`TorBound`).
  For the cube centered at zero see `center_est` and `center_tor`.
* Importing/exporting estimates. We use the solver,
  with the same transplant to the torus via a Stamp. See `raw_import` for
  transfer to the torus of a bound on the difference of two data;
  `extract_export` to pull back. These preserve the anisotropic count
  (`Aniso`): j spatial derivatives of metric, j-1 of second form.
* Solver stability. `Tie` is for two data bounded, difference of order d,
  with anisotropic count at j = 8+m. We reuse Link calculus at
  scale one. Encoding and decoding respect Tie (first component, the
  metric variable, is decoupled: `Tie.comp`). On such a pair in solver
  requests, the residual difference is order d through j-2 derivatives
  (`Test.residual`). And if the request sources are also paired through j-2,
  the corrections themselves satisfy Tie (`Test.response`: use solver
  fixed point stability `Paired.u_link`; the parametrix
  then recovers the derivatives).
* Gluing requests (`estimate`). Use a comparison request (zero source,
  hence exactly zero correction). Source on Euclidean side is a supported
  residual difference near patch region. Jets of stamped source are bounded
  by those of stamped data's residual difference (`source_jet`, using
  support and exact dilation covariance near patch). Thus `residual`
  gets the source stability input to `response`, via fundamental cube bridge.
* `sharp`: assembly using `Stamp.solves` from `estimate` above.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ADS ADS.Patch Set MeasureTheory

namespace SharpProof
open scoped VacuumCollapse.Extensions.Matrix

open ADS.Patch.Tor Constraint PDE Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open ENNReal (ofReal)

local notation "X" => V 3

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {f : ι → X → E}

/-! ## Sharp bounds and jet energy -/

/-- A squared budget. -/
def Budget (d : ι → ℝ) (u : ι → ENNReal) : Prop :=
  ∃ C < ⊤, ∀ i, u i ≤ C * ofReal (d i)^2

variable {d : ι → ℝ} {u v : ι → ENNReal}

namespace Budget

lemma mono (h : Budget d u) (e : ∀ i, v i ≤ u i) : Budget d v :=
  let ⟨C, hc, b⟩ := h
  ⟨C, hc, fun i => (e i).trans (b i)⟩

lemma mul (h : Budget d u) {a : ENNReal} (ha : a < ⊤) :
    Budget d (fun i => a * u i) :=
  let ⟨C, hc, b⟩ := h
  ⟨a*C, ENNReal.mul_lt_top ha hc, fun i => by rw [mul_assoc]; exact mul_le_mul_right (b i) _⟩

lemma add (h : Budget d u) (k : Budget d v) : Budget d (fun i => u i + v i) :=
  let ⟨C, hc, b⟩ := h
  let ⟨C', hc', b'⟩ := k
  ⟨C+C', ENNReal.add_lt_top.mpr ⟨hc, hc'⟩, fun i => by
    rw [add_mul]; exact add_le_add (b i) (b' i)⟩

lemma std (h : ∀ i, u i ≤ ofReal (d i)^2) : Budget d u :=
  ⟨1, ENNReal.one_lt_top, fun i => by rw [one_mul]; exact h i⟩

lemma real (h : Budget d u) : ∃ C : ℝ, 0 < C ∧ ∀ i, u i ≤ ofReal (C*d i)^2 := by
  obtain ⟨C, hC, b⟩ := h
  have hc := C.toReal_nonneg
  refine ⟨C.toReal+1, by positivity, fun i => (b i).trans ?_⟩
  rw [ENNReal.ofReal_mul (by positivity), mul_pow,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ C.toReal+1)]
  exact mul_le_mul_left (by
    calc
      _ = _ := (ENNReal.ofReal_toReal hC.ne).symm
      _ ≤ ofReal ((C.toReal+1)^2) := ENNReal.ofReal_le_ofReal (by nlinarith)) _

end Budget

def jetCost (m : ℕ) (f : X → E) (x : X) := ofReal (jnorm m f x)^2

def Local (d : ι → ℝ) (m : ℕ) (U : Set X) (f : ι → X → E) :=
  Budget d (fun i => ∫⁻ x in U, jetCost m (f i) x)

lemma cost_le (m : ℕ) (f : X → E) (x) :
    jetCost m f x ≤ WideNorm.energy m f x := by
  suffices ∃ j ≤ m, jnorm m f x = ‖iteratedFDeriv ℝ j f x‖ by
    obtain ⟨j, hj, e⟩ := this
    rw [jetCost, e, ofReal_norm]
    exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k f x‖ₑ^2)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  induction m with
  | zero => exact ⟨0, le_rfl, by rw [jnorm_zero, norm_iteratedFDeriv_zero]⟩
  | succ m ih =>
    obtain ⟨j, hj, e⟩ := ih
    simp_rw [jnorm_succ]
    rcases max_choice (jnorm m f x) ‖iteratedFDeriv ℝ (m+1) f x‖ with h | h
    · exact ⟨j, by omega, h.trans e⟩
    · exact ⟨_, le_rfl, h⟩

variable {D U : Set X}

lemma local_iff :
    Local d m U f ↔ Budget d (fun i => ∫⁻ x in U, WideNorm.energy m (f i) x) := by
  refine ⟨fun h => ?_, fun h => h.mono (fun i => lintegral_mono (cost_le _ _))⟩
  have c : (m+1 : ENNReal) < ⊤ := by finiteness
  refine (Budget.mul h c).mono fun i => ?_
  rw [← lintegral_const_mul' _ _ c.ne]
  refine lintegral_mono fun x => ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (m+1), jetCost m (f i) x :=
      Finset.sum_le_sum fun j hj => by
        rw [← ofReal_norm]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (jnorm_le_iff.mp le_rfl j
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) _
    _ = (m+1 : ENNReal) * _ := by simp

lemma Local.compare (h : Local d m U f) (hu : MeasurableSet U)
    {g : ι → X → E} {C : ℝ} (hC : 0 ≤ C)
    (e : ∀ i x, x ∈ U → jnorm m (g i) x ≤ C * jnorm m (f i) x) :
    Local d m U g := by
  have c : ofReal C ^ 2 < ⊤ := by finiteness
  refine (Budget.mul h c).mono fun i => ?_
  rw [← lintegral_const_mul' _ _ c.ne]
  refine setLIntegral_mono' hu fun x hx => ?_
  rw [jetCost, jetCost, ← mul_pow, ← ENNReal.ofReal_mul hC]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (e i x hx)) _

lemma Local.dom (h : Local d m U f) (hu : MeasurableSet U)
    {g : ι → X → E} (e : ∀ i x, x ∈ U → jnorm m (g i) x ≤ jnorm m (f i) x) :
    Local d m U g :=
  h.compare hu zero_le_one (by simpa only [one_mul])

lemma Local.sub (h : Local d m U f) (hs : D ⊆ U) :
    Local d m D f :=
  Budget.mono h (fun _ => lintegral_mono_set hs)

/-- Masking local data. -/
lemma Local.mask (h : Local d m U f) (hf : ∀ i x, x ∈ U → ContDiffAt ℝ m (f i) x)
    {χ : X → ℝ} (hc : HasCompactSupport χ) (hs : ContDiff ℝ m χ) (hu : tsupport χ ⊆ U) :
    Local d m univ (fun i => χ • f i) ∧ ∀ i, ContDiff ℝ m (χ • f i) := by
  have off (i) {x} (hx : x ∉ tsupport χ) : χ • f i =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [Pi.smul_apply', hy, Pi.zero_apply, zero_smul, Pi.zero_apply]
  refine ⟨?_, fun i => contDiff_iff_contDiffAt.mpr fun x => ?_⟩
  swap
  · by_cases hx : x ∈ tsupport χ
    · exact hs.contDiffAt.smul (hf i x (hu hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (off i hx)
  obtain ⟨B, b⟩ := exists_cBall hc fun _ _ => hs.contDiffAt
  have := b.nonneg
  have h' : Local d m (tsupport χ) (fun i => χ • f i) := by
    refine (h.sub hu).compare hc.measurableSet (by positivity : 0 ≤ 2^m * B) fun i x hx =>
      (jnorm_smul hs.contDiffAt (hf i x (hu hx))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (b.bound x hx) (by positivity)) (jnorm_nonneg ..))
  refine Budget.mono h' fun i => ?_
  rw [setLIntegral_univ, setLIntegral_eq_of_support_subset]
  intro x hx
  by_contra e
  apply hx
  simp [jetCost, jnorm_congr (off i e), jnorm_zero_fun]

lemma Local.clm (h : Local d m U f) (hf : ∀ i, ContDiff ℝ m (f i))
    (hu : MeasurableSet U) (M : E →L[ℝ] E) :
    Local d m U (fun i x => M (f i x)) :=
  h.compare hu (norm_nonneg M) fun i _ _ => jnorm_clm_comp M (hf i).contDiffAt

lemma Local.dil (h : Local d m U f) (hf : ∀ i, ContDiff ℝ m (f i))
    {a : ℝ} (ha : a ≠ 0) :
    Local d m ((a • ·) ⁻¹' U) (fun i x => f i (a • x)) := by
  let A := a • ContinuousLinearMap.id ℝ X
  let C := max 1 ‖A‖ ^ m
  have hc : 0 ≤ C := by unfold C; positivity
  have c : ofReal C ^ 2 < ⊤ := by finiteness
  have e : MeasurableEmbedding (fun x : X => a • x) :=
    (Homeomorph.smulOfNeZero a ha).measurableEmbedding
  refine ((Budget.mul h (ENNReal.ofReal_lt_top
    (r := |(a ^ Module.finrank ℝ X)⁻¹|))).mul c).mono fun i => ?_
  calc
    _ ≤ ∫⁻ x in ((a • ·) ⁻¹' U), ofReal C ^ 2 * jetCost m (f i) (a • x) :=
      lintegral_mono fun x => by
        rw [jetCost, jetCost, ← mul_pow, ← ENNReal.ofReal_mul hc]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (jnorm_comp_clm A (hf i).contDiffAt)) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ c.ne]
      rw [← e.lintegral_map (jetCost m (f i)), ← e.restrict_map, Measure.map_addHaar_smul _ ha,
          Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-! ## Sharp torus bridge -/

abbrev TorBound (d : ι → ℝ) (m : ℕ) (f : ι → X → E) :=
  OK (HBall m) ⊤ f d

lemma Local.torus (h : Local d m cube f) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i, IsPeriodic (f i)) (hf : ∀ i, ContDiff ℝ m (f i)) :
    TorBound d m f := by
  obtain ⟨C, hC, b⟩ := Budget.real h
  refine ⟨2^m*C, by positivity, .of_forall fun i => ?_⟩
  rw [mul_assoc]
  refine hBall_of_iteratedFDeriv_l2 (hp i) (hf i) (mul_nonneg hC.le (hd i)) ?_
  intro k hk
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ENNReal.ofReal_pow (mul_nonneg hC.le (hd i))]
  refine le_trans ?_ (b i)
  have hk' : Continuous (fun x => ‖iteratedFDeriv ℝ k (f i) x‖ ^ 2) :=
    ((hf i).continuous_iteratedFDeriv (Nat.cast_le.mpr hk)).norm.pow 2
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_vol hk')
    (.of_forall fun x => sq_nonneg _)]
  refine lintegral_mono fun x => ?_
  rw [jetCost, ENNReal.ofReal_pow (norm_nonneg _)]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (jnorm_le_iff.mp le_rfl k hk)) _

lemma TorBound.base [FiniteDimensional ℝ E] (h : TorBound d 0 f) :
    Local d 0 cube f := by
  obtain ⟨A, hA, b⟩ := h
  obtain ⟨C, hC, k⟩ := HBall.exists_bound_integral_norm_sq (E := E)
  refine ⟨ofReal (C*A)^2, by finiteness, fun i => ?_⟩
  have hi := eventually_top.mp b i
  rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← ENNReal.ofReal_pow (mul_nonneg hC.le hi.nonneg)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (k hi))
  have g : Continuous (fun x => ‖f i x‖ ^ 2) := hi.continuous.norm.pow 2
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_vol g)
    (.of_forall fun x => sq_nonneg _)]
  refine lintegral_mono fun x => ?_
  rw [jetCost, jnorm_zero, ENNReal.ofReal_pow (norm_nonneg _)]

lemma TorBound.cube_est [FiniteDimensional ℝ E] (h : TorBound d m f)
    (hf : ∀ i, ContDiff ℝ m (f i)) :
    Local d m cube f := by
  induction m generalizing E with
  | zero => exact h.base
  | succ m ih =>
    have df : TorBound d m (fun i => fderiv ℝ (f i)) :=
      h.imp_mul (by norm_num : (0:ℝ) < 3)
        (.of_forall fun i _ b => b.fderiv_of_contDiff ((hf i).of_le (by norm_cast; omega)))
    have lo := TorBound.base (h.h_lower (Nat.zero_le _))
    refine (Budget.add lo (ih df (fun i => (hf i).fderiv_right (by simp)))).mono fun i => ?_
    have c : Measurable (jetCost 0 (f i)) := by
      unfold jetCost
      simp only [jnorm_zero]
      exact (ENNReal.continuous_ofReal.comp (hf i).continuous.norm).measurable.pow_const _
    rw [← lintegral_add_left c]
    refine lintegral_mono fun x => ?_
    simp only [jetCost, jnorm_succ', jnorm_zero]
    rcases max_choice ‖f i x‖ (jnorm m (fderiv ℝ (f i)) x) with e | e
    · rw [e]; exact le_self_add
    · rw [e]; exact le_add_self

/-- Centered fundamental cube. -/
def center : Set X := {x | ‖x‖ ≤ 1/2}

lemma center_meas : MeasurableSet center :=
  (isClosed_le continuous_norm continuous_const).measurableSet

def corner : X := fun _ => -(1/2)

lemma preimage_center : (· + corner) ⁻¹' center = cube := by
  ext y
  change ‖y + corner‖ ≤ 1/2 ↔ _
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le, corner, cube, mem_Icc, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, ← forall_and]
  exact forall_congr' fun _ => and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

lemma center_iff :
    Local d m center f ↔ Local d m cube (fun i x => f i (x+corner)) := by
  have e : MeasurableEmbedding (· + corner) := (Homeomorph.addRight _).measurableEmbedding
  have p := (measurePreserving_add_right volume corner).restrict_preimage center_meas
  rw [preimage_center] at p
  unfold Local
  apply iff_of_eq
  congr 1
  funext i
  rw [← p.lintegral_comp_emb e]
  simp only [jetCost, jnorm_comp_add_right]

lemma TorBound.shift (h : TorBound d m f) (v) :
    TorBound d m (fun i x => f i (x + v)) :=
  h.imp (.of_forall fun _ _ b => b.translate v)

lemma TorBound.center_est [FiniteDimensional ℝ E] (h : TorBound d m f)
    (hf : ∀ i, ContDiff ℝ m (f i)) :
    Local d m center f :=
  center_iff.mpr ((h.shift _).cube_est fun i => (hf i).comp (contDiff_id.add contDiff_const))

lemma Local.center_tor (h : Local d m center f) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i, IsPeriodic (f i)) (hf : ∀ i, ContDiff ℝ m (f i)) :
    TorBound d m f := by
  simpa only [neg_add_cancel_right] using
    ((center_iff.mp h).torus hd (fun i => (hp i).translate _)
      (fun i => (hf i).comp (contDiff_id.add contDiff_const))).shift (-corner)

/-! ## Importing and exporting estimates -/

lemma Local.put (h : Local d m U f) (hd : ∀ i, 0 ≤ d i)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (s : Stamp D U) (M : E →L[ℝ] E) :
    TorBound d m (fun i => s.put M (f i)) := by
  obtain ⟨mask, g⟩ := h.mask (fun i x hx => contDiffAt_infty.mp
    ((hf i).contDiffAt (s.opened.mem_nhds hx)) m) s.compact (contDiff_infty.mp s.smooth m) s.tsupp
  refine Local.center_tor ?_ hd (fun _ => s.per M _) (fun i =>
    contDiff_infty.mp (s.put_smooth M (hf i)) m)
  have b := (mask.clm g MeasurableSet.univ M).dil
    (fun i => M.contDiff.comp (g i)) s.pos.ne'
  rw [preimage_univ] at b
  exact (b.sub (subset_univ _)).dom center_meas (fun i x hx =>
    (jnorm_congr (s.center_near M (f i) hx)).le)

lemma TorBound.pull [FiniteDimensional ℝ E] (h : TorBound d m f)
    (hf : ∀ i, ContDiff ℝ m (f i))
    (s : Stamp D U) (M : E →L[ℝ] E) :
    Local d m univ (fun i => s.χ • (fun x => M (f i (s.a⁻¹ • x)))) := by
  have b := ((h.center_est hf).clm hf center_meas M).dil
    (fun i => M.contDiff.comp (hf i)) (inv_ne_zero s.pos.ne')
  refine (b.mask (fun i _ _ => (M.contDiff.comp ((hf i).comp
    (contDiff_id.const_smul s.a⁻¹))).contDiffAt)
    s.compact (contDiff_infty.mp s.smooth m) ?_).1
  intro x hx
  exact (s.fits _ (by rwa [smul_inv_smul₀ s.pos.ne'])).le.trans (by norm_num)

/-! ### Anisotropic pairs -/

open scoped FastInstances.Normed
sb_fix_matrix

def Aniso (d : ι → ℝ) (j : ℕ) (p : ι → Pair) : Prop :=
  TorBound d j (fst ∘ p) ∧ TorBound d (j-1) (snd ∘ p)

variable {j : ℕ} {p q : ι → Pair}

lemma Aniso.both (h : Aniso d j p) : TorBound d (j-1) p :=
  (h.1.h_lower (Nat.sub_le _ _)).h_prodMk h.2

lemma raw_import (s : Stamp D U) (hd : ∀ i, 0 ≤ d i)
    (hf : ∀ i, ContDiffOn ℝ ∞ (p i - q i) U)
    (h : Budget d (fun i => sobSq j U (p i - q i))) :
    Aniso d j (fun i => s.raw (p i) - s.raw (q i)) := by
  simp_rw [s.raw_sub]
  have a : Local d j U (fun i => fst (p i - q i)) :=
    local_iff.mpr (h.mono fun _ => le_self_add)
  have b : Local d (j-1) U (fun i => snd (p i - q i)) :=
    local_iff.mpr (h.mono fun _ => le_add_self)
  exact ⟨a.put hd (fun i => (hf i).fst) s (ContinuousLinearMap.id ℝ (Mat 3 3)),
    b.put hd (fun i => (hf i).snd) s (s.a • ContinuousLinearMap.id ℝ (Mat 3 3))⟩

lemma extract_export (s : Stamp D U) (hf : ∀ i, ContDiff ℝ ∞ (p i))
    (h : Aniso d j p) :
    Budget d (fun i => sobSq j univ (s.extract (p i))) := by
  have a : Local d j univ (fun i => fst (s.extract (p i))) :=
    h.1.pull (fun i => contDiff_infty.mp (hf i).fst _)
      s (ContinuousLinearMap.id ℝ (Mat 3 3))
  have b : Local d (j-1) univ (fun i => snd (s.extract (p i))) :=
    h.2.pull (fun i => contDiff_infty.mp (hf i).snd _)
      s (s.a⁻¹ • ContinuousLinearMap.id ℝ (Mat 3 3))
  exact Budget.add (local_iff.mp a) (local_iff.mp b)

/-! ## Solver stability with full derivative count -/

lemma Aniso.restore (hd : ∀ i, d i ≤ 1) (h : Aniso d j (fun i => p i - q i))
    (k : Aniso 1 j q) : Aniso 1 j p := by
  have t : Aniso 1 j (fun i => (p i - q i) + q i) :=
    ⟨(h.1.mono (.of_forall hd)).add k.1, (h.2.mono (.of_forall hd)).add k.2⟩
  simpa only [sub_add_cancel] using t

lemma aniso_const {p} (h : Datum p) : Aniso (1 : ι → ℝ) j (fun _ => p) := by
  obtain ⟨_, b⟩ := h.ball j
  have a : TorBound (1 : ι → ℝ) j (fun _ => p) := .of_bound (.of_forall fun _ => b)
  exact ⟨a.h_fst, a.h_snd.h_lower (Nat.sub_le ..)⟩

variable {t : Scale ι} {n : ℕ}

lemma top_stair (ht : t.q = 1) :
    Stair t n m f d ↔ TorBound d (n+m) f := by
  constructor
  · intro h
    simpa only [ht, one_pow, one_mul] using h.level le_rfl
  · intro h
    constructor
    intro i hi
    rw [ht, one_pow, one_mul]
    exact h.h_lower (by omega)

lemma top_gap (ht : t.q = 1) {g} (h : Link t n m f g) :
    TorBound t.d (n+m) (fun i => f i - g i) := (top_stair ht).mp h.gap

structure Tie (t : Scale ι) (m : ℕ) (p q : ι → Pair) : Prop where
  pair : Link t 7 m p q
  hi : Link t 8 m (fst ∘ p) (fst ∘ q)

namespace Tie

lemma make (ht : t.q = 1) (h : Aniso 1 (8+m) p) (k : Aniso 1 (8+m) q)
    (l : Aniso t.d (8+m) (fun i => p i - q i)) : Tie t m p q :=
  ⟨⟨(top_stair ht).mpr (h.both.h_lower (by omega)),
    (top_stair ht).mpr (k.both.h_lower (by omega)),
    (top_stair ht).mpr (l.both.h_lower (by omega))⟩,
    ⟨(top_stair ht).mpr h.1, (top_stair ht).mpr k.1, (top_stair ht).mpr l.1⟩⟩

lemma gap (h : Tie t m p q) (ht : t.q = 1) :
    Aniso t.d (8+m) (fun i => p i - q i) :=
  ⟨top_gap ht h.hi, (top_gap ht h.pair).h_snd.h_lower (by omega)⟩

local notation "MM" => Mat 3 3 × Mat 3 3

/-- Smooth change of variables, triangular in the components. -/
lemma comp (h : Tie t m p q) (k : Safe)
    (hp : ∀ i x, p i x ∈ k.K) (hq : ∀ i x, q i x ∈ k.K)
    {φ : (MM) → MM} (φ₁ : Mat 3 3 → Mat 3 3)
    (e : ∀ z, (φ z).1 = φ₁ z.1)
    (hf : ∀ z, 0 < z.1.det → ContDiffAt ℝ ∞ φ z) :
    Tie t m (fun i x => φ (p i x)) (fun i x => φ (q i x)) := by
  refine ⟨h.pair.comp (by decide) k.compact.isClosed (fun z hz => hf z (k.pos z hz))
    hp hq, ?_⟩
  change Link _ _ _ (fun i x => (φ (p i x)).1) (fun i x => (φ (q i x)).1)
  simp only [e]
  refine h.hi.comp (by decide) (k.compact.image continuous_fst).isClosed
    (φ := φ₁) ?_ (fun i x => ⟨_, hp i x, rfl⟩) (fun i x => ⟨_, hq i x, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  rw [show φ₁ = fun u => (φ (u, 0)).1 from funext fun z => (e (z, 0)).symm]
  exact ((hf (z.1, 0) (k.pos z hz)).comp (f := fun z => (z, 0)) _
    (contDiffAt_id.prodMk contDiffAt_const)).fst

lemma linear_res (h : Tie t m p q) (ht : t.q = 1) (hp : ∀ i, Datum (p i))
    (hq : ∀ i, Datum (q i)) :
    TorBound t.d (6+m) (fun i => L (p i) - L (q i)) := by
  obtain ⟨A, hA, b⟩ := L_bound (6+m) (by omega)
  have g := h.gap ht
  obtain ⟨B, hB, k⟩ := g.1.bound₂ g.2
  refine ⟨A*B, mul_pos hA hB, k.mono fun i hi => ?_⟩
  dsimp only
  rw [mul_assoc, ← L_sub (by decide : 4 ≤ 6)
    ((hp i).pair 6).choose_spec ((hq i).pair 6).choose_spec]
  exact b ⟨hi.1.lower (by omega), hi.2.lower (by omega)⟩

end Tie

variable {Λ : ℝ} {w : Pair} {S : Submodule ℝ Source}

/-- Controlled comparison, not yet assuming stability of the request source. -/
structure Test (s : Solver Λ w D S) (t : Scale ι) (m : ℕ) (x y : ι → Request) : Prop where
  left (i) : Input Λ w D s.δ (x i)
  right (i) : Input Λ w D s.δ (y i)
  unit : t.q = 1
  data : Tie t m (Request.v ∘ x) (Request.v ∘ y)
  cosmo : Link t 6 m (fun i _ => (x i).Λ) (fun i _ => (y i).Λ)

namespace Test

variable [Change.API] {s : Solver Λ w D S} {x y : ι → Request} (h : Test s t m x y)
include h

lemma encoded : Tie t m (encode ∘ Request.v ∘ x) (encode ∘ Request.v ∘ y) :=
  h.data.comp s.raw (fun i => s.before (h.left i)) (fun i => s.before (h.right i))
    (φ := enc) toH (fun _ => rfl) (fun _ => Change.API.enc)

lemma residual :
    TorBound t.d (6+m) (fun i => Res (x i).Λ (x i).v - Res (y i).Λ (y i).v) := by
  have l := h.encoded.linear_res h.unit (fun i => (h.left i).datum.encode')
    (fun i => (h.right i).datum.encode')
  have n := Link.nonlinear (h.encoded.pair.weaken (by decide) (by omega))
    (h.encoded.hi.weaken (by decide) (by omega)) h.cosmo s.enc
    (fun i => s.before_enc (h.left i)) (fun i => s.before_enc (h.right i))
  refine (l.add (top_gap h.unit n)).congr (.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [Change.API.identity _ (h.left i).datum.valid ((h.left i).datum.pair 6).choose_spec,
      Change.API.identity _ (h.right i).datum.valid ((h.right i).datum.pair 6).choose_spec,
      add_sub_add_comm]

lemma response (hf : Link t 6 m (Request.f ∘ x) (Request.f ∘ y)) :
    Tie t m (s.corr ∘ x) (s.corr ∘ y) := by
  have cmp : s.Paired t m x y := ⟨h.left, h.right, h.data.pair, hf, h.cosmo⟩
  have lift := s.link_P cmp.u_link
  have raised : Tie t m (s.raised ∘ x) (s.raised ∘ y) :=
    ⟨h.encoded.pair.add lift.1, h.encoded.hi.add lift.2⟩
  have safe {r} (hr : Input Λ w D s.δ r) (z) : s.raised r z ∈ s.enc.K :=
    (s.after hr (s.u_low hr hr.low)).2 z
  have back := raised.comp s.enc (fun i => safe (h.left i)) (fun i => safe (h.right i))
    (φ := dec) fromH (fun _ => rfl) (fun _ => Change.API.dec)
  exact ⟨back.pair.sub h.data.pair, back.hi.sub h.data.hi⟩

end Test

lemma link_zero (ht : t.q = 1) (hd : ∀ i, t.d i ≤ 1)
    (h : TorBound t.d (n+m) f) : Link t n m f (fun _ => 0) := by
  refine ⟨(top_stair ht).mpr (h.mono (.of_forall hd)),
    (top_stair ht).mpr (.zero (.of_forall fun _ => zero_le_one)), (top_stair ht).mpr ?_⟩
  simpa only [sub_zero]

/-! ## Gluing requests -/

variable [Change.API] [SecondAPI]

/-- The stamped source near D agrees with the stamped residual difference;
off D it vanishes. This gives domination of its jets. -/
lemma source_jet (s : Stamp D U)
    {v w : Data} {g : Source} (hv : Patch.Good U v) (hw : Patch.Good U w)
    (hg : Function.support g ⊆ D) (eqn : U.EqOn g (Res Λ w - Res Λ v)) (y) (hy : y ∈ center) :
    jnorm m (s.source g) y ≤
      jnorm m (Res (s.a^2*Λ) (s.raw v) - Res (s.a^2*Λ) (s.raw w)) y := by
  have t := (continuous_const_smul s.a).tendsto y
  by_cases h : s.a • y ∈ D
  · rw [← jnorm_neg (f := _ - _), neg_sub]
    refine (jnorm_congr ?_).le
    unfold Stamp.source
    refine (s.plateau_put _ _ h).trans ?_
    filter_upwards [t.eventually (s.opened.mem_nhds (s.sub h)),
      t.eventually (eventually_eventually_nhds.mpr (s.raw_pull h v)),
      t.eventually (eventually_eventually_nhds.mpr (s.raw_pull h w))] with z hz pv pw
    change s.a^2 • g _ = _
    rw [eqn hz, Pi.sub_apply, s.residual_pull (s.datum hw) pw, s.residual_pull (s.datum hv) pv,
        inv_smul_smul₀ s.pos.ne', ← smul_sub, inv_pow,
        smul_inv_smul₀ (pow_ne_zero _ s.pos.ne'), Pi.sub_apply]
  · have van : s.source g =ᶠ[𝓝 y] 0 := by
      unfold Stamp.source
      refine (s.center_near _ _ hy).trans ?_
      filter_upwards [t.eventually (s.region.compact.isClosed.isOpen_compl.mem_nhds h)] with z hz
      have : g (s.a • z) = 0 := not_not.mp (fun e => hz (hg e))
      rw [Pi.smul_apply', this, smul_zero, map_zero, Pi.zero_apply]
    rw [jnorm_congr van, jnorm_zero_fun]
    exact jnorm_nonneg ..

omit [SecondAPI] in
lemma res_smooth (Λ : ℝ) {w} (hw : Datum w) : ContDiff ℝ ∞ (Res Λ w) := by
  have g : Patch.Good univ w := ⟨hw.smooth.contDiffOn,
    fun x _ => ⟨hw.valid.2 x, (hw.valid.1 x).2⟩⟩
  exact contDiffOn_univ.mp (g.res_cd isOpen_univ Λ)

local notation "flat" => Data.euclidean

structure Case (D U : Set X) (δ : ℝ) (j : ℕ) where
  v : Data
  g : Source
  w : Data
  b : ℝ
  left : Small 0 flat D U δ 0 v g
  right : Small 0 flat D U δ 0 w 0
  eqn : U.EqOn g (Res 0 w - Res 0 v)
  base : sobSq j U (w - flat) ≤ 1
  nonneg : 0 ≤ b
  small : b ≤ 1
  gap : sobSq j U (v - w) ≤ ofReal b ^ 2

variable {s : Stamp D U}

lemma estimate (P : s.Pack 0 flat S) {c} (k : Stamp.Costs s 10 c) (m : ℕ) :
    Budget Case.b (fun i : Case D U (P.δ/c) (8+m) =>
      sobSq (8+m) univ (s.reply P 0 i.v i.g)) := by
  let I := Case D U (P.δ/c) (8+m)
  let t : Scale I := ⟨1, fun _ => le_rfl, Case.b, Case.nonneg⟩
  let x (i : I) := s.lift 0 i.v i.g
  let y (i : I) := s.lift 0 i.w 0
  have T : Test P t m x y := by
    refine ⟨fun i => Stamp.input P k i.left, fun i => Stamp.input P k i.right, rfl, ?_, ?_⟩
    · have aw := (raw_import s (d := 1) (p := Case.w) (q := fun _ => flat)
        (fun _ => zero_le_one) (fun i : I => i.right.good.smooth.sub contDiffOn_const)
        (j := 8+m) (.std (fun i => by simpa using i.base)))
        |>.restore (fun _ => le_rfl) (aniso_const P.datum)
      have gap := raw_import s (p := Case.v) (q := Case.w)
        t.nonneg (fun i => i.left.good.smooth.sub i.right.good.smooth) (.std Case.gap)
      exact Tie.make rfl (gap.restore Case.small aw) aw gap
    · simp only [x, y, mul_zero]
      change Link t 6 m (fun _ => (0 : X → ℝ)) (fun _ => 0)
      exact link_zero rfl Case.small (.zero (.of_forall t.nonneg))
  have J := T.residual.center_est (fun i => contDiff_infty.mp
    ((res_smooth _ (T.left i).datum).sub (res_smooth _ (T.right i).datum)) _)
  have y0 : Request.f ∘ y = fun _ => 0 := funext (fun _ => map_zero s.source)
  have fy : Link t 6 m (Request.f ∘ x) (Request.f ∘ y) := by
    rw [y0]
    refine link_zero T.unit Case.small (Local.center_tor ?_ t.nonneg
      (fun i => s.source_per i.g)
      (fun i => contDiff_infty.mp (T.left i).smooth _))
    exact J.dom center_meas (fun i =>
      source_jet s i.left.good i.right.good i.left.supp i.eqn)
  have a := (T.response fy).gap T.unit
  have yzero : P.corr ∘ y = fun _ => 0 :=
    funext fun i => P.zero (T.right i) (congrFun y0 i)
  rw [yzero] at a
  simp only [sub_zero] at a
  exact extract_export s (fun i => P.smooth (T.left i)) a

end SharpProof

open Constraint

public theorem sharp [SecondAPI] [Change.API] [Ell.API] : Sharp where
  patch {D U} _ hd hu hs det := by
    obtain ⟨s⟩ := Stamp.get hd hu hs
    have hw := good_euclidean U
    obtain ⟨P⟩ := Tor.solver (s.datum hw) s.cone (s.cols det) (s.density hw det)
    obtain ⟨_, k⟩ := s.costs 10
    refine ⟨_, div_pos P.pos k.pos, _, Stamp.solves det P k, ?_⟩
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ j)
    obtain ⟨C, hC, b⟩ := (SharpProof.estimate P k m).real
    exact ⟨C, hC, fun v g w a h h' e d₀ a₀ a₁ d₁ => b ⟨v, g, w, a, h, h', e, d₀, a₀, a₁, d₁⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.sharp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
