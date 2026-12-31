module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.HasDerivWithinAt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Almost every timelike launch escapes

Ih1.4 (`Good.measure_zero_bad`). We directly verify the phase-volume
identity in position/slope coordinates: in dimension 3+1,
`|det g| / b^(5/2)` is a transported density.
Thus along any timelike trajectory staying in the chamber, at the seams:

* `J · const = L³ |det g_win| / b_win^(5/2)`, where J is the absolute Jacobian
  of the reverse flow to the launch slice and subscript win denotes the
  window metric units (length unit L).
* For a.e. launch we can assume `J ≥ L` eventually (compactness of the seam
  states and Borel-Cantelli on images of a small-Jacobian set).
* Hence any cluster point is null in the limiting station. Now we can apply
  the following dynamical argument.

## Dynamics at the limit of late steps

Consider step maps in a finite-dimensional space (the period evolution
of timelike observers in slope coordinates), approaching a limit map that
satisfies the Morse diagram test `Trapping s F`. If a.e. launch staying in the
chamber is already known to yield a relatively compact trajectory with limit
points in `s`, here is a mechanism to improve the conclusion: a.e. launch
cannot stay at all (`ae_not_restore`).

* A topological argument gives convergence of such trajectories to some fixed
  point. Indeed around any late indices, extract a two-sided limit orbit in the
  cluster set. The cluster set therefore contains at least one fixed point.
  Among them take one of highest rank. Failure to converge to it lets us extract
  around departures from a small neighborhood after longer and longer stays
  (`exit_orbit`). The resulting orbit cannot be constant, and backwards it has
  to converge to that fixed point, contradicting the rank choice.
* The expanding directions rule out positive measure of launches converging
  to a fixed point. Indeed near the point, differences in the cone stay in the
  cone and don't shrink. A local stable set at sufficiently late time therefore
  has differences avoiding the cone. By Steinhaus it has measure zero (apply to
  its closure).
* All that's used to pull these conclusions back is a differentiable map
  restoring the launch from any late state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open MeasureTheory Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise
sb_fix_matrix

section
namespace Emitter.Avoid

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `C¹` convergence of steps at points of a test set. -/
structure LateSteps (s : Set X) (F : X → X) (step : ℕ → X → X) : Prop where
  conv : ∀ x ∈ s, Tendsto (fun p => step p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F x))
  deriv : ∀ x ∈ s, ∀ᶠ p in atTop ×ˢ 𝓝 x, DifferentiableAt ℝ (step p.1) p.2
  conv_deriv : ∀ x ∈ s,
    Tendsto (fun p => fderiv ℝ (step p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ F x))

/-- A forward trajectory (on some tail) relatively compact in the test set. -/
structure Trajectory (s : Set X) (step : ℕ → X → X) (y : ℕ → X) : Prop where
  next : ∀ᶠ n in atTop, step n (y n) = y (n + 1)
  cluster : ∀ L : Ultrafilter ℕ, (L : Filter ℕ) ≤ atTop → ∃ x ∈ s, Tendsto y L (𝓝 x)

variable {s : Set X} {F : X → X} {step : ℕ → X → X} {y : ℕ → X}

/-! ## Two-sided limit orbits -/

theorem next_limit (h : LateSteps s F step) (hy : Trajectory s step y)
    {L : Filter ℕ} {m : ℕ → ℕ} (hm : Tendsto m L atTop)
    {p : X} (hp : p ∈ s) (hy' : Tendsto (fun n => y (m n)) L (𝓝 p)) :
    Tendsto (fun n => y (m n + 1)) L (𝓝 (F p)) := by
  refine ((h.conv p hp).comp (hm.prodMk hy')).congr' ?_
  exact hm.eventually hy.next

theorem limit_orbit (h : LateSteps s F step) (hy : Trajectory s step y)
    (L : Ultrafilter ℕ) (m : ℕ → ℕ) (hm : Tendsto m L atTop) :
    ∃ z : ℤ → X, (∀ i, z i ∈ s) ∧ (∀ i, F (z i) = z (i + 1)) ∧
      (∀ i, MapClusterPt (z i) atTop y) ∧
      (∀ i : ℤ, Tendsto (fun n => y (m n + i).toNat) L (𝓝 (z i))) := by
  let shift (i : ℤ) (n : ℕ) := (m n + i).toNat
  have hs i : Tendsto (shift i) L atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (k - i).toNat)] with n hn
    dsimp only [shift]
    omega
  choose z hzs hz using fun i => hy.cluster (L.map (shift i)) (hs i)
  have hzlim i : Tendsto (fun n => y (shift i n)) L (𝓝 (z i)) :=
    tendsto_map'_iff.1 (hz i)
  refine ⟨z, hzs, fun i => ?_, fun i => ?_, hzlim⟩
  · refine tendsto_nhds_unique (next_limit h hy (hs i) (hzs i) (hzlim i))
      ((hzlim (i + 1)).congr' ?_)
    filter_upwards [hm.eventually (eventually_ge_atTop (-i).toNat)] with n hn
    exact congrArg y (by dsimp only [shift]; omega)
  · exact mapClusterPt_iff_ultrafilter.2 ⟨L.map (shift i), hs i, hz i⟩

theorem fixed_cluster (ht : Trapping s F) (h : LateSteps s F step)
    (hy : Trajectory s step y) :
    ∃ p ∈ s, F p = p ∧ MapClusterPt p atTop y := by
  obtain ⟨z, hz, hzstep, hzcl, _⟩ :=
    limit_orbit h hy (Ultrafilter.of atTop) id (tendsto_id'.2 (Ultrafilter.of_le _))
  obtain ⟨_, dag⟩ := ht.dag
  rcases dag z hz hzstep with eq | ⟨p, hp, _, _, hfp, _, hzp, _⟩
  · exact ⟨_, hz 0, (hzstep 0).trans (eq _), hzcl 0⟩
  · exact ⟨p, hp, hfp, isClosed_setOfPred_clusterPt.mem_of_tendsto hzp (.of_forall hzcl)⟩

/-- If a cluster fixed point is not a limit, extract about exits after long visits. -/
theorem exit_orbit (h : LateSteps s F step) (hy : Trajectory s step y)
    {p : X} (hp : p ∈ s) (hfp : F p = p) (hcl : MapClusterPt p atTop y)
    {U : Set X} (hu : IsOpen U) (hpU : p ∈ U) (hex : ∃ᶠ n in atTop, y n ∉ U) :
    ∃ z : ℤ → X, (∀ i, z i ∈ s) ∧ (∀ i, F (z i) = z (i + 1)) ∧
      (∀ i, MapClusterPt (z i) atTop y) ∧ z 0 ∉ U ∧ (∀ i < 0, z i ∈ closure U) := by
  classical
  obtain ⟨L, hL, hLp⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have later (a : ℕ → ℕ) : Tendsto (fun n => n + a n) L atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (a n)) (tendsto_id'.2 hL)
  have stays (k : ℕ) : Tendsto (fun n => y (n + k)) L (𝓝 p) := by
    induction k with
    | zero => exact hLp
    | succ k ih =>
      rw [← hfp]
      exact next_limit h hy (later fun _ => k) hp ih
  have hasExit n : ∃ k, y (n + k) ∉ U := by
    obtain ⟨m, hm, hx⟩ := frequently_atTop.1 hex n
    exact ⟨m - n, by rwa [Nat.add_sub_of_le hm]⟩
  let lag n := Nat.find (hasExit n)
  have outside n : y (n + lag n) ∉ U := Nat.find_spec (hasExit n)
  have long (k : ℕ) : ∀ᶠ n in (L : Filter ℕ), k ≤ lag n := by
    induction k with
    | zero => exact .of_forall fun _ => Nat.zero_le _
    | succ k ih =>
      filter_upwards [ih, (stays k) (hu.mem_nhds hpU)] with n hn hstay
      exact lt_of_le_of_ne hn (by rintro rfl; exact outside n hstay)
  obtain ⟨z, hz, hzstep, hzcl, hzlim⟩ := limit_orbit h hy L _ (later lag)
  refine ⟨z, hz, hzstep, hzcl, ?_, fun i hi => ?_⟩
  · apply hu.isClosed_compl.mem_of_tendsto (hzlim 0)
    exact .of_forall fun n => by
      simpa only [add_zero, Int.toNat_natCast, mem_compl_iff] using outside n
  · apply isClosed_closure.mem_of_tendsto (hzlim i)
    filter_upwards [long (-i).toNat] with n hn
    rw [show (↑(n + lag n) + i).toNat = n + (lag n + i).toNat by omega]
    apply subset_closure
    exact not_not.1 (Nat.find_min (hasExit n) (show (lag n + i).toNat < lag n by omega))

/-- A trajectory converges to one of the fixed points. -/
theorem converges (ht : Trapping s F) (h : LateSteps s F step) (hy : Trajectory s step y) :
    ∃ p ∈ s, F p = p ∧ Tendsto y atTop (𝓝 p) := by
  obtain ⟨rank, dag⟩ := ht.dag
  let fixed := {p ∈ s | F p = p}
  let S := {p ∈ s | F p = p ∧ MapClusterPt p atTop y}
  have fin : S.Finite := ht.finite.subset fun _ hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨p, ⟨hp, hfp, hcl⟩, hmax⟩ :=
    fin.exists_maximalFor rank S (fixed_cluster ht h hy)
  refine ⟨p, hp, hfp, fun V hV => ?_⟩
  have iso : (fixed \ {p})ᶜ ∈ 𝓝 p :=
    ht.finite.sdiff.isClosed.isOpen_compl.mem_nhds fun hx => hx.2 rfl
  obtain ⟨U, hpU, hU, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV iso)
  have unique (x) (hxf : x ∈ fixed) (hxu : x ∈ closure (interior U)) : x = p := by
    have : x ∈ U := closure_minimal interior_subset hU hxu
    exact of_not_not fun ne => (sub this).2 ⟨hxf, ne⟩
  suffices ev : ∀ᶠ n in atTop, y n ∈ interior U from ev.mono fun _ hx =>
    (sub (interior_subset hx)).1
  by_contra he
  obtain ⟨z, hz, hzstep, hzcl, hz0, hzneg⟩ := exit_orbit h hy hp hfp hcl isOpen_interior
    (mem_interior_iff_mem_nhds.2 hpU) (not_eventually.1 he)
  rcases dag z hz hzstep with eq | ⟨x, hx, q, hq, hfx, hfq, hzx, hzq, hlt⟩
  · have zp : z 0 = p := unique _ ⟨hz 0, (hzstep 0).trans (eq _)⟩
      ((eq (-1)) ▸ hzneg (-1) (by decide))
    exact hz0 (zp.symm ▸ mem_interior_iff_mem_nhds.2 hpU)
  · have xp : x = p := unique _ ⟨hx, hfx⟩ <| isClosed_closure.mem_of_tendsto hzx
      ((eventually_lt_atBot 0).mono hzneg)
    have qc : MapClusterPt q atTop y :=
      isClosed_setOfPred_clusterPt.mem_of_tendsto hzq (.of_forall hzcl)
    rw [xp] at hlt
    exact hlt.not_ge (hmax ⟨hq, hfq, qc⟩ hlt.le)

/-! ## Few trajectories -/

open MeasureTheory
open scoped Pointwise ENNReal

theorem expanding_near (ht : Trapping s F) (h : LateSteps s F step)
    {p : X} (hp : p ∈ s) (hfp : F p = p) :
    ∃ C : Set X, IsOpen C ∧ 0 ∉ C ∧ 0 ∈ closure C ∧ ∃ U ∈ 𝓝 p, ∃ N, ∀ n ≥ N,
      ∀ x ∈ U, ∀ y ∈ U, x - y ∈ C →
        step n x - step n y ∈ C ∧ ‖x - y‖ ≤ ‖step n x - step n y‖ := by
  obtain ⟨C, hc, h0, hcl, ε, he, expand⟩ := ht.expanding p hp hfp
  obtain ⟨t, ht', u, hu, hu'⟩ := mem_prod_iff.1 (inter_mem (h.deriv p hp)
    (h.conv_deriv p hp (Metric.closedBall_mem_nhds _ he)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht'
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨C, hc, h0, hcl, _, Metric.ball_mem_nhds p hr, N, fun n hn x hx y hy hdiff => ?_⟩
  have ok z (hz : z ∈ Metric.ball p r) := @hu' (n, z) ⟨hN n hn, hru hz⟩
  obtain ⟨hc', hle⟩ := expand _ hdiff _ <|
    (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le' (f := step n)
      (fun z hz => (ok z hz).1) (fun z hz => by rw [← dist_eq_norm]; exact (ok z hz).2) hy hx
  exact ⟨hc', le_trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two) hle⟩

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [μ.IsAddHaarMeasure]

theorem null_of_sub_notMem {C T : Set X} (hc : IsOpen C) (hcl : 0 ∈ closure C)
    (h : ∀ x ∈ T, ∀ y ∈ T, x - y ∉ C) : μ T = 0 := by
  by_contra hne
  have pos : 0 < μ (closure T) :=
    (pos_iff_ne_zero.mpr hne).trans_le (measure_mono subset_closure)
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hc'⟩ := mem_closure_iff_nhds.1 hcl _
    (μ.sub_mem_nhds_zero_of_addHaar_pos _ isClosed_closure.measurableSet pos)
  have sub : closure T ×ˢ closure T ⊆ (fun p : X × X => p.1 - p.2) ⁻¹' Cᶜ := by
    rw [← closure_prod_eq]
    exact closure_minimal (fun p hp => h _ hp.1 _ hp.2)
      (hc.isClosed_compl.preimage (continuous_fst.sub continuous_snd))
  exact @sub (x, y) ⟨hx, hy⟩ hc'

def stable (step : ℕ → X → X) (p : X) (U : Set X) (n : ℕ) : Set X :=
  {x | ∃ y, x = y n ∧ Tendsto y atTop (𝓝 p) ∧
    ∀ m ≥ n, y m ∈ U ∧ step m (y m) = y (m + 1)}

theorem stable_null (ht : Trapping s F) (h : LateSteps s F step)
    {p : X} (hp : p ∈ s) (hfp : F p = p) :
    ∃ U ∈ 𝓝 p, ∃ N, ∀ n ≥ N, μ (stable step p U n) = 0 := by
  obtain ⟨C, hc, h0, hcl, U, hu, N, hN⟩ := expanding_near ht h hp hfp
  refine ⟨U, hu, N, fun n hn => null_of_sub_notMem μ hc hcl ?_⟩
  rintro _ ⟨x, rfl, hx, hx'⟩ _ ⟨y, rfl, hy, hy'⟩ hd
  have bi (m : ℕ) (hm : n ≤ m) : x m - y m ∈ C ∧ ‖x n - y n‖ ≤ ‖x m - y m‖ := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hd, le_rfl⟩
    | succ m hm ih =>
      rw [← (hx' m hm).2, ← (hy' m hm).2]
      obtain ⟨hc', hle⟩ := hN m (hn.trans hm) _ (hx' m hm).1 _ (hy' m hm).1 ih.1
      exact ⟨hc', ih.2.trans hle⟩
  have le : ‖x n - y n‖ ≤ ‖p - p‖ :=
    ge_of_tendsto (hx.sub hy).norm ((eventually_ge_atTop n).mono fun m hm => (bi m hm).2)
  rw [sub_self, norm_zero, norm_le_zero_iff] at le
  exact h0 (le ▸ hd)

theorem ae_not_restore_limit (ht : Trapping s F) (h : LateSteps s F step)
    (restore : ℕ → X → X) (p : X) (hp : p ∈ {x ∈ s | F x = x}) :
    ∀ᵐ z ∂μ, ∀ y, Trajectory s step y → Tendsto y atTop (𝓝 p) →
      ¬ (∀ᶠ n in atTop, restore n (y n) = z ∧ DifferentiableAt ℝ (restore n) (y n)) := by
  obtain ⟨U, hu, N, hN⟩ := stable_null μ ht h hp.1 hp.2
  let T n := {x ∈ stable step p U n | DifferentiableAt ℝ (restore n) x}
  have ae : ∀ᵐ z ∂μ, ∀ n, N ≤ n → z ∉ restore n '' T n := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun hn => compl_mem_ae_iff.2 ?_
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · exact fun _ hx => hx.2.differentiableWithinAt
    · exact measure_mono_null (fun _ hx => hx.1) (hN n hn)
  filter_upwards [ae] with z hz y hy hp' hr
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hp'.eventually (eventually_mem_set.2 hu)).and hy.next)
  obtain ⟨n, hn, hn', hr0, hd⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop M).and hr)).exists
  exact hz n hn ⟨_, ⟨⟨y, rfl, hp', fun m hm => hM m (hn'.trans hm)⟩, hd⟩, hr0⟩

/-- For a.e. launch, no trajectory can arise if the launch can be
restored smoothly from the late states. -/
theorem ae_not_restore (ht : Trapping s F) (h : LateSteps s F step)
    (restore : ℕ → X → X) :
    ∀ᵐ z ∂μ, ∀ y, Trajectory s step y →
      ¬ (∀ᶠ n in atTop, restore n (y n) = z ∧ DifferentiableAt ℝ (restore n) (y n)) := by
  filter_upwards [(ae_ball_iff ht.finite.countable).2 (ae_not_restore_limit μ ht h restore)]
    with z hz y hy
  obtain ⟨p, hp, hfp, hy'⟩ := converges ht h hy
  exact hz p ⟨hp, hfp⟩ y hy hy'

/-! ## A lower bound for the reverse Jacobian -/

/-- A.e. launch can eventually be restored from a fixed compact
only at points where the Jacobian isn't too small. -/
theorem ae_le_det_restore (restore : ℕ → X → X) {K : Set X} (hK : IsCompact K)
    {L : ℕ → ℝ} (hnn : ∀ n, 0 ≤ L n) (hs : Summable L) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, ∀ x ∈ K, restore n x = z → DifferentiableAt ℝ (restore n) x →
      L n ≤ |(fderiv ℝ (restore n) x).det| := by
  let bad n := K ∩ ({x | DifferentiableAt ℝ (restore n) x} ∩
    {x | |(fderiv ℝ (restore n) x).det| < L n})
  have bd n : μ (restore n '' bad n) ≤ ENNReal.ofReal (L n) * μ K := by
    have hm : MeasurableSet (bad n) := hK.measurableSet.inter <|
      (measurableSet_of_differentiableAt _ _).inter (measurableSet_lt
        (ContinuousLinearMap.continuous_det.abs.measurable.comp (measurable_fderiv _ _))
        measurable_const)
    calc μ (restore n '' bad n)
      _ ≤ ∫⁻ x in bad n, ENNReal.ofReal |(fderiv ℝ (restore n) x).det| ∂μ :=
          addHaar_image_le_lintegral_abs_det_fderiv μ hm
            (fun _ hx => hx.2.1.hasFDerivAt.hasFDerivWithinAt)
      _ ≤ ∫⁻ _ in bad n, ENNReal.ofReal (L n) ∂μ :=
          setLIntegral_mono' hm (fun _ hx => ENNReal.ofReal_le_ofReal hx.2.2.le)
      _ ≤ _ := by rw [← setLIntegral_const]; exact lintegral_mono_set inter_subset_left
  have fin : ∑' n, μ (restore n '' bad n) < ∞ := by
    refine (ENNReal.tsum_le_tsum bd).trans_lt ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hnn hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  filter_upwards [ae_eventually_notMem fin.ne] with z hz
  filter_upwards [hz] with n hn x hx hr hd
  exact le_of_not_gt fun hlt => hn ⟨x, ⟨hx, hd, hlt⟩, hr⟩

end Emitter.Avoid
end

section
namespace Slope
open VacuumCollapse.Extensions SmoothBranching.Extensions

/-! ### Divergence of the ray field -/

open Coord

variable {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z}

-- Connection matrix along a ray

def Γ (g : V 4 → Mat 4 4) (t : ℝ) (z : Z) : Mat 4 4 :=
  Matrix.of fun i j => christApply g (pos t z) (vec z) (Pi.single j 1) i

lemma q_trace :
    q g t z = Γ g t z 0 0 + ∑ i : Fin 3, Γ g t z 0 i.succ * z.2 i := by
  calc
    _ = ∑ j, Γ g t z 0 j * vec z j := by
      simp only [q, gamma, Γ, Matrix.of_apply, christApply]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by rw [Fin.sum_univ_succ]; simp [vec, tx]

lemma metric_transport [CurvatureAPI] (h : IsMetricAt 1 g (pos t z)) :
    fderiv ℝ g (pos t z) (vec z) = (Γ g t z)ᵀ * g (pos t z) + g (pos t z) * Γ g t z := by
  ext i j
  simpa [bil, Γ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
    h.bil_fderiv (vec z) (Pi.single i 1) (Pi.single j 1)

lemma linearTrace (A : Z →ₗ[ℝ] Z) :
    LinearMap.trace ℝ Z A =
      (∑ i, (A (Pi.single i 1, 0)).1 i) + ∑ i, (A (0, Pi.single i 1)).2 i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ ((Pi.basisFun ℝ _).prod (Pi.basisFun ℝ _))]
  simp [Matrix.trace, Fintype.sum_sum_type, LinearMap.toMatrix_apply,
    Module.Basis.prod_apply]

variable {A : Z →L[ℝ] Z}

lemma rhs_fst (hA : HasFDerivAt (fun y => rhs g (t, y)) A z) (v : V 3) :
    (A (v, 0)).1 = 0 := by
  have h := hA.fst.unique (hasFDerivAt_id (𝕜 := ℝ) z).snd
  exact DFunLike.congr_fun h (v, 0)

lemma gamma_deriv [CurvatureAPI] (h : IsMetricAt 1 g (pos t z))
    (j : Fin 4) {v : ℝ → V 4} (hv : HasDerivAt v (Pi.single j 1) 0)
    (hv0 : v 0 = vec z) (i : Fin 4) :
    HasDerivAt (fun r => christApply g (pos t z) (v r) (v r) i) (2 * Γ g t z i j) 0 := by
  rw [Γ, Matrix.of_apply, two_mul]
  nth_rw 1 [h.christApply_symm (vec z) (Pi.single j 1)]
  simp only [christApply, ← Finset.sum_add_distrib, ← hv0]
  exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
    ((hasDerivAt_pi.mp hv k).const_mul _).fun_mul (hasDerivAt_pi.mp hv l)

lemma rhs_snd [CurvatureAPI] (h : IsMetricAt 1 g (pos t z))
    (hA : HasFDerivAt (fun y => rhs g (t, y)) A z) (i : Fin 3) :
    (A (0, Pi.single i 1)).2 i =
      -(2 * Γ g t z i.succ i.succ) + (2 * Γ g t z 0 i.succ * z.2 i + q g t z) := by
  let v := fun r : ℝ => z.2 + r • (Pi.single i 1 : V 3)
  have hv : HasDerivAt v (Pi.single i 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : V 3)).const_add z.2
  have hv0 : v 0 = z.2 := by simp [v]
  have hΓ := gamma_deriv h i.succ
    (by simpa only [tx_single_succ] using (hasDerivAt_const _ (1 : ℝ)).tx hv)
    (by simp only [vec, hv0])
  have hA' : HasFDerivAt (fun y => rhs g (t, y)) A (z.1, v 0) := by rw [hv0]; exact hA
  have hs := hA'.snd.comp_hasDerivAt 0 ((hasDerivAt_const _ z.1).prodMk hv)
  apply (hasDerivAt_pi.mp hs i).unique
  have hd := (hΓ i.succ).neg.add ((hΓ 0).mul (hasDerivAt_pi.mp hv i))
  simp only [hv0, Pi.single_eq_same, mul_one] at hd
  exact hd

variable [CurvatureAPI] [API]

lemma divergence (h : IsMetricAt 2 g (pos t z)) :
    LinearMap.trace ℝ Z (fderiv ℝ (fun y => rhs g (t, y)) z) =
      -2 * (Γ g t z).trace + 5 * q g t z := by
  have hd := ((contDiffAt_rhs (k := 1) h).differentiableAt one_ne_zero).comp z
    ((differentiableAt_const t).prodMk differentiableAt_id)
  change DifferentiableAt ℝ (fun y => rhs g (t, y)) z at hd
  have hA := hd.hasFDerivAt
  rw [Matrix.trace, Fin.sum_univ_succ, linearTrace]
  simp only [ContinuousLinearMap.coe_coe, rhs_fst hA, rhs_snd (h.of_le (by decide)) hA,
    Pi.zero_apply, Finset.sum_const_zero, Matrix.diag_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [q_trace]
  ring

/-! ### Phase volume -/

lemma deriv_JD {S : Set ℝ} (h : Lives g s z t) :
    HasDerivWithinAt (fun u => (Dflow g s z u).det * (g (pos u (flow g s z u))).det)
      ((Dflow g s z t).det * (g (pos t (flow g s z t))).det * 5 * q g t (flow g s z t)) S t := by
  have hJ := h.deriv_Dflow.hasDerivWithinAt (s := S) |>.det_of_comp
  rw [divergence h.finish] at hJ
  have hg : IsMetricAt 1 _ _ := h.finish.of_le (by decide)
  have hD := (hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h.deriv_pos
  rw [metric_transport hg] at hD
  have hD' := hD.hasDerivWithinAt (s := S) |>.det_of_mul_add_mul
  rw [Matrix.trace_transpose] at hD'
  apply (hJ.mul hD').congr_deriv
  simp only [Function.comp_apply]
  ring

-- Integrated identity (squared to remove half powers).

lemma phase (h : Lives g s z t)
    (hb : ∀ u ∈ uIcc s t, 0 < b g u (flow g s z u)) :
    (Dflow g s z t).det ^ 2 * (g (pos t (flow g s z t))).det ^ 2 * b g s z ^ 5 =
      (g (pos s z)).det ^ 2 * b g t (flow g s z t) ^ 5 := by
  let JD u := (Dflow g s z u).det * (g (pos u (flow g s z u))).det
  let B u := b g u (flow g s z u)
  let f u := JD u ^ 2 / B u ^ 5
  have hf (u) (hu : u ∈ uIcc s t) : HasDerivWithinAt f 0 (uIcc s t) u := by
    let Q := q g u (flow g s z u)
    have hjd : HasDerivWithinAt JD (JD u * 5 * Q) (uIcc s t) u := deriv_JD (h.sub hu)
    have hd : HasDerivWithinAt B (2 * Q * B u) (uIcc s t) u := (h.sub hu).deriv_b.hasDerivWithinAt
    apply ((hjd.fun_pow 2).div (hd.fun_pow 5) (pow_ne_zero _ (hb u hu).ne')).congr_deriv
    ring
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ => le_of_eq (norm_zero)) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
  have he' := (div_eq_div_iff (pow_ne_zero _ (hb t right_mem_uIcc).ne')
    (pow_ne_zero _ (hb s left_mem_uIcc).ne')).mp he
  have e : (ContinuousLinearMap.id ℝ Z).det = 1 := LinearMap.det_id
  simpa [e, JD, B, mul_pow, flow_self, Dflow_self] using he'

end Slope
end

section
namespace Emitter

open Slope Avoid

-- Algebra of the reverse phase identity in window units.

lemma phase_bound {J D B d b L C : ℝ} (hl : 0 < L) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hJ : L ≤ |J|) (hd : |d| ≤ C)
    (eqn : J ^ 2 * D ^ 2 * (L ^ 2 * b) ^ 5 = (L ^ 8 * d) ^ 2 * B ^ 5) :
    D ^ 2 * b ^ 5 ≤ L ^ 4 * C ^ 2 * B ^ 5 := by
  have hj := sq_le_sq' (le_trans (neg_nonpos.mpr (abs_nonneg J)) hl.le) hJ
  rw [sq_abs] at hj
  have hdc := sq_le_sq.mpr (hd.trans (le_abs_self C))
  apply le_of_mul_le_mul_left _ (pow_pos hl 12)
  calc
    _ = L ^ 2 * D ^ 2 * (L ^ 2 * b) ^ 5 := by ring
    _ ≤ J ^ 2 * D ^ 2 * (L ^ 2 * b) ^ 5 := by gcongr
    _ = L ^ 12 * (L ^ 4 * d ^ 2 * B ^ 5) := by rw [eqn]; ring
    _ ≤ _ := by gcongr 3

variable {p : Profile} {s : Station p} {g : MatField} (h : Good p s g)

include h in
lemma det_window (n : ℕ) (y : Z) :
    (g (pos (p.a n) y)).det = s.L n ^ 8 * (s.window g n (pos 0 y)).det := by
  have he : g (pos (p.a n) y) = (s.L n ^ 2) • s.window g n (pos 0 y) := by
    rw [Station.window, Coord.window, smul_inv_smul₀ (pow_ne_zero _ (h.scale n).ne')]
    rw [pos, pos, ← tx_add, zero_add, add_zero]
  rw [he, Matrix.det_smul, Fintype.card_fin, ← pow_mul]

variable [Slope.API]

def testSet (s : Station p) : Set Z :=
  {y | Stays s.g 0 y p.P p.D ∧ b s.g 0 y = 0}

include h in
lemma lateSteps : LateSteps (testSet s) s.step (p.step g) where
  conv _ hx := (h.tends_step hx.1).tendsto
  deriv _ hx := ((h.tends_step hx.1).eventually_contDiffAt le_rfl (by decide)).mono
    fun _ hi => hi.differentiableAt one_ne_zero
  conv_deriv _ hx := ((h.tends_step hx.1).fderiv_right (m := 0) le_rfl).tendsto

variable [CompactAPI]
include h

lemma cluster {D B C : ℝ} (hD : D ≠ 0) {K : Set Z} (hK : IsCompact K) {y : ℕ → Z}
    (hy : ∀ᶠ n in atTop, y n ∈ K ∧ Stays (s.window g n) 0 (y n) p.P p.D ∧
      0 ≤ b (s.window g n) 0 (y n) ∧
      D ^ 2 * b (s.window g n) 0 (y n) ^ 5 ≤ s.L n ^ 4 * C ^ 2 * B ^ 5)
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ x ∈ testSet s, Tendsto y l (𝓝 x) := by
  replace hy := hy.filter_mono hl
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hK (l.map y)
    (hy.mono fun _ hi => hi.1)
  change Tendsto y l (𝓝 x) at hx
  have hs := stays_of_tendsto h.compact
    (fun _ hu _ hx => (h.conv _ hu _ hx).filter_mono hl) h.temporal hx
    (hy.mono fun _ hi => ⟨hi.2.1, hi.2.2.1⟩)
  have hb := (tendsCAt_b (z := x)
    ((h.conv _ left_mem_uIcc _ hs.start).filter_mono hl)).tendsto_apply
    (tendsto_const_nhds.prodMk_nhds hx)
  have hL := (h.ratio_L.tendsto_zero h.ρ_lt).mono_left hl
  have hi := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hb.pow 5))
    (((hL.pow 4).mul tendsto_const_nhds).mul tendsto_const_nhds) (hy.mono fun _ hi => hi.2.2.2)
  rw [zero_pow (by decide), zero_mul, zero_mul] at hi
  have hb0 := ge_of_tendsto hb (hy.mono fun _ hi => hi.2.2.1)
  refine ⟨x, ⟨hs, le_antisymm (le_of_not_gt fun hp => hi.not_gt ?_) hb0⟩, hx⟩
  exact mul_pos (sq_pos_of_ne_zero hD) (pow_pos hp _)

/-- Along a null trajectory staying in the disk we get convergence at the seams
to one of the fixed points. Used for Ih3. -/
public theorem Good.converges_null {y : ℕ → Z}
    (next : ∀ᶠ n in atTop, p.step g n (y n) = y (n + 1))
    (stays : ∀ᶠ n in atTop,
      Stays (s.window g n) 0 (y n) p.P p.D ∧ b (s.window g n) 0 (y n) = 0) :
    ∃ z, Stays s.g 0 z p.P p.D ∧ b s.g 0 z = 0 ∧ s.step z = z ∧ Tendsto y atTop (𝓝 z) := by
  have tr : Trajectory (testSet s) (p.step g) y := by
    obtain ⟨C, -, bound⟩ := CompactAPI.bound h.compact h.conv h.temporal
    refine ⟨next, cluster h (C := 0) (B := 0) one_ne_zero (isCompact_closedBall 0 C) ?_⟩
    filter_upwards [stays, bound] with n hs bd
    refine ⟨?_, hs.1, hs.2.ge, by simp [hs.2]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (bd 0 left_mem_uIcc _ hs.1.start hs.2.ge).1
  obtain ⟨z, ⟨hs, hb⟩, hf, t⟩ := Avoid.converges h.trap (lateSteps h) tr
  exact ⟨z, hs, hb, hf, t⟩

variable [AffAPI] [CurvatureAPI]

/-- Ih1.4: Timelike launches staying in the chamber have measure zero,
in position/slope phase measure at any time slice. -/
public theorem Good.measure_zero_bad (t : ℝ) :
    volume {z : Z | 0 < b g t z ∧ ∀ u > t, Stays g t z u p.D} = 0 := by
  obtain ⟨C, _, bound⟩ := CompactAPI.bound h.compact h.conv h.temporal
  have hK := isCompact_closedBall (0 : Z) C
  let restore n y := flow g (p.a n) y t
  have : (volume : Measure Z).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  apply compl_mem_ae_iff.mp
  filter_upwards [ae_not_restore volume h.trap (lateSteps h) restore,
    ae_le_det_restore volume restore hK (fun n => (h.scale n).le) (h.ratio_L.summable h.ρ_lt)]
    with z avoid jac
  rintro ⟨hb, stay⟩
  have ev := h.a_tendsto.eventually (eventually_gt_atTop t)
  have late := ev.mono fun n hn => stay (p.a n) hn
  have both := late.and ((tendsto_add_atTop_nat 1).eventually late)
  let y n := flow g t z (p.a n)
  apply avoid y _ (late.mono fun n hs =>
    ⟨hs.lives.flow_back, hs.lives.symm.hasFDerivAt.differentiableAt⟩)
  refine ⟨both.mono fun _ hs => hs.1.lives.flow_flow hs.2.lives, ?_⟩
  have hD := (stay _ (lt_add_one t)).lives.start.det_ne
  apply cluster h (C := C) (B := b g t z) hD hK
  filter_upwards [both, bound, jac] with n hs bd jac
  have back := hs.1.lives.symm
  have restore_eq := hs.1.lives.flow_back
  have sw := (h.stays_window n (y n)).mpr
    (hs.1.symm.trans (by rw [restore_eq]; exact hs.2))
  have bn : 0 < b g (p.a n) (y n) := by
    dsimp [y]
    rw [hs.1.lives.b_flow]
    exact mul_pos hb (pow_pos (Slope.theta_pos _ _ _ _) _)
  have bw := (h.nonneg_b_window n _).mpr bn.le
  obtain ⟨hy, _, hd⟩ := bd 0 left_mem_uIcc _ sw.start bw
  have hy' : y n ∈ Metric.closedBall 0 C := by rwa [Metric.mem_closedBall, dist_zero_right]
  refine ⟨hy', sw, bw, ?_⟩
  have hJ := jac _ hy' restore_eq back.hasFDerivAt.differentiableAt
  have eqn := Slope.phase back fun u hu => by
    rw [(back.sub hu).b_flow]
    exact mul_pos bn (pow_pos (Slope.theta_pos _ _ _ _) _)
  rw [restore_eq, h.b_window, det_window h] at eqn
  exact phase_bound (h.scale n) bw hb.le hJ hd eqn

end Emitter
end

namespace Emitter

open Slope

public theorem makeAvoidAPI [Slope.API] [CompactAPI] [AffAPI] [CurvatureAPI] :
    AvoidAPI where
  measure_zero_bad h := h.measure_zero_bad

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.makeAvoidAPI

end Emitter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
