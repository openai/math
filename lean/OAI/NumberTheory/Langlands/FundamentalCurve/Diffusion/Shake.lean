module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.View
public import OAI.Analysis.Langlands.ConvBasic
import OAI.LieTheory.Langlands.Conv
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.Bump
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lower bound by finite differences

Approximate by convolution, using contraction of spectral energy.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open Analysis.Langlands LieTheory.Langlands

open TimeGroup ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- Symmetries and contraction. -/
structure Mobile (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop where
  inv {f} : Integrable f (kappa G) → E (fun x => f x⁻¹) = E f
  shift {f} : Integrable f (kappa G) → ∀ z, E (fun x => f (x * z)) = E f
  conv {f g} : Integrable f (kappa G) → Integrable g (kappa G) → 0 ≤ g →
    (∫ x, g x ∂kappa G) = 1 → E (mulConv (kappa G) g f) ≤ E f

variable {T : ℝ} {f g : TimeGroup G → ℝ} {E : (TimeGroup G → ℝ) → ℝ≥0∞}

omit [MeasurableSpace G] [BorelSpace G] in
lemma View.compact (v : View T f) : HasCompactSupport f :=
  (compact_window _).of_isClosed_subset (isClosed_tsupport _) v.tsupp

omit [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
lemma View.norm (v : View T f) (x) : ‖f x‖ ≤ T := by
  rw [Real.norm_of_nonneg (v.nn x)]; exact v.le x

lemma View.conv (v : View T f) (hg : Integrable g (kappa G)) (gn : 0 ≤ g)
    (gs : support g ⊆ window G 1) (g1 : (∫ x, g x ∂kappa G) = 1) :
    View (T+1) (mulConv (kappa G) g f) := by

  refine ⟨add_pos v.pos one_pos, mulConv_nonneg _ gn v.nn, fun x => ?_, ?_⟩
  · have h := norm_mulConv_le_right hg v.norm x
    simp only [Real.norm_of_nonneg (gn _), g1, one_mul] at h
    exact (le_abs_self _).trans (h.trans (by linarith))
  · refine (support_mulConv _ _ _).trans ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change |x.1.toAdd + y.1.toAdd| ≤ T+1
    rw [add_comm T]
    exact (abs_add_le ..).trans (add_le_add (gs hx) (v.inside hy))


lemma shake (hm : Mobile E) (v : View T f) (hf : Continuous f) :
    ∃ u : ℕ → TimeGroup G → ℝ, (∀ n, View (T+1) (u n)) ∧
    (∀ n, IsGroupTest (u n)) ∧ (∀ n, E (u n) ≤ E f) ∧
    (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) := by
  rcases (𝓝 (1 : TimeGroup G)).exists_antitone_basis with ⟨s,hs⟩
  have hw : window G 1 ∈ 𝓝 1 := by
    have h : Continuous (fun x : TimeGroup G => |x.1.toAdd|) := by fun_prop
    exact h.continuousAt (Iic_mem_nhds (by simp))
  choose k hkc hks hk hk0 hk1 using fun n =>
    exists_smooth_nonneg_integral_one (kappa G) (inter_mem (hs.mem n) hw)
  have hi (n) : Integrable (k n) (kappa G) :=
    (hkc n).continuous.integrable_of_hasCompactSupport (hks n)
  have hv (n) := v.conv (hi n) (hk0 n) (fun _ hx => (hk n (subset_closure hx)).2) (hk1 n)
  refine ⟨_, hv, fun n => ⟨(hkc n).mulConv_left (hks n) hf.locallyIntegrable, (hv n).compact⟩,
    fun n => hm.conv (hf.integrable_of_hasCompactSupport v.compact) (hi n) (hk0 n) (hk1 n),
    fun x => ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl : Tendsto (fun y : TimeGroup G => f (y⁻¹*x)) (𝓝 1) (𝓝 (f x)) := by

    have : Continuous (fun y : TimeGroup G => f (y⁻¹*x)) := by fun_prop
    simpa using this.tendsto 1
  rcases hs.mem_iff.mp (Metric.tendsto_nhds.mp hl (ε/2) (by positivity)) with ⟨m,hm⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hj : Integrable (fun y => k n y * f (y⁻¹*x)) (kappa G) :=
    ((hkc n).continuous.mul (hf.comp (continuous_inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport (hks n).mul_right
  rw [dist_eq_norm_sub, mulConv_apply, show f x = ∫ y, k n y * f x ∂kappa G from by
    rw [integral_mul_const, hk1, one_mul], ← integral_sub hj ((hi n).mul_const _)]
  refine (norm_integral_le_of_norm_le ((hi n).mul_const (ε/2))
    (.of_forall fun y => ?_)).trans_lt ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hk0 n y)]
    by_cases hy : k n y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ (hk0 n y)
    rw [← dist_eq_norm_sub]
    exact le_of_lt (hm (hs.antitone hn (hk n (subset_closure hy)).1))
  · rw [integral_mul_const, hk1, one_mul]; linarith


lemma tendsto_jump (u : ℕ → TimeGroup G → ℝ) (vu : ∀ n, View T (u n))
    (cu : ∀ n, Continuous (u n)) (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (z : TimeGroup G) (hz : z.1 = 1) :
    Tendsto (fun n => jump (u n) z) atTop (𝓝 (jump f z)) := by
  have w := compact_window (G := G) T
  refine tendsto_integral_of_dominated_convergence
    ((window G T).indicator (fun _ => T^2))
    (fun n => (((cu n).comp (continuous_id.mul continuous_const)).sub
      (cu n) |>.pow 2).aestronglyMeasurable)
    ((integrable_indicator_iff w.measurableSet).mpr (integrableOn_const w.measure_lt_top.ne))
    (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => ((hu _).sub (hu _)).pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ window G T
  · rw [indicator_of_mem hx]
    refine sq_le_sq.mpr ((abs_le.mpr ⟨?_, ?_⟩).trans (le_abs_self T))
    · linarith [show 0 ≤ u n (x*z) from (vu n).nn (x*z), (vu n).le x]
    · linarith [(vu n).le (x*z), show 0 ≤ u n x from (vu n).nn x]
  · have hy : x*z ∉ window G T := by simpa [window,hz] using hx
    have h (y) (hy : y ∉ window G T) : u n y = 0 := notMem_support.mp (fun h => hy ((vu n).inside h))
    simp [hx, h x hx, h _ hy]


/-- Difference energy in standard frame. -/
def shakeBill (F : Frame G) (f : TimeGroup G → ℝ) (s : ℝ) :=
  (∑ j, jump f (F.path j s) / s^2) / 2

lemma shake_lower {W : LieWave G} (hm : Mobile E) (he : HasWaveCost E W)
    (v : View T f) (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (shakeBill (frame W) f s - slack G (T+1)) ≤ E f := by
  rcases shake hm v hf with ⟨u,vu,tu,eu,hu⟩
  have h : Tendsto (fun n => shakeBill (frame W) (u n) s) atTop (𝓝 (shakeBill (frame W) f s)) :=
    (tendsto_finsetSum _ fun j _ =>
      (tendsto_jump u vu (fun n => (tu n).smooth.continuous) hu _ rfl).div_const _).div_const _
  refine le_of_tendsto (ENNReal.tendsto_ofReal (h.sub_const _)) (.of_forall fun n => le_trans ?_ (eu n))
  have hb : shakeBill (frame W) (u n) s ≤ grad (frame W) (u n) := by
    unfold shakeBill grad
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    rw [Frame.path_exp, div_le_iff₀ (by positivity : 0 < s^2), mul_comm _ (s^2)]
    exact jump_exp_le _ (tu n) s
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hf := (abs_le.mp (fee he (vu n) (tu n)).2).1
  have hj : 0 ≤ ∫ z in window G (2*(T+1)), jump (u n) z ∂W.Ω :=
    integral_nonneg (jump_nonneg _)
  linarith


/-- Coordinate conversion to standard frame. -/
def pose (i : Axis) (p x : TimeGroup G) : TimeGroup G :=
  match i with
  | .x => x⁻¹
  | .y => x * (1,p.2)

omit [MeasurableSpace G] [BorelSpace G] in
lemma pose_cont (i : Axis) (p : TimeGroup G) : Continuous (pose i p) := by
  cases i
  · exact continuous_inv
  · exact continuous_id.mul continuous_const

lemma pose_int (i : Axis) (p : TimeGroup G) (f : TimeGroup G → ℝ) :
    (∫ x, f (pose i p x) ∂kappa G) = ∫ x, f x ∂kappa G := by
  cases i
  · exact integral_inv_eq_self f _
  · exact integral_mul_right_eq_self f _

omit [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] [IsCompactLie G] in
lemma pose_mul (i : Axis) (p x y : TimeGroup G) :
    pose i p (x*y) = i.move y p (pose i p x) := by
  cases i
  · exact mul_inv_rev ..
  · ext
    · simp [pose, Axis.move]; ring
    · simp [pose, Axis.move, mul_assoc]

omit [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] [IsCompactLie G] in
lemma View.pose' (v : View T f) (i : Axis) (p : TimeGroup G) : View T (f ∘ pose i p) := by

  refine ⟨v.pos, fun x => v.nn (pose i p x), fun x => v.le (pose i p x), fun x hx => ?_⟩
  have h : pose i p x ∈ window G T := v.inside hx
  cases i <;> simpa [pose, window] using h

lemma shakeBill_int (F : Frame G) (v : View T f) (hf : Continuous f) (s : ℝ) :
    shakeBill F f s = ∫ x, (∑ j, (f (x * F.path j s) - f x)^2 / s^2)/2 ∂kappa G := by
  rw [integral_div, integral_finsetSum]
  · simp [integral_div, shakeBill, jump]
  · intro j _
    refine Integrable.div_const ((by fun_prop : Continuous
      (fun x => (f (x * F.path j s) - f x)^2)).integrable_of_hasCompactSupport ?_) _
    rw [show (fun x => (f (x * F.path j s) - f x)^2) =
        (f ∘ Homeomorph.mulRight (F.path j s) - f)^2 from rfl]
    rw [sq]
    exact ((v.compact.comp_homeomorph _).sub v.compact).mul_right

lemma wave_lower {W : LieWave G} (hm : Mobile E) (he : HasWaveCost E W) (c : Profile G) :
    ∃ C : ℝ, ∀ i (s : ℝ), 0 < s → ∀ p (a : Profile G), Continuous a → a ≤ c →
      ENNReal.ofReal ((∫ z, (frame W).step i s p a z ∂kappa G) - C) ≤ E a.signal := by
  rcases signal_view c with ⟨T, v⟩
  refine ⟨slack G (T+1), fun i s hs p a ha hle => ?_⟩
  have vf := v hle
  have hf : Continuous a.signal := by
    rw [funext a.signal_apply]; fun_prop

  have hi : Integrable a.signal (kappa G) := hf.integrable_of_hasCompactSupport vf.compact
  have hE : E (a.signal.toFun ∘ pose i p) = E a.signal := by
    cases i
    · exact hm.inv hi
    · exact hm.shift hi _
  rw [← hE, ← pose_int i p]
  have vb := vf.pose' i p
  have hb := hf.comp (pose_cont i p)
  refine le_trans (le_of_eq ?_) (shake_lower hm he vb hb hs)
  rw [shakeBill_int _ vb hb]
  have proj (j x) : (i.move ((frame W).path j s) p x).1 = x.1 := by
    cases i <;> simp [Axis.move, Frame.path]
  congr 2
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [comp_apply, pose_mul, Profile.signal_apply, proj, ← mul_sub, mul_pow, Frame.step,
    mul_div_assoc, ← Finset.mul_sum, div_pow]
  rw [div_mul_eq_mul_div, ← Real.exp_nat_mul]
  simp [scale, mul_div_assoc, show 2 * ((pose i p x).1.toAdd / 2) = (pose i p x).1.toAdd from by ring]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
