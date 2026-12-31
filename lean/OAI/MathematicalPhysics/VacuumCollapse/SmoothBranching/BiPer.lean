module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryBiPer
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Periodic mask

Cutoffs in both space and time for localizing residuals of the expansion equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BiPer

set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Function ContinuousLinearMap Set Filter PDE
open scoped Topology ContDiff Convolution

/-- Mollify the characteristic function of a periodic set. -/
private lemma smoothIndicator {P r : ℝ} (hr : 0 < r)
    (s : Set (V 4)) (hp : BiPer P (fun x => x ∈ s)) (hs : MeasurableSet s) :
    ∃ f : V 4 → ℝ, BiPer P f ∧ ContDiff ℝ ∞ f ∧
      (∀ x, ball x r ⊆ s → f x = 1) ∧
      (∀ x, ball x r ⊆ sᶜ → f x = 0) := by
  classical
  let g : V 4 → ℝ := s.indicator (fun _ => 1)
  let φ : ContDiffBump (0 : V 4) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : V 4 → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] g
  have pg (x : V 4) (k : ℤ) (n) : g (x + k • tx P 0 + latt4 n) = g x := by
    simp only [g, indicator, hp.shift x k n]
  have pf : BiPer P f := by
    refine mk' fun x k n => ?_
    unfold f
    rw [convolution_def, convolution_def]
    congr 1
    funext y
    rw [add_sub_right_comm, add_sub_right_comm, pg]
  have cf : ContDiff ℝ ∞ f := by
    have hg : LocallyIntegrable g volume :=
      continuous_const.locallyIntegrable.indicator hs
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hg
  have hf (x : V 4) (v) (h : ∀ y ∈ ball x r, g y = v) : f x = v := by
    have hx := h x (mem_ball_self hr)
    exact (ContDiffBump.normed_convolution_eq_right (fun y hy => (h y hy).trans hx.symm)).trans hx
  refine ⟨f, pf, cf, fun x hx => hf _ _ fun y hy => ?_, fun x hx => hf _ _ fun y hy => ?_⟩
  · exact indicator_of_mem (hx hy) _
  · exact indicator_of_notMem (hx hy) _

variable {P : ℝ}

private lemma copies (s : Set (V 4)) (hp : Periodic (fun x => x ∈ s) (tx P 0)) :
    BiPer P (fun x => x ∈ copies4 s) := by
  constructor
  · intro x
    apply propext
    exact exists_congr fun n => by
      rw [add_right_comm]
      exact Iff.of_eq (hp _)
  · exact PerOn.mk fun x _ n => propext (isPeriodicSet4_copies4 _ _ _)

private lemma thickening_bi (s : Set (V 4)) (hp : BiPer P (fun x => x ∈ s)) (r : ℝ) :
    BiPer P (fun x => x ∈ thickening r s) := by
  refine mk' fun x k n => propext ?_
  rw [mem_thickening_iff, mem_thickening_iff]
  constructor
  · rintro ⟨y, hy, d⟩
    let z := y - latt4 n - k • tx P 0
    have e : z + k • tx P 0 + latt4 n = y := by
      simp only [z, sub_add_cancel]
    rw [← e] at hy d
    rw [dist_add_right, dist_add_right] at d
    exact ⟨z, (hp.shift z k n).mp hy, d⟩
  · rintro ⟨y, hy, d⟩
    exact ⟨_, (hp.shift y k n).mpr hy, by rwa [dist_add_right, dist_add_right]⟩

/-- Only the central copy contributes to the thickening in the fundamental cell. -/
private lemma trim {c w : ℝ} (hw : w < 1 / 2 - c)
    (s : Set (V 4)) (hs : ∀ y ∈ s, ‖sp y‖ ≤ c) (x : V 4) (hx : ‖sp x‖ ≤ 1 / 2)
    (h : x ∈ thickening w (copies4 s)) : x ∈ thickening w s := by
  obtain ⟨y, ⟨n, hy⟩, d⟩ := mem_thickening_iff.mp h
  have h0 : n = 0 := by
    funext i
    have h1 : |sp x i| ≤ 1 / 2 := (norm_le_pi_norm _ _).trans hx
    have h2 : |sp x i - sp y i| < w := (norm_le_pi_norm (x - y) i.succ).trans_lt d
    have h3 : |sp y i + (n i : ℝ)| ≤ c := by
      have := (norm_le_pi_norm _ i).trans (hs _ hy)
      rw [sp_add_latt4] at this
      exact this
    have h4 : |(n i : ℝ)| < 1 := by
      rw [abs_lt] at h2 ⊢
      rw [abs_le] at h1 h3
      constructor <;> linarith only [h1, h2, h3, hw]
    have : |n i| < 1 := by exact_mod_cast h4
    change n i = 0
    rw [abs_lt] at this
    omega
  rw [h0, latt4_zero, add_zero] at hy
  exact mem_thickening_iff.mpr ⟨y, hy, d⟩

/-- A space-time periodic cutoff around a set `K` which is already time-periodic. -/
public theorem mask (K : Set (V 4))
    (per : Periodic (fun x => x ∈ K) (tx P 0))
    (fit : ∃ c < 1 / 2, ∀ x ∈ K, ‖sp x‖ ≤ c) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∃ f : V 4 → ℝ, BiPer P f ∧ ContDiff ℝ ∞ f ∧
        (∀ x ∈ thickening (w / 2) K, f x = 1) ∧
        ∀ x, ‖sp x‖ ≤ 1 / 2 → x ∉ thickening w K → f =ᶠ[𝓝 x] 0 := by
  obtain ⟨c, hc, fit⟩ := fit
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hc)] with w hw
  have w8 := div_pos hw.1 (by norm_num : (0 : ℝ) < 8)
  obtain ⟨f, pf, cf, hf, hf'⟩ := smoothIndicator w8 _
    (thickening_bi _ (copies K per) (3 * w / 4)) isOpen_thickening.measurableSet
  refine ⟨f, pf, cf, fun x hx => hf _ fun y hy => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨z, hz, d⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨z, subset_copies4 K hz, ?_⟩
    rw [mem_ball] at hy
    linarith only [hy, d, w8, dist_triangle y x z]
  · filter_upwards [ball_mem_nhds x w8] with y hy
    refine hf' y fun z hz hz' => hx' (trim hw.2 K fit x hx ?_)
    obtain ⟨a, ha, d⟩ := mem_thickening_iff.mp hz'
    refine mem_thickening_iff.mpr ⟨a, ha, ?_⟩
    rw [mem_ball, dist_comm] at hy hz
    linarith only [hy, hz, d, dist_triangle x y z, dist_triangle x z a]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BiPer
