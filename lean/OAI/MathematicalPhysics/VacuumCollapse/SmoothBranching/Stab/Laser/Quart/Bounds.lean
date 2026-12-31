module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Far order

Basic `Decay` calculus for ordinary inner waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {f : V 3 → E} {g : V 3 → F} {a b : ℝ}

/-- Far order at infinity, allowing subpower losses. -/
def Decay (a : ℝ) (f : V 3 → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → f =O[cocompact (V 3)] fun x ↦ rad x ^ (a + ε)

lemma rad_far : Tendsto (rad : V 3 → ℝ) (cocompact _) atTop :=
  tendsto_atTop_mono norm_le_rad tendsto_norm_cocompact_atTop

namespace Decay

lemma mono (hf : Decay a f) (hab : a ≤ b) : Decay b f := by
  intro ε hε
  rw [show b + ε = a + (b - a + ε) by ring]
  exact hf _ (by linarith)

lemma of_big (hg : Decay a g) (h : f =O[cocompact (V 3)] g) : Decay a f :=
  fun ε hε ↦ h.trans (hg ε hε)

lemma of_le (hg : Decay a g) (h : ∀ᶠ x in cocompact (V 3), ‖f x‖ ≤ ‖g x‖) :
    Decay a f :=
  hg.of_big <| isBigO_iff.mpr ⟨1, by simpa⟩

lemma congr {g : V 3 → E} (hf : Decay a f) (h : f =ᶠ[cocompact (V 3)] g) : Decay a g :=
  hf.of_le (h.mono fun _ e ↦ le_of_eq (congrArg norm e.symm))

lemma eq {g : V 3 → E} (hf : Decay a f) (h : ∀ x, f x = g x) : Decay a g :=
  hf.congr (Eventually.of_forall h)

lemma zero : Decay a (fun _ ↦ (0 : E)) :=
  fun _ _ ↦ isBigO_zero _ _

lemma rpow (a : ℝ) : Decay a (fun x ↦ rad x ^ a) := by
  intro ε hε
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [rad_far.eventually (eventually_ge_atTop 1)] with x hx
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (rad_nonneg _) _)]
  exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans (le_abs_self _)

lemma bounded (c : ℝ) (hf : ∀ᶠ x in cocompact (V 3), ‖f x‖ ≤ c) : Decay 0 f :=
  (rpow 0).of_big (isBigO_iff.mpr ⟨c, by simpa⟩)

lemma inv_rad : Decay (-1) (fun x ↦ (rad x)⁻¹) :=
  (rpow (-1)).eq fun _ ↦ Real.rpow_neg_one _

lemma const (z : E) : Decay 0 (fun _ ↦ z) :=
  bounded ‖z‖ <| Eventually.of_forall fun _ ↦ le_rfl

lemma add {g : V 3 → E} (hf : Decay a f) (hg : Decay a g) :
    Decay a (fun x ↦ f x + g x) :=
  fun ε hε ↦ (hf ε hε).add (hg ε hε)

lemma sub {g : V 3 → E} (hf : Decay a f) (hg : Decay a g) :
    Decay a (fun x ↦ f x - g x) :=
  fun ε hε ↦ (hf ε hε).sub (hg ε hε)

lemma neg (hf : Decay a f) : Decay a (fun x ↦ -f x) :=
  hf.of_big (isBigO_of_le _ fun _ ↦ (norm_neg _).le)

lemma norm (hf : Decay a f) : Decay a (fun x ↦ ‖f x‖) :=
  fun ε hε ↦ (hf ε hε).norm_left

lemma star [StarAddMonoid E] [NormedStarGroup E] (hf : Decay a f) :
    Decay a (fun x ↦ star (f x)) :=
  hf.of_big (isBigO_of_le _ fun _ ↦ (norm_star _).le)

lemma coord {ι : Type} [Fintype ι] {f : V 3 → ι → E} (hf : Decay a f) (i : ι) :
    Decay a (fun x ↦ f x i) :=
  fun ε hε ↦ isBigO_pi.mp (hf ε hε) i

lemma pi {ι : Type} [Fintype ι] {f : V 3 → ι → E}
    (hf : ∀ i, Decay a (fun x ↦ f x i)) : Decay a f :=
  fun ε hε ↦ isBigO_pi.mpr fun i ↦ hf i ε hε

lemma sum {ι : Type} [Fintype ι] {f : ι → V 3 → E}
    (hf : ∀ i, Decay a (f i)) : Decay a (fun x ↦ ∑ i, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [zero]
  | insert i _ h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

lemma clm [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : Decay a f) (L : E →L[ℝ] F) :
    Decay a (fun x ↦ L (f x)) :=
  hf.of_big (isBigO_of_le' _ fun _ ↦ L.le_opNorm _)

lemma re {f : V 3 → ℂ} (hf : Decay a f) : Decay a (fun x ↦ (f x).re) :=
  hf.clm Complex.reCLM

lemma complex {f : V 3 → ℝ} (hf : Decay a f) :
    Decay a (fun x ↦ (f x : ℂ)) :=
  hf.clm Complex.ofRealCLM

lemma smul {𝕜 : Type} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {g : V 3 → 𝕜} (hg : Decay a g) (hf : Decay b f) :
    Decay (a + b) (fun x ↦ g x • f x) := by
  intro ε hε
  refine ((hg _ (half_pos hε)).smul (hf _ (half_pos hε))).congr' .rfl ?_
  filter_upwards [rad_far.eventually (eventually_gt_atTop 0)] with x hx
  rw [smul_eq_mul, ← Real.rpow_add hx]
  ring_nf

lemma const_smul {𝕜 : Type} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (z : 𝕜) (hf : Decay a f) : Decay a (fun x ↦ z • f x) :=
  ((const z).smul hf).mono (zero_add _).le

lemma mul {R : Type} [NormedRing R] {f g : V 3 → R}
    (hf : Decay a f) (hg : Decay b g) : Decay (a + b) (fun x ↦ f x * g x) :=
  hf.smul hg

lemma bilinear [NormedSpace ℝ E] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : Decay a f) (hg : Decay b g) (B : E →L[ℝ] F →L[ℝ] G) :
    Decay (a + b) (fun x ↦ B (f x) (g x)) := by
  refine (hf.norm.mul hg.norm).of_big (isBigO_of_le' (c := ‖B‖) _ fun x ↦ ?_)
  rw [norm_mul, norm_norm, norm_norm, ← mul_assoc]
  exact B.le_opNorm₂ _ _

lemma order (hf : Decay a f) (h : a < b) :
    f =O[cocompact (V 3)] fun x ↦ rad x ^ b := by
  simpa using hf _ (sub_pos.mpr h)

lemma tends (hf : Decay a f) (ha : a < 0) :
    Tendsto f (cocompact (V 3)) (𝓝 0) :=
  let b := -a / 2
  (hf.order (show a < -b by dsimp [b]; linarith)).trans_tendsto
    ((tendsto_rpow_neg_atTop (by dsimp [b]; linarith)).comp rad_far)

lemma integrable (hf : Decay a f) (ha : a < -3) (hc : LocallyIntegrable f) :
    Integrable f := by
  obtain ⟨b, hb, hb'⟩ := exists_between (show (3 : ℝ) < -a by linarith)
  refine hc.integrable_of_isBigO_cocompact ((hf.order (show a < -b by linarith)).trans ?_)
    ((integrable_one_add_norm (r := b) (by simpa [V] using hb)).integrableAtFilter _)
  refine isBigO_iff.mpr ⟨(1 / 2 : ℝ) ^ (-b), ?_⟩
  filter_upwards [rad_far.eventually (eventually_ge_atTop 1)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (rad_nonneg x) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_rad x]) (by linarith)

lemma l2 (hf : Decay a f) (ha : a < -3/2) (hc : Continuous f) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [sq]
  exact (hf.norm.mul hf.norm).integrable (by linarith) (hc.norm.mul hc.norm).locallyIntegrable

end Decay

/-- Smooth at unit vectors, in ambient coordinates. -/
def RoundSm [NormedSpace ℝ E] (f : V 3 → E) : Prop :=
  ∀ d, rad d = 1 → ContDiffAt ℝ ∞ f d

namespace RoundSm
variable [NormedSpace ℝ E]

lemma continuousOn (hf : RoundSm f) : ContinuousOn f {d | rad d = 1} :=
  fun d hd ↦ (hf d hd).continuousAt.continuousWithinAt

lemma integrable (hf : RoundSm f) : Integrable f (roundArea 3) :=
  Round.integrable hf.continuousOn

lemma bounded (hf : RoundSm f) : ∃ c : ℝ, ∀ d, rad d = 1 → ‖f d‖ ≤ c :=
  (isCompact_rad_eq 1).exists_bound_of_continuousOn hf.continuousOn

lemma decay {d : V 3 → V 3} (hf : RoundSm f) (hd : ∀ x, x ≠ 0 → rad (d x) = 1) :
    Decay 0 (fun x ↦ f (d x)) := by
  obtain ⟨c,hc⟩ := hf.bounded
  refine Decay.bounded c ?_
  filter_upwards [rad_far.eventually (eventually_gt_atTop 0)] with x hx
  exact hc _ (hd x (rad_pos_iff.mp hx))

lemma lip (hf : RoundSm f) :
    ∃ c : ℝ, ∀ x, rad x = 1 → ∀ y, rad y = 1 → ‖f x - f y‖ ≤ c * rad (x - y) := by
  have h : LocallyLipschitzOn {x | rad x = 1} f := by
    intro x hx
    obtain ⟨c,t,ht,h⟩ := ((hf x hx).of_le (by simp)).exists_lipschitzOnWith
    exact ⟨c,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨c,hc⟩ := h.exists_lipschitzOnWith_of_compact (isCompact_rad_eq 1)
  refine ⟨c,fun x hx y hy ↦ ?_⟩
  rw [← dist_eq_norm]
  refine (hc.dist_le_mul x ?_ y ?_).trans ?_
  · exact hx
  · exact hy
  · rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (norm_le_rad _) c.coe_nonneg

lemma coord {ι : Type} [Fintype ι] {f : V 3 → ι → E}
    (hf : RoundSm f) (i : ι) : RoundSm (fun x ↦ f x i) :=
  fun x hx ↦ contDiffAt_pi.mp (hf x hx) i

end RoundSm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart
