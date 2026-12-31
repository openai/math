module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.LieTheory.Langlands.IBP
import OAI.LieTheory.Langlands.Conv
import OAI.LieTheory.Langlands.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Jump and diffusion via autocorrelation

The second derivative of autocorrelation along an exponential is minus
autocorrelation of the corresponding left derivative. In particular one
gets a gradient bound for finite differences.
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


variable {f g : TimeGroup G → ℝ} (V : LieAlg (TimeGroup G))

open LieAlg

lemma corr_integrable (hf : IsGroupTest f) (hg : IsGroupTest g) (z : TimeGroup G) :
    Integrable (fun x => f x * g (x * z)) (kappa G) :=
  (hf.smooth.continuous.mul (hg.smooth.continuous.comp (continuous_id.mul continuous_const)))
    |>.integrable_of_hasCompactSupport hf.hasCompactSupport.mul_right

lemma corr_swap (f g : TimeGroup G → ℝ) (z : TimeGroup G) :
    corr f g z = corr g f z⁻¹ := by
  unfold corr
  rw [← integral_mul_right_eq_self (fun x => g x * f (x * z⁻¹)) z]
  simp [mul_comm (g _)]

lemma corr_swap_exp (f g : TimeGroup G → ℝ) (t : ℝ) :
    corr f g (exp (t • V)) = corr g f (exp (-t • V)) := by
  simp [corr_swap f g]

lemma corr_one (f : TimeGroup G → ℝ) :
    corr f f 1 = ∫ x, f x ^ 2 ∂kappa G := by simp [corr, sq]

lemma corr_jump (hf : IsGroupTest f) (z : TimeGroup G) :
    jump f z = corr f f 1 + corr f f 1 - 2 * corr f f z := by
  have h : Integrable (fun x => f x ^ 2) (kappa G) := by
    simpa [sq] using corr_integrable hf hf 1
  unfold jump
  simp only [show ∀ a b : ℝ, (a-b)^2 = a^2 + b^2 - 2*(b*a) from fun _ _ => by ring]
  have hz : Integrable (fun x => f (x * z) ^ 2) (kappa G) :=
    (measurePreserving_mul_right _ z).integrable_comp_of_integrable h
  have hp : Integrable (fun x => f (x*z)^2 + f x ^ 2) _ := hz.add h
  rw [integral_sub hp ((corr_integrable hf hf z).const_mul 2),
    integral_add hz h, integral_const_mul, integral_mul_right_eq_self
      (fun x => f x ^ 2) z, corr_one]; rfl


lemma jump_nonneg (f : TimeGroup G → ℝ) (z : TimeGroup G) : 0 ≤ jump f z :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma corr_le (hf : IsGroupTest f) (z : TimeGroup G) : corr f f z ≤ corr f f 1 := by
  linarith [corr_jump hf z, jump_nonneg f z]

omit [MeasurableSpace G] [BorelSpace G] in
lemma test_leftDeriv (hf : IsGroupTest f) : IsGroupTest (leftDeriv V f) :=
  ⟨hf.smooth.smooth_leftDeriv _, hf.hasCompactSupport.leftDeriv _⟩

lemma deriv_corr (hf : IsGroupTest f) (hg : IsGroupTest g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => corr f g (exp (s • V)))
      (corr f (leftDeriv V g) (exp (t • V))) t := by
  have hd := test_leftDeriv V hg
  rcases hd.hasCompactSupport.exists_bound_of_continuous hd.smooth.continuous with ⟨M, hM⟩
  have hf' : Integrable f (kappa G) :=
    hf.smooth.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) x => f x * g (x * exp (s • V)))
    (F' := fun (s : ℝ) x => f x * leftDeriv V g (x * exp (s • V)))
    univ_mem (.of_forall fun s => (corr_integrable hf hg _).1)
    (corr_integrable hf hg _) (corr_integrable hf hd _).1
    (.of_forall fun x s _ => ?_) (hf'.norm.mul_const M)
    (.of_forall fun x s _ => (hg.smooth.hasDerivAt_exp (by simp) V x s).const_mul _)).2
  rw [norm_mul]; gcongr; exact hM _


lemma deriv_corr' (hf : IsGroupTest f) (hg : IsGroupTest g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => corr f g (exp (s • V)))
      (-corr (leftDeriv V f) g (exp (t • V))) t := by
  simp only [corr_swap_exp V f g, corr_swap_exp V (leftDeriv V f) g]
  simpa [Function.comp_def] using
    HasDerivAt.comp t (deriv_corr V hg hf (-t)) (hasDerivAt_id' t).neg

lemma jump_exp_le (hf : IsGroupTest f) (t : ℝ) :
    jump f (exp (t • V)) ≤ t^2 * ∫ x, leftDeriv V f x ^ 2 ∂kappa G := by
  let d := leftDeriv V f
  have hd := test_leftDeriv V hf
  let q (s : ℝ) := corr f f (exp (s • V)) + (s*s) * (corr d d 1 / 2)
  let r (s : ℝ) := corr f d (exp (s • V)) + (1*s+s*1) * (corr d d 1 / 2)
  have h (s) : HasDerivAt q (r s) s :=
    (deriv_corr V hf hf s).add (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).mul_const _)
  have hq : deriv q = r := funext fun s => (h s).deriv
  have k (s) : HasDerivAt (deriv q) (-corr d d (exp (s • V)) + corr d d 1) s := by
    rw [hq]
    convert (deriv_corr' V hf hd s).add
      ((((hasDerivAt_id' s).const_mul 1).add
        ((hasDerivAt_id' s).mul_const 1)).mul_const (corr d d 1 / 2)) using 1
    all_goals first | rfl | (dsimp [d]; ring)
  have hc : ConvexOn ℝ univ q := by
    refine convexOn_of_deriv2_nonneg' (convex_univ)
      (fun s _ => (h s).differentiableAt.differentiableWithinAt)
      (fun s _ => (k s).differentiableAt.differentiableWithinAt)
      (fun s _ => ?_)
    change 0 ≤ deriv (deriv q) s
    rw [(k s).deriv, add_comm, ← sub_eq_add_neg, sub_nonneg]
    exact corr_le hd _
  have hx := hc.2 (mem_univ t) (mem_univ (-t)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, mul_neg, add_neg_cancel] at hx
  unfold q at hx
  rw [← corr_swap_exp V f f t] at hx
  simp [d] at hx
  rw [corr_jump hf, ← corr_one]
  linarith


lemma smooth_corr (hf : IsGroupTest f) (hg : IsGroupTest g) : Smooth (corr f g) := by
  have h : corr f g = mulConv (kappa G) (fun x => f x⁻¹) g := by
    funext z
    unfold corr mulConv
    exact (integral_inv_eq_self (fun x => f x * g (x*z)) _).symm
  rw [h]
  exact hg.smooth.mulConv_right hg.hasCompactSupport
    (hf.smooth.continuous.comp continuous_inv).locallyIntegrable

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
lemma jet_diagonal {p : G → ℝ} (hp : Smooth p) (X : LieAlg G) (n : ℕ) :
    leftJet n p 1 (fun _ => X) =
      iteratedDeriv n (fun t : ℝ => p (exp (t • X))) 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ X
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [L, leftJet, comp_def] using
    (congrArg (fun P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ =>
      P (fun _ => 1)) (L.iteratedFDeriv_comp_right (hp 1) 0 (i := n) (by exact WithTop.coe_le_coe.mpr le_top))).symm

def frame (W : LieWave G) : Frame G := ⟨W.n, W.X⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma diff_corr (hf : IsGroupTest f) (W : LieWave G) :
    W.diff (corr f f) = -∑ j, ∫ x, leftDeriv ((frame W).V j) f x ^ 2 ∂kappa G := by

  have hs : Smooth (fun g => corr f f (1,g)) :=
    (smooth_corr hf hf).comp_hom (ContinuousMonoidHom.inr _ _)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [jet_diagonal hs]
    let v := (frame W).V j
    change iteratedDeriv 2 (fun t : ℝ => corr f f ((frame W).path j t)) 0 = _
    simp only [Frame.path_exp]
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have h : deriv (fun t : ℝ => corr f f (exp (t • v))) =
        (fun t => corr f (leftDeriv v f) (exp (t • v))) :=
      funext fun t => (deriv_corr v hf hf _).deriv
    rw [h, (deriv_corr' v hf (test_leftDeriv v hf) 0).deriv, zero_smul, exp_zero, corr_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
