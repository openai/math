module
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Tactic.Module
public import OAI.NumberTheory.BSD.C05.Frame.Opening
import OAI.NumberTheory.BSD.C05.Gauss.FrameLaw
import OAI.NumberTheory.HeckeWeil.AR.Cone

noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace BigOperators Classical
namespace OAI.NumberTheory.BSD.GFrame

/-! ## Sign coupling -/

public def signAlpha : ℝ := av (gaussianReal 0 1) fun x => |x|

public theorem signAlpha_pos : 0 < signAlpha := by
  have hf : Slow (fun x : ℝ => |x|) := by fun_prop
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [signAlpha, hf.av_eq, integral_pos_iff_support_of_nonneg
    (fun x => abs_nonneg _) hf.integrable,
    show Function.support (fun x : ℝ => |x|) = {0}ᶜ by ext; simp,
    measure_compl (by measurability) (by simp)]
  simp

variable {ι : Type*}

private def foldHalf (s : ι → ℝ) (x : ι → ℝ) (i : ι) := s i * |x i|

private def fold (s : ι ⊕ ι → Bool) (z : Pair ι) : Pair ι :=
  (foldHalf (signPair s).1 z.1, foldHalf (signPair s).2 z.2)

variable [Fintype ι]

@[local fun_prop] private theorem slow_half (s : ι → ℝ) : Slow (foldHalf s) := by
  unfold foldHalf; fun_prop

@[local fun_prop] private theorem slow_fold (s : ι ⊕ ι → Bool) : Slow (fold s) := by
  unfold fold; fun_prop

private theorem half_mean (s : ι → ℝ) :
    av (white ι) (foldHalf s) = signAlpha • s := by
  ext i
  have h : MeasurePreserving (fun x => x i) (white ι) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  rw [av_apply]
  unfold foldHalf
  rw [av_const_mul, av_comp h (fun x => |x|), mul_comm]
  rfl

private theorem fold_mean {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (C : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] U)
    (s : ι ⊕ ι → Bool) :
    av (base ι) (fun z => C (fold s z).1 (fold s z).2) =
      signAlpha ^ 2 • C (signPair s).1 (signPair s).2 := by
  unfold fold base
  rw [av_bilin_prod C (foldHalf _) (foldHalf _), half_mean, half_mean,
    map_smul, map_smul, LinearMap.smul_apply, sq, mul_smul]

private def flipHalf (s : ι → Bool) (x : ι → ℝ) (i : ι) : ℝ :=
  if s i then -x i else x i

private def flipPair (s : ι ⊕ ι → Bool) (z : Pair ι) : Pair ι :=
  (flipHalf (s ∘ Sum.inl) z.1, flipHalf (s ∘ Sum.inr) z.2)

private theorem flipHalf_mp (s : ι → Bool) :
    MeasurePreserving (flipHalf s) (white ι) (white ι) := by
  refine measurePreserving_pi _ _ (f := fun i x => if s i then -x else x) ?_
  intro i
  by_cases h : s i = true
  · simp only [h, ↓reduceIte]
    exact ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  · simp only [h]
    exact MeasurePreserving.id _

private theorem fold_flip (f : Pair ι → ℝ) (z : Pair ι) :
    (𝔼 s, f (fold s z)) = 𝔼 s, f (flipPair s z) := by
  let e (s : ι ⊕ ι → Bool) (i : ι ⊕ ι) :=
    if Sum.elim z.1 z.2 i < 0 then !(s i) else s i
  have he : Function.LeftInverse e e := by
    intro s; ext i; unfold e; split <;> simp
  refine Fintype.expect_equiv ⟨e,e,he,he⟩ _ _ fun s => congrArg f ?_
  change fold s z = flipPair (e s) z
  have aux (b : Bool) (x : ℝ) :
      (if b then -1 else 1) * |x| =
        (if (if x < 0 then !b else b) then -x else x) := by
    rcases lt_or_ge x 0 with h|h
    · cases b <;> simp [h, abs_of_neg h]
    · cases b <;> simp [not_lt.mpr h, abs_of_nonneg h]
  ext i
  · exact aux (s (.inl i)) (z.1 i)
  · exact aux (s (.inr i)) (z.2 i)

private theorem avExpect (f : (ι ⊕ ι → Bool) → Pair ι → ℝ) :
    av (base ι) (fun z => 𝔼 s, f s z) = 𝔼 s, av (base ι) (f s) := by
  simp [Finset.expect_eq_sum_div_card]

private theorem fold_av (f : Pair ι → ℝ) (hf : Slow f := by fun_prop) :
    (𝔼 s, av (base ι) (fun z => f (fold s z))) = av (base ι) f := by
  rw [← avExpect]
  simp_rw [fold_flip f]
  rw [avExpect]
  have h (s : ι ⊕ ι → Bool) :
      MeasurePreserving (flipPair s) (base ι) (base ι) :=
    (flipHalf_mp _).prod (flipHalf_mp _)
  simp_rw [fun s => av_comp (h s) f hf]
  simp

/-! ## Deterministic four-point defect inequalities -/

private structure FoldData (U E F : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Cone F] where
  L : U →ₗ[ℝ] E
  p : U → F
  radial {t : ℝ} (ht : 0 ≤ t) (x : U) : p (t • x) = dil t (p x)
  norm (x : U) : size (p x) = ‖L x‖
  dist (x y : U) : dist (p x) (p y) ≤ ‖L x - L y‖

variable {U E F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Cone F]

namespace FoldData

variable (D : FoldData U E F)

private def d (x y : U) : ℝ :=
  pair (D.p x) (D.p y) - ⟪D.L x, D.L y⟫

private theorem nn (x y : U) : 0 ≤ D.d x y := by
  have h := pow_le_pow_left₀ dist_nonneg (D.dist x y) 2
  rw [dist_sq_eq, D.norm, D.norm, norm_sub_sq_real] at h
  cash unfold [d]

private theorem dl {t : ℝ} (ht : 0 ≤ t) (x y : U) :
    D.d (t • x) y = t * D.d x y := by
  rw [d, d, D.radial ht, pair_dil_left ht, map_smul, real_inner_smul_left, mul_sub]

private theorem dr {t : ℝ} (ht : 0 ≤ t) (x y : U) :
    D.d x (t • y) = t * D.d x y := by
  rw [d, d, D.radial ht, pair_dil_right ht, map_smul, real_inner_smul_right, mul_sub]

private theorem dr0 (x : U) : D.d x 0 = 0 := by simpa using D.dr le_rfl x x

private theorem four (x y z w : U) :
    D.d x z ≤ D.d x w + D.d y z +
      ‖D.L ((x - y) - (z - w))‖ ^ 2 / 2 := by
  rw [map_sub, map_sub, map_sub, norm_sub_sq_real,
    inner_sub_left, inner_sub_right, inner_sub_right]
  have h := (four_point (D.p x) (D.p y) (D.p z) (D.p w)).trans
    (mul_le_mul (D.dist x y) (D.dist z w) dist_nonneg (norm_nonneg _))
  cash [D.nn y w, sq_nonneg (‖D.L x - D.L y‖ - ‖D.L z - D.L w‖)] unfold [d]

private def H (u y : U) := D.d y (-u) + ‖D.L (y - (2 : ℝ) • u)‖ ^ 2

private theorem lower (u y : U) : D.d u (-u) ≤ D.H u y := by
  have h := D.four u y (-u) 0
  rw [D.dr0, show u-y - (-u-0) = -(y - (2 : ℝ) • u) by module, map_neg, norm_neg] at h
  cash unfold [H]

private theorem young (v z : U) {t : ℝ} (ht : 0 < t) :
    3 * D.d z (-v) ≤ 30 / t^2 * D.d v (-v) + (3/20) * t^2 * ‖D.L z‖^2 := by
  let s := t^2/10
  have hs : 0 < s := by unfold s; positivity
  have h := D.four (s • z) v (-v) 0
  rw [D.dl hs.le, D.dr0, show s • z - v - (-v-0) = s • z by abel,
    map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
  cash

private theorem step (u y v z : U) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hz : z = (1-t) • y - t • u + (3*t) • v) :
    D.H u z ≤
      (1-t) * D.d y (-u) + 30 / t^2 * D.d v (-v) + (6/5) * t^2 * ‖D.L u‖^2 +
      (1 + (3/10) * t^2) * ‖D.L (z - (2:ℝ) • u)‖^2 := by
  have g := D.four z ((1-t) • y) (t • -u) ((3*t) • -v)
  rw [show z - (1-t) • y - (t • -u - (3*t) • -v) = 0 by rw [hz]; module,
    map_zero, norm_zero, D.dr ht.le, D.dr (by positivity),
    D.dl (sub_nonneg.mpr ht'), D.dr ht.le] at g
  have g' : D.d z (-u) ≤ 3 * D.d z (-v) + (1-t) * D.d y (-u) := by cash
  have b : ‖D.L z‖^2 ≤ 2 * ‖D.L (z - (2:ℝ) • u)‖^2 + 8 * ‖D.L u‖^2 := by
    have e := parallelogram_law_with_norm ℝ (D.L (z - (2:ℝ) • u)) ((2:ℝ) • D.L u)
    rw [show D.L (z - (2:ℝ) • u) + (2:ℝ) • D.L u = D.L z by rw [map_sub,map_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
    cash only [e]
  cash only [g', b, D.young v z ht] unfold [H]

variable {X : Type*} [PseudoMetricSpace X] [FiniteDimensional ℝ U]

@[local fun_prop] private theorem slow_p : Slow D.p := by
  have h := lipschitzWith_iff_dist_le_mul.mp
    (LinearMap.toContinuousLinearMap D.L).lipschitzWith
  exact Slow.of_lipschitz (lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    (D.dist x y).trans ((dist_eq_norm ..).symm.le.trans (h x y)))

@[local fun_prop] private theorem slow_d {f g : X → U} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => D.d (f x) (g x)) := by
  unfold d pair size; fun_prop

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [FiniteDimensional ℝ E]

omit [PseudoMetricSpace X] in
private theorem step_sq (v : X → U) (u : U) (hu : av μ v = u)
    (y : U) (t : ℝ) (z : X → U) (hz : ∀ x, z x = (1-t) • y - t • u + (3*t) • v x) :
    av μ (fun x => ‖D.L (z x - (2:ℝ) • u)‖^2) =
      (1-t)^2 * ‖D.L (y - (2:ℝ) • u)‖^2 +
      9*t^2*(av μ (fun x => ‖D.L (v x)‖^2) - ‖D.L u‖^2) := by
  let w := D.L (y - (2:ℝ) • u)
  have hz' (x) : D.L (z x - (2:ℝ) • u) =
      (1-t) • w + (3*t) • (D.L (v x) - D.L u) := by
    rw [hz]
    simp only [w, map_sub, map_add, map_smul]
    module
  simp_rw [hz', norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_sub_sq_real, av_add, av_const_mul]
  rw [av_const_inner, av_smul, av_sub, av_add, av_sub, av_const_mul, av_inner_const,
    av_lm, hu, real_inner_self_eq_norm_sq]
  simp only [av_const, sub_self, smul_zero, inner_zero_right]
  cash unfold [w]

variable [Tame μ]

private theorem step_av (v : X → U) (hv : Slow v) (u : U) (hu : av μ v = u)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (I : ℝ) (hi : ∀ y, I ≤ D.H u y) (y : U) :
    I ≤ (1-t) * D.H u y + (20*t^2 * av μ (fun x => ‖D.L (v x)‖^2) +
      30 / t^2 * av μ (fun x => D.d (v x) (-v x))) := by
  let z x := (1-t) • y - t • u + (3*t) • v x
  have g := le_av (μ := μ) fun x =>
    (hi (z x)).trans (D.step u y (v x) (z x) ht ht' rfl)
  rw [av_add, av_add, av_add, av_const, av_const_mul, av_const, av_const_mul,
    D.step_sq μ v u hu y t z (fun _ => rfl)] at g
  have b : 0 ≤ av μ (fun x => ‖D.L (v x)‖^2) := av_nonneg (fun x => sq_nonneg _)
  have c : (1+3/10*t^2)*(1-t)^2 ≤ 1-t := by
    have : (1+3/10*t^2)*(1-t) ≤ 1 := by cash
    cash
  have c' : 9*(1+3/10*t^2) ≤ 20 := by cash
  cash [mul_le_mul_of_nonneg_right c (sq_nonneg ‖D.L (y-(2:ℝ) • u)‖),
    mul_le_mul_of_nonneg_right c' (mul_nonneg (sq_nonneg t) b)] unfold [H]

private theorem inf_contraction {Y : Type*} [Nonempty Y] (f : Y → ℝ)
    {t e b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : ∀ y, b ≤ f y)
    (h : ∀ I, (∀ y, I ≤ f y) → ∀ y, I ≤ (1-t) * f y + e) :
    t*b ≤ e := by
  let I := iInf f
  have hI : ∀ y, I ≤ f y := ciInf_le ⟨b, by rintro _ ⟨y,rfl⟩; exact hl y⟩
  have hb : b ≤ I := le_ciInf hl
  rcases ht'.eq_or_lt with ht1|ht1
  · obtain ⟨y⟩ := ‹Nonempty Y›
    cash [h I hI y]
  · have : (I-e)/(1-t) ≤ I := le_ciInf fun y => by cash [h I hI y]
    cash

private theorem mean_bound (v : X → U) (hv : Slow v) (u : U) (hu : av μ v = u)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    D.d u (-u) ≤ 20*t * av μ (fun x => ‖D.L (v x)‖^2) +
      30/t^3 * av μ (fun x => D.d (v x) (-v x)) := by
  have h := inf_contraction _ ht.le ht' (D.lower u)
    (D.step_av μ v hv u hu ht ht')
  cash

private theorem coupled (c : Pair ι → U)
    (hc : ∃ C : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] U, c = fun z => C z.1 z.2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    signAlpha ^ 4 * (𝔼 s, D.d (c (signPair s)) (-c (signPair s))) ≤
      20*t * av (base ι) (fun z => ‖D.L (c z)‖^2) +
      30/t^3 * av (base ι) (fun z => D.d (c z) (-c z)) := by
  have hc' : Slow c := by obtain ⟨C,rfl⟩ := hc; fun_prop
  rw [← fold_av (fun z => ‖D.L (c z)‖^2), ← fold_av (fun z => D.d (c z) (-c z)),
    Finset.mul_expect, Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ => ?_
  have hu : av (base ι) (fun z => c (fold s z)) = signAlpha ^ 2 • c (signPair s) := by
    obtain ⟨C,rfl⟩ := hc; exact fold_mean C s
  refine le_trans ?_ (D.mean_bound _ _ (by fun_prop) _ hu ht ht')
  rw [← smul_neg, D.dl (sq_nonneg _), D.dr (sq_nonneg _)]
  exact le_of_eq (by ring)

end FoldData

/-- Transfer of antipodal defect. In particular, uniformly for charges of
bounded mean square, a positive lower bound on the sign average implies
a positive lower bound on the Gaussian average. -/
public theorem sign_defect_le [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
    (L : U →ₗ[ℝ] E) (p : U → F)
    (hrad : ∀ {t : ℝ}, 0 ≤ t → ∀ x, p (t • x) = dil t (p x))
    (hsize : ∀ x, size (p x) = ‖L x‖)
    (hdist : ∀ x y, dist (p x) (p y) ≤ ‖L x - L y‖)
    (c : Pair ι → U)
    (hc : ∃ C : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] U, c = fun z => C z.1 z.2)
    (S B : Pair ι → ℝ)
    (hS : ∀ z, S z = ‖L (c z)‖ ^ 2)
    (hB : ∀ z, B z = ‖L (c z)‖ ^ 2 + pair (p (c z)) (p (-c z)))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    signAlpha ^ 4 * (𝔼 s, B (signPair s)) ≤
      20*t * av (base ι) S + 30/t^3 * av (base ι) B := by
  let D : FoldData U E F := ⟨L,p,hrad,hsize,hdist⟩
  have : B = fun z => D.d (c z) (-c z) := by
    ext z
    simp [hB, D, FoldData.d, add_comm]
  rw [this, funext hS]
  exact D.coupled c hc ht ht'

end OAI.NumberTheory.BSD.GFrame
