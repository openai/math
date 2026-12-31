module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Radial
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs
import Mathlib.MeasureTheory.Group.Integral

/-!
# Lipschitz energy variation for tame signals via first-order jump bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open Analysis.Langlands

open scoped NNReal


open _root_.MeasureTheory TimeGroup ArithmeticIntersections Real
open scoped ENNReal

-- Vary a quadratic integral; the difference of amplitudes is bounded in L¹.
private lemma quad {X : Type} [MeasurableSpace X] {μ : Measure X} (f g d : X → ℝ)
    (fi : Integrable (fun x ↦ f x ^ 2) μ) (gi : Integrable (fun x ↦ g x ^ 2) μ)
    (di : Integrable d μ) (hd : ∀ x, |g x - f x| ≤ d x)
    (b : ℝ) (hf : ∀ x, |f x| ≤ b) (hg : ∀ x, |g x| ≤ b) :
    |(∫ x, g x ^ 2 ∂μ) - ∫ x, f x ^ 2 ∂μ| ≤ (b+b) * ∫ x, d x ∂μ := by
  rw [← integral_sub gi fi, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (di.const_mul _) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hg _) (hf _))) (hd _)
    (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hg x)) ((abs_nonneg _).trans (hf x)))

variable {K : Type} [Group K] [TopologicalSpace K] [IsCompactLie K] [MeasurableSpace K]
  [BorelSpace K]

structure Tame (A B L : ℝ) (f : Profile K) : Prop where
  band : Ribbon A f
  mass : f.mass ≤ B
  amplitude (x) : |f.signal x| ≤ B
  inc (z x) : |f.signal (x*z) - f.signal x| ≤ B * radial L z

private lemma jump_meas (f : Profile K) : Measurable (jump f.signal) := by
  have h := f.signal.measurable
  unfold jump
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact ((h.comp (measurable_snd.mul measurable_fst)).sub (h.comp measurable_snd)).pow_const _

private lemma sq (f : TimeGroup K → ℝ) (hf : IsSignal f) :
    Integrable (fun x ↦ f x ^ 2) (kappa K) :=
  by simp_rw [pow_two]; exact (hf.mul hf).integrable

private lemma incSignal (z : TimeGroup K) (f : Profile K) :
    IsSignal (fun x ↦ f (x*z)-f x) := by
  have e : (fun x ↦ f (x*z)) = ⇑(f.right z⁻¹) := by funext; simp
  exact (show IsSignal (fun x ↦ f (x*z)) by rw [e]; exact Profile.isSignal _).sub f.isSignal

namespace Tame
variable {A B L : ℝ} {f g : Profile K}

private lemma zero (hb : 0 ≤ B) : Tame A B L (0 : Profile K) where
  band := fun _ h ↦ False.elim (lt_irrefl (0:ℝ) h)
  mass := by simpa
  amplitude := by simpa
  inc z x := by simpa using mul_nonneg hb (radial_nonneg L z)

private lemma span (hf : Tame A B L f) :
    SpanLE f.signal (2*A) := by
  have h x (hx : x ∈ Function.support f.signal) : |x.1.toAdd| ≤ A := by
    have := hf.band x (lt_of_le_of_ne' (f.nonneg _) (by
      simpa using hx))
    linarith [add_one_le_exp |x.1.toAdd|]
  intro x hx y hy
  exact (abs_sub _ _).trans (by linarith [h x hx, h y hy])

private lemma step (hf : Tame A B L f) (hg : Tame A B L g) (hb : 0 ≤ B) (h : f ≤ g)
    (z : TimeGroup K) :
    |jump g.signal z - jump f.signal z| ≤ 4 * B * A * (g.mass - f.mass) * radial L z := by
  let d := fun x ↦ g.signal x - f.signal x
  have di : Integrable d (kappa K) := g.signal.integrable.sub f.signal.integrable
  have di' := di.comp_mul_right z
  apply (quad _ _ (fun x ↦ d (x*z)+d x) (sq _ (incSignal z f.signal)) (sq _ (incSignal z g.signal))
    (di'.add di) _ (B * radial L z) (hf.inc z) (hg.inc z)).trans
  · change _ * ∫ x, d (x*z)+d x ∂kappa K ≤ _
    rw [integral_add di' di]
    rw [integral_mul_right_eq_self d]
    unfold d
    rw [integral_sub g.signal.integrable f.signal.integrable]
    have hm := hg.band.weight h (t := 1/2) (by norm_num)
    have hr := radial_nonneg L z
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hm hm) (by positivity)) (by apply le_of_eq; ring)
  · intro x
    have hs := (Profile.signal_le_iff ..).mpr h
    dsimp only [d]
    rw [abs_le]
    constructor <;> linarith [hs (x*z), hs x]

private lemma pole (f : Profile K) :
    poleCost f.signal = f.mass * f.moment := by
  unfold poleCost Profile.mass Profile.moment
  congr 1
  · congr! 1
    funext z
    rw [Profile.signal_apply, mul_right_comm, ← exp_add]
    rw [neg_div, add_neg_cancel, exp_zero, one_mul]
  · congr! 1
    funext z
    rw [Profile.signal_apply, mul_right_comm, ← exp_add, add_halves]

private lemma pole_diff (hf : Tame A B L f) (hg : Tame A B L g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : f ≤ g) :
    |poleCost g.signal - poleCost f.signal| ≤ 2*A*B*(g.mass-f.mass) := by
  have hd := sub_nonneg.mpr (Profile.mass_le_mass h)
  have hm := sub_nonneg.mpr (Profile.moment_le_moment h)
  rw [pole, pole, show g.mass*g.moment - f.mass*f.moment =
    (g.mass-f.mass)*g.moment + f.mass*(g.moment-f.moment) by ring,
    abs_of_nonneg (add_nonneg (mul_nonneg hd g.moment_nonneg) (mul_nonneg f.mass_nonneg hm))]
  calc
    _ ≤ (g.mass-f.mass)*(A*B) + B*(A*(g.mass-f.mass)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (hg.band.moment.trans (mul_le_mul_of_nonneg_left hg.mass ha)) hd)
        (mul_le_mul hf.mass (hg.band.moment_diff h) hm hb)
    _ = _ := by ring

private lemma sq_diff (hf : Tame A B L f) (hg : Tame A B L g)
    (hb : 0 ≤ B) (h : f ≤ g) :
    |(∫ x, g.signal x ^ 2 ∂kappa K) - ∫ x, f.signal x ^ 2 ∂kappa K| ≤
      2*A*B*(g.mass-f.mass) := by
  apply (quad _ _ (fun x ↦ g.signal x - f.signal x)
    (sq _ f.signal.isSignal) (sq _ g.signal.isSignal)
    (g.signal.integrable.sub f.signal.integrable)
    (fun x ↦ le_of_eq (abs_of_nonneg (sub_nonneg.mpr ((Profile.signal_le_iff ..).mpr h x))))
    B hf.amplitude hg.amplitude).trans
  rw [integral_sub g.signal.integrable f.signal.integrable]
  exact le_trans (mul_le_mul_of_nonneg_left (hg.band.weight h (t := 1/2) (by norm_num))
    (by positivity)) (by apply le_of_eq; ring)

end Tame

lemma tame_cost {E : (TimeGroup K → ℝ) → ℝ≥0∞} {Ω : Measure (TimeGroup K)}
    (he : HasJumpFormula E Ω) (ht : LogTail Ω) {A B L : ℝ}
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hl : 1 ≤ L) :
    (∀ f : Profile K, Tame A B L f → E f.signal ≠ ∞) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Profile K, Tame A B L f → Tame A B L g → f ≤ g →
      |(E g.signal).toReal - (E f.signal).toReal| + (g.moment-f.moment) ≤ C*(g.mass-f.mass) := by
  have hp : 0 < 2*A := by linarith
  obtain ⟨k,hk,h⟩ := radial_cost ht (2*A)
  let μ := Ω.restrict (window K (2*A))

  have ri : Integrable (radial L) μ := by
    refine ⟨(radial_meas L).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (radial_nonneg L))]
    exact (h L hl).trans_lt ENNReal.ofReal_lt_top
  have ji (f : Profile K) (hf : Tame A B L f) : Integrable (jump f.signal) μ := by
    refine (ri.const_mul (4*B*A*f.mass)).mono' (jump_meas f).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hj := (Tame.zero hb).step hf hb (fun x ↦ f.nonneg _) z
    simpa [jump] using hj
  have fin (f : Profile K) (hf : Tame A B L f) : E f.signal ≠ ∞ :=
    (he.finite_iff hp f.signal.isSignal).mpr (ji f hf)
  let R := ∫ z, radial L z ∂μ
  have : 0 ≤ R := integral_nonneg (radial_nonneg L)
  have ha0 : 0 ≤ A := zero_le_one.trans ha
  refine ⟨fin, 2*A*B + |jumpCoeff (2*A)| * (2*A*B) + B*A*R + A, by positivity,
    fun f g hf hg hfg ↦ ?_⟩
  have jj : |(∫ z, jump g.signal z ∂μ) - ∫ z, jump f.signal z ∂μ| ≤
      4*B*A*(g.mass-f.mass)*R := by
    unfold R
    rw [← integral_sub (ji g hg) (ji f hf), ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (ri.const_mul _) (ae_of_all _ (hf.step hg hb hfg))
  rw [he.eq hp f.signal.isSignal hf.span (fin f hf),
    he.eq hp g.signal.isSignal hg.span (fin g hg),
    add_sub_add_comm, add_sub_add_comm (poleCost _), ← mul_sub, ← sub_div]
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl))
      (hg.band.moment_diff hfg)).trans
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (add_le_add (add_le_add (add_le_add (hf.pole_diff hg ha0 hb hfg)
    (mul_le_mul_of_nonneg_left (hf.sq_diff hg hb hfg) (abs_nonneg _)))
    (div_le_div_of_nonneg_right jj (by norm_num))) le_rfl).trans ?_
  apply le_of_eq; ring

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
