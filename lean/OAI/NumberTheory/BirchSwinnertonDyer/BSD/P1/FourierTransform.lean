module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.Test

/-!
# Operations on Fourier matrices

Shift, reflect, add, specialize to a single label and to the trivial type.
Holomorphy of Fourier matrices.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common MeasureTheory
open scoped ComplexConjugate Matrix

/-! ## Some more Laplace calculus -/

section Laplace

open Filter

variable {f g : ℝ → ℂ} {z : ℂ}

lemma laplace_congr (h : f =ᵐ[volume] g) (z : ℂ) : laplace f z = laplace g z := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma laplace_sub
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (z * x) * f x))
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (z * x) * g x)) :
    laplace (f - g) z = laplace f z - laplace g z := by
  simp only [laplace, Pi.sub_apply, mul_sub, integral_sub hf hg]

lemma laplace_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Integrable (fun x : ℝ ↦ Complex.exp (z * x) * f i x)) :
    laplace (∑ i ∈ s, f i) z = ∑ i ∈ s, laplace (f i) z := by
  simp only [laplace, Finset.sum_apply, Finset.mul_sum, integral_finsetSum _ h]

lemma laplace_smul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    laplace (c • f) z = c • laplace f z :=
  laplace_const_mul _ _ _

lemma laplace_ofReal_conj (f : ℝ → ℝ) (z : ℂ) :
    laplace (fun x ↦ f x) (conj z) = conj (laplace (fun x ↦ f x) z) := by
  simpa using laplace_conj (fun x ↦ f x) (conj z)

lemma laplace_comp_add (f : ℝ → ℂ) (c : ℝ) (z : ℂ) :
    laplace (fun x ↦ f (x + c)) z = Complex.exp (-z * c) * laplace f z := by
  simpa using laplace_shift f (-c) z

lemma laplace_ofReal (f : ℝ → ℝ) (a : ℝ) :
    laplace (fun x ↦ f x) a = (∫ x, Real.exp (a * x) * f x : ℝ) := by
  simp [laplace, ← integral_complex_ofReal]

lemma norm_laplace_le (f : ℝ → ℂ) (z : ℂ) :
    ‖laplace f z‖ ≤ ∫ x, Real.exp (z.re * x) * ‖f x‖ := by
  unfold laplace
  apply le_trans (norm_integral_le_integral_norm _)
  simp [Complex.norm_exp]

lemma norm_laplace_le_of_re_zero (f : ℝ → ℂ) {z : ℂ} (hz : z.re = 0) :
    ‖laplace f z‖ ≤ ∫ x, ‖f x‖ := by
  simpa [hz] using norm_laplace_le f z

lemma integrable_laplace_of_re_zero (hf : Integrable f) (hz : z.re = 0) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * x) * f x) :=
  hf.bdd_mul (c := 1)
    ((continuous_const.mul Complex.continuous_ofReal).cexp.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp [Complex.norm_exp, hz])

lemma integrable_laplace_of_re_eq {w : ℂ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (w * x) * f x)) (h : z.re = w.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * x) * f x) := by
  convert! integrable_laplace_of_re_zero hf (z := z - w) (by simp [h]) using 1
  ext1 x
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, sub_add_cancel]

end Laplace

/-! ## Operations -/

variable {G : Type} [Group G] [Finite G]

section Complex

variable {f h : G → ℝ → ℂ} {s : ℂ}

lemma fourierC_congr (he : ∀ g, f g =ᵐ[volume] h g) (r : Irr G) :
    fourierC r f = fourierC r h := by
  funext w
  exact congrArg r.fourier (funext fun g ↦ laplace_congr (he g) _)

@[simp] lemma fourierC_zero (r : Irr G) (s : ℂ) : fourierC r 0 s = 0 := by
  simp only [fourierC, Pi.zero_apply, laplace_zero]
  exact map_zero r.fourier

lemma fourierC_neg (r : Irr G) (f : G → ℝ → ℂ) (s : ℂ) :
    fourierC r (-f) s = -fourierC r f s := by
  simp only [fourierC, Pi.neg_apply, laplace_neg, ← map_neg]
  rfl

lemma fourierC_smul (r : Irr G) (c : ℂ) (f : G → ℝ → ℂ) (s : ℂ) :
    fourierC r (c • f) s = c • fourierC r f s := by
  simp only [fourierC, Pi.smul_apply, laplace_smul, ← map_smul]
  rfl

lemma fourierC_add (r : Irr G)
    (hf : ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * f g x))
    (hh : ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * h g x)) :
    fourierC r (f + h) s = fourierC r f s + fourierC r h s := by
  rw [fourierC, fourierC, fourierC, ← map_add]
  exact congrArg r.fourier (funext fun g ↦ laplace_add (hf g) (hh g))

lemma fourierC_sum (r : Irr G) {ι : Type*} {S : Finset ι} {f : ι → G → ℝ → ℂ}
    (hf : ∀ i ∈ S, ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * f i g x)) :
    fourierC r (∑ i ∈ S, f i) s = ∑ i ∈ S, fourierC r (f i) s := by
  simp only [fourierC, Finset.sum_apply, ← map_sum]
  refine congrArg r.fourier ?_
  ext1 g
  rw [Finset.sum_apply]
  exact laplace_sum fun i hi ↦ hf i hi g

lemma fourierC_shift (r : Irr G) (f : G → ℝ → ℂ) (c : ℝ) (s : ℂ) :
    fourierC r (fun g x ↦ f g (x - c)) s =
      Complex.exp ((s - 1 / 2) * c) • fourierC r f s := by
  simp only [fourierC, laplace_shift, ← map_smul]
  rfl

lemma fourierC_single (r : Irr G) (g : G) (hf : ∀ a, a ≠ g → f a = 0) (s : ℂ) :
    fourierC r f s =
      ((Nat.card G : ℂ)⁻¹ * laplace (f g) (s - 1 / 2)) • r.matrix (g⁻¹) := by
  let := Fintype.ofFinite G
  rw [fourierC, Irr.fourier_apply, Finset.sum_eq_single g, smul_smul]
  · intro a _ ha
    simp [hf a ha]
  · simp

lemma fourierC_reflect (r : Irr G) (f : G → ℝ → ℂ) (s : ℂ) :
    fourierC r (fun g x ↦ conj (f g⁻¹ (-x))) s =
      (fourierC r f (1 - conj s))ᴴ := by
  have hz : -(conj (s - 1 / 2)) = 1 - conj s - 1 / 2 := by
    simp [map_ofNat]
    ring
  simp only [fourierC, laplace_conj, laplace_reflect, hz, ← Irr.fourier_conj_inv]

lemma fourierC_left (r : Irr G) (f : G → ℝ → ℂ) (a : G) (s : ℂ) :
    fourierC r (fun g ↦ f (a * g)) s = fourierC r f s * r.matrix a :=
  Irr.fourier_mul_left r (fun g ↦ laplace (f g) _) a

lemma fourierC_right (r : Irr G) (f : G → ℝ → ℂ) (a : G) (s : ℂ) :
    fourierC r (fun g ↦ f (g * a)) s = r.matrix a * fourierC r f s :=
  Irr.fourier_mul_right r (fun g ↦ laplace (f g) _) a

lemma fourierC_one [Fintype G] (f : G → ℝ → ℂ) (s : ℂ) :
    fourierC 1 f s =
      ((Nat.card G : ℂ)⁻¹ * ∑ g, laplace (f g) (s - 1 / 2)) • 1 := by
  simp only [fourierC, Irr.fourier_apply, Irr.one_matrix, ← Finset.sum_smul, smul_smul]

lemma finiteFourier_constant_zero {r : Irr G} (hr : r ≠ 1) (c : ℂ) :
    r.fourier (fun _ ↦ c) = 0 := by
  classical
  rw [show (fun _ ↦ c) = c • (1 : Irr G).char from funext (by simp)]
  rw [map_smul, Irr.fourier_char, _root_.ite_eq_right hr, smul_zero]

open scoped Classical in
lemma fourierC_constant (r : Irr G) (f : ℝ → ℂ) (s : ℂ) :
    fourierC r (fun _ ↦ f) s = if r = 1 then laplace f (s - 1 / 2) • 1 else 0 := by
  split
  · subst r
    let := Fintype.ofFinite G
    simp [fourierC_one, Nat.card_eq_fintype_card]
  · exact finiteFourier_constant_zero (by assumption) _

end Complex

section Real

variable {f h : G → ℝ → ℝ} {s : ℂ}

lemma fourier_congr (he : ∀ g, f g =ᵐ[volume] h g) (r : Irr G) :
    fourier r f = fourier r h :=
  fourierC_congr (fun g ↦ (he g).fun_comp Complex.ofReal) r

@[simp] lemma fourier_zero (r : Irr G) (s : ℂ) : fourier r 0 s = 0 :=
  fourierC_zero r s

lemma fourier_neg (r : Irr G) (f : G → ℝ → ℝ) (s : ℂ) :
    fourier r (-f) s = -fourier r f s := by
  unfold fourier
  rw [← fourierC_neg]
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  rfl

lemma fourier_smul (r : Irr G) (c : ℝ) (f : G → ℝ → ℝ) (s : ℂ) :
    fourier r (c • f) s = c • fourier r f s := by
  unfold fourier
  rw [← Complex.coe_smul, ← fourierC_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rfl

lemma fourier_add (r : Irr G)
    (hf : ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * f g x))
    (hh : ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * h g x)) :
    fourier r (f + h) s = fourier r f s + fourier r h s := by
  unfold fourier
  rw [← fourierC_add r hf hh]
  simp only [Pi.add_apply, Complex.ofReal_add]
  rfl

lemma fourier_add_center (r : Irr G)
    (hf : ∀ g, Integrable (f g)) (hh : ∀ g, Integrable (h g)) (y : ℝ) :
    fourier r (f + h) (center y) = fourier r f (center y) + fourier r h (center y) :=
  fourier_add r (fun g ↦ integrable_laplace_of_re_zero (hf g).ofReal (by simp))
    (fun g ↦ integrable_laplace_of_re_zero (hh g).ofReal (by simp))

lemma BVTest.fourier_add (hf : BVTest f) (hh : BVTest h) (r : Irr G) (s : ℂ) :
    fourier r (f + h) s = fourier r f s + fourier r h s :=
  P1.fourier_add r (hf.ofReal.cexp_mul _).integrable (hh.ofReal.cexp_mul _).integrable

lemma BVTest.fourier_sub (hf : BVTest f) (hh : BVTest h) (r : Irr G) (s : ℂ) :
    fourier r (f - h) s = fourier r f s - fourier r h s := by
  rw [sub_eq_add_neg, hf.fourier_add hh.neg, fourier_neg, sub_eq_add_neg]

lemma fourier_sum (r : Irr G) {ι : Type*} {S : Finset ι} {f : ι → G → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ g, Integrable (fun x : ℝ ↦ Complex.exp ((s - 1 / 2) * x) * f i g x)) :
    fourier r (∑ i ∈ S, f i) s = ∑ i ∈ S, fourier r (f i) s := by
  unfold fourier
  rw [← fourierC_sum r hf]
  apply congrArg (fun f ↦ fourierC r f s)
  ext g x
  simp

lemma BVTest.fourier_sum {ι : Type*} {S : Finset ι} {f : ι → G → ℝ → ℝ}
    (hf : ∀ i ∈ S, BVTest (f i)) (r : Irr G) (s : ℂ) :
    fourier r (∑ i ∈ S, f i) s = ∑ i ∈ S, fourier r (f i) s :=
  P1.fourier_sum r (fun i hi ↦ ((hf i hi).ofReal.cexp_mul _).integrable)

lemma fourier_single (r : Irr G) (g : G) (hf : ∀ a, a ≠ g → f a = 0) (s : ℂ) :
    fourier r f s =
      ((Nat.card G : ℂ)⁻¹ * laplace (fun x ↦ f g x) (s - 1 / 2)) • r.matrix (g⁻¹) :=
  fourierC_single r g (fun a ha ↦ by ext; simp [hf a ha]) s

open scoped Classical in
lemma fourier_constant (r : Irr G) (f : ℝ → ℝ) (s : ℂ) :
    fourier r (fun _ ↦ f) s =
      if r = 1 then laplace (fun x ↦ f x) (s - 1 / 2) • 1 else 0 :=
  fourierC_constant r _ s

lemma fourier_shift (r : Irr G) (f : G → ℝ → ℝ) (c : ℝ) (s : ℂ) :
    fourier r (fun g x ↦ f g (x - c)) s =
      Complex.exp ((s - 1 / 2) * c) • fourier r f s :=
  fourierC_shift r (fun g x ↦ f g x) c s

lemma fourier_left (r : Irr G) (f : G → ℝ → ℝ) (a : G) (s : ℂ) :
    fourier r (fun g ↦ f (a * g)) s = fourier r f s * r.matrix a :=
  fourierC_left r (fun g x ↦ f g x) a s

lemma fourier_right (r : Irr G) (f : G → ℝ → ℝ) (a : G) (s : ℂ) :
    fourier r (fun g ↦ f (g * a)) s = r.matrix a * fourier r f s :=
  fourierC_right r (fun g x ↦ f g x) a s

lemma fourier_reflect (r : Irr G) (f : G → ℝ → ℝ) (s : ℂ) :
    fourier r (fun g x ↦ f g⁻¹ (-x)) s = (fourier r f (1 - conj s))ᴴ := by
  simpa [fourier] using fourierC_reflect r (fun g x ↦ f g x) s

lemma fourier_one [Fintype G] (f : G → ℝ → ℝ) (s : ℂ) :
    fourier 1 f s =
      ((Nat.card G : ℂ)⁻¹ * ∑ g, laplace (fun x ↦ f g x) (s - 1 / 2)) • 1 :=
  fourierC_one _ s

lemma fourier_one_eq_mass (f : G → ℝ → ℝ) (a : ℝ) :
    fourier 1 f a = (mass f (a - 1 / 2) : ℂ) • 1 := by
  let := Fintype.ofFinite G
  rw [fourier_one, show (a : ℂ) - 1 / 2 = (↑(a - 1 / 2) : ℂ) by simp]
  simp only [laplace_ofReal, mass_def, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]

lemma fourier_pair_star (r : Irr G) (f h : G → ℝ → ℝ) (s w : ℂ) :
    (fourier (star r) f (conj s) * (fourier (star r) h (conj w))ᴴ).trace =
      conj ((fourier r f s * (fourier r h w)ᴴ).trace) := by
  have hz (z : ℂ) : conj z - 1 / 2 = conj (z - 1 / 2) := by simp [map_ofNat]
  simp only [fourier, fourierC, hz, laplace_ofReal_conj, ← Irr.star_pairing]

end Real

/-! ## Analyticity -/

open scoped Matrix.Norms.Frobenius

lemma analyticAt_fourierC (r : Irr G) {f : G → ℝ → ℂ} {s : ℂ}
    (hf : ∀ g, AnalyticAt ℂ (laplace (f g)) (s - 1 / 2)) :
    AnalyticAt ℂ (fourierC r f) s := by
  let := Fintype.ofFinite G
  unfold fourierC
  simp only [Irr.fourier_apply]
  exact analyticAt_const.fun_smul <| Finset.analyticAt_fun_sum _ fun g _ ↦
    ((hf g).comp (f := fun z ↦ z - 1 / 2) (analyticAt_id.sub analyticAt_const)).fun_smul analyticAt_const

lemma iteratedDeriv_fourierC (r : Irr G) {f : G → ℝ → ℂ} {s : ℂ}
    (hf : ∀ g, AnalyticAt ℂ (laplace (f g)) (s - 1 / 2)) (k : ℕ) :
    iteratedDeriv k (fourierC r f) s =
      r.fourier (fun g ↦ iteratedDeriv k (laplace (f g)) (s - 1 / 2)) := by
  let := Fintype.ofFinite G
  have hc (g) : ContDiffAt ℂ k (fun z ↦ laplace (f g) (z - 1 / 2)) s :=
    ((hf g).comp (f := fun z ↦ z - 1 / 2) (analyticAt_id.sub analyticAt_const)).contDiffAt
  unfold fourierC
  simp only [Irr.fourier_apply]
  rw [iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_fun_sum (fun g _ ↦ (hc g).fun_smul contDiffAt_const)]
  simp only [iteratedDeriv_smul_const (hc _), iteratedDeriv_comp_sub_const]

namespace BVTest

lemma analyticAt_laplace {J : Type*} {f : J → ℝ → ℂ} (hf : BVTest f) (j : J) (s : ℂ) :
    AnalyticAt ℂ (laplace (f j)) s := by
  exact P1.analyticAt_laplace (.of_forall fun w ↦ (hf.cexp_mul w).integrable j)

lemma analyticAt_fourierC {f : G → ℝ → ℂ} (hf : BVTest f) (r : Irr G) (s : ℂ) :
    AnalyticAt ℂ (fourierC r f) s :=
  P1.analyticAt_fourierC r (fun g ↦ hf.analyticAt_laplace g _)

variable {f : G → ℝ → ℝ}

lemma analyticAt_fourier (hf : BVTest f) (r : Irr G) (s : ℂ) :
    AnalyticAt ℂ (fourier r f) s :=
  hf.ofReal.analyticAt_fourierC r s

lemma differentiable_fourier (hf : BVTest f) (r : Irr G) :
    Differentiable ℂ (fourier r f) :=
  fun s ↦ (hf.analyticAt_fourier r s).differentiableAt

lemma continuous_fourier_center (hf : BVTest f) (r : Irr G) :
    Continuous (fun y : ℝ ↦ fourier r f (center y)) :=
  (hf.differentiable_fourier r).continuous.comp
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))

end BVTest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
