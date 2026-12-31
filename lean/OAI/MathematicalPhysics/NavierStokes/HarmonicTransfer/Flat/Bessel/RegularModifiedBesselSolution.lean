module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Definition
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField Filter Set
open scoped Topology

variable [Scale]

namespace Bessel

/-! ## Semicircle moments -/

section

theorem den_pos (t : 𝓡) : 0 < 1 + t^2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

def weight (l : ℕ) (t : 𝓡) : 𝓡 := s t ^ (2 * l) / (1 + t^2)
def moment (l : ℕ) (f : 𝓡 → 𝓡) : 𝓡 :=
  intervalIntegral (-1) 1 fun t => f t * weight l t

theorem weight_succ (l : ℕ) (t : 𝓡) :
    weight (l + 1) t = s t ^ 2 * weight l t := by
  rw [weight, weight, Nat.mul_add, Nat.mul_one, pow_add, mul_comm (_ ^ _) (_ ^ _), mul_div_assoc]

theorem weight_nonneg (l : ℕ) (t : 𝓡) : 0 ≤ weight l t := by
  rw [weight, pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) (den_pos _).le

theorem der_c (t : 𝓡) :
    HasDerivAt c (2 * s t / (1 + t^2)) t := by
  have h := hasDerivAt_id' t
  apply ((h.const_mul 2).div ((h.fun_pow 2).const_add 1) (den_pos _).ne').congr_deriv
  unfold s
  push_cast
  have := (den_pos t).ne'
  field_simp
  ring

theorem der_s (t : 𝓡) :
    HasDerivAt s (- (2 * c t / (1 + t^2))) t := by
  have h := (hasDerivAt_id' t).fun_pow 2
  apply ((h.const_sub 1).div (h.const_add 1) (den_pos _).ne').congr_deriv
  unfold c
  push_cast
  have := (den_pos t).ne'
  field_simp
  ring

theorem circle (t : 𝓡) : c t ^ 2 + s t ^ 2 = 1 := by
  unfold c s
  have := (den_pos t).ne'
  field_simp
  ring

theorem one_sub_c (t : 𝓡) :
    1 - c t = (1 - t)^2 / (1 + t^2) := by
  unfold c
  have := (den_pos t).ne'
  field_simp
  ring

theorem c_le (t : 𝓡) : c t ≤ 1 := by
  rw [← sub_nonneg, one_sub_c]
  exact div_nonneg (sq_nonneg _) (den_pos _).le

@[simp] theorem s_one : s 1 = 0 := by simp [s]
@[simp] theorem s_neg_one : s (-1) = 0 := by simp [s]

theorem regular_c : Regular c :=
  ((RegularOn.const 2).mul RegularOn.id).div ((RegularOn.const 1).add (RegularOn.id.pow 2))
    (fun _ _ => (den_pos _).ne')

theorem regular_s : Regular s :=
  ((RegularOn.const 1).sub (RegularOn.id.pow 2)).div ((RegularOn.const 1).add (RegularOn.id.pow 2))
    (fun _ _ => (den_pos _).ne')

theorem regular_weight (l : ℕ) : Regular (weight l) :=
  (regular_s.pow _).div ((RegularOn.const 1).add (RegularOn.id.pow 2))
    (fun _ _ => (den_pos _).ne')

variable {f g : 𝓡 → 𝓡}

theorem functional (l : ℕ) : IsNIFunctional univ (moment l) where
  congr h := congrArg _ (funext fun _ => h trivial)
  smul hf a := by
    simpa only [moment, smul_eq_mul, mul_assoc] using
      intervalIntegral_smul ((hf.mul (regular_weight l).ni).mono (subset_univ (uIcc (-1) 1))) a
  add hf hg := by
    simp only [moment, add_mul]
    exact intervalIntegral_add ((hf.mul (regular_weight l).ni).mono (subset_univ _))
      ((hg.mul (regular_weight l).ni).mono (subset_univ _))
  ni {_ _ _ S f} hf := NearlyInternalOn.intervalIntegral_const (F := fun p t => f p t * weight l t)
    ((hf.mono (fun _ hp => ⟨hp.1, trivial⟩)).mul
      ((regular_weight l).ni.comp NearlyInternalOn.id.snd (mapsTo_univ _ _)))

theorem moment_const_mul (l : ℕ) (a : 𝓡) (hf : NearlyInternal f) :
    moment l (fun t => a * f t) = a * moment l f :=
  (functional l).smul hf a

theorem moment_s_sq (l : ℕ) (f : 𝓡 → 𝓡) :
    moment l (fun t => s t ^ 2 * f t) = moment (l + 1) f := by
  simp only [moment, weight_succ, mul_assoc]
  simp only [mul_left_comm]

theorem moment_c_sq (l : ℕ) (hf : NearlyInternal f) :
    moment l (fun t => c t ^ 2 * f t) = moment l f - moment (l + 1) f := by
  have h t : c t ^ 2 = 1 - s t ^ 2 := eq_sub_of_add_eq (circle _)
  simp only [h, sub_mul, one_mul, (functional l).sub hf ((regular_s.ni.pow 2).mul hf), moment_s_sq]

/-- Integration by parts with a function of c and its derivative.
Boundary term vanishes because s vanishes. -/
theorem moment_c (l : ℕ) (hf : NearlyInternal f) (hg : NearlyInternal g)
    (hd : ∀ t, HasDerivAt f (g t * (2 * s t / (1 + t^2))) t) :
    (2 * l + 1 : 𝓡) * moment l (fun t => c t * f t) = moment (l + 1) g := by
  let F t := (1 / 2 : 𝓡) * f t * s t ^ (2 * l + 1)
  have hF : NearlyInternal F := ((NearlyInternalOn.const _).mul hf).mul (regular_s.ni.pow _)
  have hcf := regular_c.ni.mul hf
  rw [eq_comm, ← sub_eq_zero, ← moment_s_sq, ← moment_const_mul _ _ hcf,
    ← (functional _).sub ((regular_s.ni.pow 2).mul hg) ((NearlyInternalOn.const _).mul hcf), moment]
  refine (intervalIntegral_eq_sub
    (hF.mono (subset_univ _)) fun t _ => HasDerivAt.hasDerivWithinAt ?_).trans ?_
  · apply (((hd t).const_mul _).mul ((der_s t).fun_pow _)).congr_deriv
    rw [Nat.add_sub_cancel, weight]
    push_cast
    ring
  · simp [F]

end

/-!
## The exponential kernel

The real and imaginary regimes are treated together to provide
a regular extension through the axis, as a function of r².
Write e for the real part of the exponential and g for the real
part of the derivative with respect to c. Then ∂c e = g, ∂c g = q e,
∂q e = c g / (2 q) off q=0.
-/

section

def e (q b t : 𝓡) : 𝓡 :=
  cexp (csqrt q * c t - b) * ccos (csqrt (-q) * c t)

def g (q b t : 𝓡) : 𝓡 :=
  cexp (csqrt q * c t - b) *
    (csqrt q * ccos (csqrt (-q) * c t) - csqrt (-q) * csin (csqrt (-q) * c t))

theorem J_eq (l : ℕ) (q b : 𝓡) :
    J l q b = moment l (e q b) := by
  simp only [J, mul_div_assoc, moment, weight, e, ccos]

def domain : Set (𝓡 × 𝓡) := {p | ExpOK (csqrt p.1 - p.2)}

theorem open_dom : IsOpen domain := by
  refine isOpen_expOK.preimage ?_
  exact continuousOn_univ.mp (NearlyInternalOn.id.fst.csqrt.sub NearlyInternalOn.id.snd).continuousOn

variable {q b : 𝓡}

theorem exponent_le (q b t : 𝓡) :
    csqrt q * c t - b ≤ csqrt q - b :=
  sub_le_sub_right (mul_le_of_le_one_right (csqrt_nonneg q) (c_le t)) b

theorem exponent_ok (h : (q, b) ∈ domain) (t : 𝓡) :
    ExpOK (csqrt q * c t - b) :=
  ExpOK.mono h (exponent_le ..)

theorem ni_kernels {X : Type} {E : ℕ → Type} [Model X E] {S : Set X}
    {q b t : X → 𝓡} (hq : NearlyInternalOn q S)
      (hb : NearlyInternalOn b S) (ht : NearlyInternalOn t S)
    (h : ∀ x ∈ S, (q x, b x) ∈ domain) :
    NearlyInternalOn (fun x => e (q x) (b x) (t x)) S ∧
    NearlyInternalOn (fun x => g (q x) (b x) (t x)) S := by
  have hc := regular_c.ni.comp ht (mapsTo_univ _ _)
  have hx := ((hq.csqrt.mul hc).sub hb).cexp (fun x hx => exponent_ok (h x hx) _)
  have hy := hq.neg.csqrt.mul hc
  exact ⟨hx.mul hy.ccos, hx.mul ((hq.csqrt.mul hy.ccos).sub (hq.neg.csqrt.mul hy.csin))⟩

theorem ni_e (h : (q, b) ∈ domain) : NearlyInternal (e q b) :=
  (ni_kernels (.const q) (.const b) .id fun _ _ => h).1

theorem ni_g (h : (q, b) ∈ domain) : NearlyInternal (g q b) :=
  (ni_kernels (.const q) (.const b) .id fun _ _ => h).2

theorem sqrt_eq_zero (hq : q ≤ 0) : csqrt q = 0 :=
  le_antisymm ((csqrt_le_csqrt hq).trans_eq csqrt_zero) (csqrt_nonneg _)

private theorem der_sqrt (hq : q ≠ 0) :
    HasDerivAt csqrt ((2 * q)⁻¹ * csqrt q) q := by
  rcases hq.lt_or_gt with h | h
  · rw [sqrt_eq_zero h.le, mul_zero]
    refine (hasDerivAt_const q 0).congr_of_eventuallyEq ?_
    exact (gt_mem_nhds h).mono fun x hx => sqrt_eq_zero (le_of_lt hx)
  · refine (hasDerivAt_csqrt h).congr_deriv ?_
    have := (csqrt_pos.mpr h).ne'
    field_simp
    exact (sq_csqrt h.le).symm

theorem der_q_e (h : (q, b) ∈ domain) (hq : q ≠ 0) (t : 𝓡) :
    HasDerivAt (fun x => e x b t) ((2 * q)⁻¹ * (c t * g q b t)) q := by
  have hx := (hasDerivAt_cexp (exponent_ok h t)).comp q
    (((der_sqrt hq).mul_const (c t)).sub_const b)
  have hy := (hasDerivAt_ccos _).comp q
    (((der_sqrt (neg_ne_zero.mpr hq)).comp q (hasDerivAt_id' q).neg).mul_const (c t))
  refine (hx.mul hy).congr_deriv ?_
  simp only [Function.comp_apply, mul_neg, inv_neg, g]
  ring

theorem e_of_nonneg (hq : 0 ≤ q) (b t : 𝓡) :
    e q b t = cexp (csqrt q * c t - b) := by
  simp [e, sqrt_eq_zero (neg_nonpos.mpr hq)]

theorem g_of_nonneg (hq : 0 ≤ q) (b t : 𝓡) :
    g q b t = csqrt q * e q b t := by
  simp [g, e_of_nonneg hq, sqrt_eq_zero (neg_nonpos.mpr hq), mul_comm]

theorem der_t_e (h : (q, b) ∈ domain) (t : 𝓡) :
    HasDerivAt (e q b) (g q b t * (2 * s t / (1 + t^2))) t := by
  have hx := (hasDerivAt_cexp (exponent_ok h t)).comp t
    (((der_c t).const_mul (csqrt q)).sub_const b)
  have hy := (hasDerivAt_ccos _).comp t ((der_c t).const_mul (csqrt (-q)))
  refine (hx.mul hy).congr_deriv ?_
  simp only [Function.comp_apply, g]
  ring

theorem der_t_g (h : (q, b) ∈ domain) (t : 𝓡) :
    HasDerivAt (g q b) (q * e q b t * (2 * s t / (1 + t^2))) t := by
  rcases le_total 0 q with hq | hq
  · rw [show g q b = _ from funext (g_of_nonneg hq b)]
    refine ((der_t_e h t).const_mul (csqrt q)).congr_deriv ?_
    rw [g_of_nonneg hq, ← mul_assoc, ← mul_assoc, ← sq, sq_csqrt hq]
  · unfold g e
    simp only [sqrt_eq_zero hq, zero_mul, zero_sub]
    have hy := (hasDerivAt_csin _).comp t ((der_c t).const_mul (csqrt (-q)))
    refine ((hy.const_mul _).neg.const_mul _).congr_deriv ?_
    rw [mul_left_comm (csqrt _) (ccos _), ← mul_assoc (csqrt _), ← sq,
      sq_csqrt (neg_nonneg.mpr hq)]
    ring

theorem odd_pos (l : ℕ) : 0 < (2 * l + 1 : 𝓡) := by positivity

theorem moment_c_e (l : ℕ) (h : (q, b) ∈ domain) :
    (2 * l + 1 : 𝓡) * moment l (fun t => c t * e q b t) =
      moment (l + 1) (g q b) :=
  moment_c l (ni_e h) (ni_g h) (der_t_e h)

theorem moment_c_g (l : ℕ) (h : (q, b) ∈ domain) :
    moment l (fun t => c t * g q b t) =
      q * J (l + 1) q b / (2 * l + 1 : 𝓡) := by
  rw [eq_div_iff (odd_pos _).ne', mul_comm, J_eq, ← moment_const_mul _ _ (ni_e h)]
  exact moment_c l (ni_g h) ((NearlyInternalOn.const _).mul (ni_e h)) (der_t_g h)

/-- Two integrations by parts on the circle. -/
theorem recurrence (l : ℕ) (h : (q, b) ∈ domain) :
    (2 * l + 1 : 𝓡) * (J l q b - J (l + 1) q b) =
      J (l + 1) q b + q * J (l + 2) q b / (2 * ((l + 1 : ℕ) : 𝓡) + 1) := by
  rw [← moment_c_g (l + 1) h, J_eq, J_eq, ← (functional _).add (ni_e h)
    (regular_c.ni.mul (ni_g h)), ← moment_c_sq _ (ni_e h)]
  simp only [sq, mul_assoc]
  refine moment_c l (regular_c.ni.mul (ni_e h))
    ((ni_e h).add (regular_c.ni.mul (ni_g h))) fun t => ?_
  refine ((der_c t).mul (der_t_e h t)).congr_deriv ?_
  ring

theorem shift (l : ℕ) (h : (q, b) ∈ domain) {b' : 𝓡} (hb : ExpOK (b - b')) :
    J l q b' = cexp (b - b') * J l q b := by
  rw [J_eq, J_eq, ← moment_const_mul _ _ (ni_e h)]
  refine congrArg (moment l) (funext fun t => ?_)
  rw [e, e, ← mul_assoc, ← cexp_add hb (exponent_ok h t)]
  rw [add_comm, ← add_sub_assoc, sub_add_cancel]

end

/-!
## Differentiability with respect to squared argument
-/

section

private theorem removable {f f' : 𝓡 → 𝓡} {S : Set 𝓡} {x : 𝓡}
    (hf : NearlyInternalOn f S) (hf' : NearlyInternalOn f' S) (hx : S ∈ 𝓝 x)
    (hd : ∀ y ∈ S, y ≠ x → HasDerivAt f (f' y) y) :
    HasDerivAt f (f' x) x := by
  obtain ⟨a, b, hi, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx
  have hn := isOpen_Ioo.mem_nhds hi
  have ht := (hasDerivWithinAt_intervalIntegral ordConnected_Ioo (hf'.mono hs) hi hi).hasDerivAt hn
  refine (ht.add_const (f x)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  have h := (ordConnected_Ioo.uIcc_subset hi hy).trans hs
  refine (eq_sub_iff_add_eq.mp ((hf'.mono h).intervalIntegral_eq_sub (hf.mono h) fun z hz =>
    hd _ (h (uIoo_subset_uIcc_self hz)) ?_)).symm
  rintro rfl
  exact left_notMem_uIoo hz

open ContinuousLinearMap in
private theorem der_moment (l : ℕ) {S : Set 𝓡} {f f' : 𝓡 → 𝓡 → 𝓡}
    (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ))
    (hf' : NearlyInternalOn (Function.uncurry f') (S ×ˢ univ))
    (hd : ∀ x ∈ S, ∀ t, HasDerivAt (fun y => f y t) (f' x t) x)
    (hs : IsOpen S) {x : 𝓡} (hx : x ∈ S) :
    HasDerivAt (fun y => moment l (f y)) (moment l (f' x)) x := by
  obtain ⟨L, hL, heq⟩ := (functional l).hasFDerivWithinAt
    (D := fun y t => toSpanSingleton 𝓡 (f' y t))
    (.of_isOpen hs) hf
    (fun y hy t _ => (hd y hy t).hasFDerivAt.hasFDerivWithinAt)
    (fun v => (NearlyInternalOn.const v).mul hf') hx
  refine (hL.hasFDerivAt (hs.mem_nhds hx)).hasDerivAt.congr_deriv ((heq 1).trans ?_)
  simp

def coef (l : ℕ) : 𝓡 := (2 * (2 * l + 1))⁻¹

theorem ni_J (l : ℕ) : NearlyInternalOn (fun p => J l p.1 p.2) domain := by
  simp only [J_eq]
  exact (functional l).ni
    (ni_kernels NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd
    (fun _ hp => hp.1)).1

variable {q b : 𝓡}

-- Off q=0 differentiate under the moment; integration by parts clears the pole.
private theorem der_nonzero (l : ℕ) (h : (q, b) ∈ domain) (hq : q ≠ 0) :
    HasDerivAt (fun x => J l x b) (coef l * J (l + 1) q b) q := by
  let S : Set 𝓡 := {x | (x, b) ∈ domain} ∩ {x | x ≠ 0}
  have hs : IsOpen S := (open_dom.preimage (continuous_id.prodMk continuous_const)).inter
    isClosed_singleton.isOpen_compl
  have hi := NearlyInternalOn.id (S := S ×ˢ (univ : Set 𝓡))
  obtain ⟨he, hg⟩ := ni_kernels hi.fst (.const b) hi.snd fun _ hp => hp.1.1
  have hc := regular_c.ni.comp hi.snd (mapsTo_univ _ _)
  have hv := ((NearlyInternalOn.const 2).mul hi.fst).inv (fun _ hp => mul_ne_zero two_ne_zero hp.1.2)
  have hd := der_moment l (f := fun x => e x b) (f' := fun x t => (2 * x)⁻¹ * (c t * g x b t))
    he (hv.mul (hc.mul hg)) (fun x hx t => der_q_e hx.1 hx.2 t) hs (x := q) ⟨h, hq⟩
  simp only [← J_eq, moment_const_mul l _ (regular_c.ni.mul (ni_g h)), moment_c_g l h] at hd
  refine hd.congr_deriv ?_
  have := (odd_pos l).ne'
  unfold coef
  field_simp

theorem der_J (l : ℕ) (h : (q, b) ∈ domain) :
    HasDerivAt (fun x => J l x b) (coef l * J (l + 1) q b) q := by
  by_cases hq : q = 0
  · subst q
    let S : Set 𝓡 := {x | (x, b) ∈ domain}
    have hi (l : ℕ) : NearlyInternalOn (fun x => J l x b) S :=
      ((ni_J l).comp ((NearlyInternalOn.id (S := S)).prod (.const b)) (fun _ hx => hx) : _)
    have hn : S ∈ 𝓝 0 :=
      (open_dom.preimage (continuous_id.prodMk continuous_const)).mem_nhds h
    exact removable (hi l) ((NearlyInternalOn.const _).mul (hi (l + 1))) hn fun _ => der_nonzero l
  · exact der_nonzero l h hq

theorem differential (l : ℕ) {p : 𝓡 × 𝓡} (h : p ∈ domain) :
    let f := fun x : 𝓡 × 𝓡 => J l x.1 x.2
    HasFDerivAt f (fderiv 𝓡 f p) p ∧
      ∀ v, fderiv 𝓡 f p v = (coef l * v.1) * J (l + 1) p.1 p.2 + -v.2 * J l p.1 p.2 := by
  intro f
  have hz : ExpOK (p.2 - p.2) := by simpa using ExpOK.zero
  have he := (hasDerivAt_cexp hz).comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := 𝓡) (p := p)).const_sub p.2)
  have hd := he.mul ((der_J l h).comp_hasFDerivAt p hasFDerivAt_fst)
  have e : f =ᶠ[𝓝 p] (fun x => cexp (p.2 - x.2) * J l x.1 p.2) := by
    filter_upwards [
      (continuous_fst.prodMk (continuous_const (y := p.2))).continuousAt.eventually
        (open_dom.mem_nhds h),
      (continuous_const.sub continuous_snd).continuousAt.eventually (isOpen_expOK.mem_nhds hz)]
      with x hx hz'
    exact shift l (q := x.1) (b := p.2) (b' := x.2) hx hz'
  have hf := hd.congr_of_eventuallyEq e
  rw [hf.fderiv]
  refine ⟨hf, fun v => ?_⟩
  change cexp (p.2 - p.2) * ((coef l * J _ _ _) * v.1) +
    J _ _ _ * (cexp (p.2 - p.2) * -v.2) = _
  rw [sub_self, cexp_zero]
  ring

end

/-!
## Regularity through zero
-/

section

theorem norm_odd (l : ℕ) : ‖(2 * l + 1 : 𝓡)‖ = 1 := by
  simpa using (norm_natCast_col (𝕜 := ℝ) (Nat.succ_ne_zero (2 * l)))

theorem norm_coef (l : ℕ) : ‖coef l‖ = 1 := by
  rw [coef, norm_inv, norm_mul, norm_odd, norm_ofNat_col, mul_one, inv_one]

-- For joint regularity, induct on order working with the whole family;
-- the first derivatives shift `l` by at most one.
open RegularUpToOn in
theorem reg_J (l : ℕ) : RegularOn (fun p => J l p.1 p.2) domain := by
  intro n
  induction n generalizing l with
  | zero => exact ni_J l
  | succ n ih =>
    refine ⟨ni_J l, _, fun p hp => (differential l hp).1.hasFDerivWithinAt, ?_⟩
    exact ((((const (coef l)).mul (fst.after snd)).mul (ih (l + 1)).first).add
      ((snd.after snd).neg.mul (ih l).first)).congr fun _ hp => (differential l hp.1).2 _

theorem cjet_J_of (l : ℕ) {p : 𝓡 × 𝓡} (hp : p ∈ domain)
    (n : ∀ l, ‖J l p.1 p.2‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun p => J l p.1 p.2) p 1 := by
  have hs := open_dom.mem_nhds hp
  have r l := (reg_J l).regAt hs
  have m a l := ((RegularAt.const a).mul (r l)).cdr
  refine ⟨r l, fun vs hv => ?_⟩
  induction vs using List.reverseRecOn generalizing l with
  | nil => exact n _
  | append_singleton vs v ih =>
    rw [List.forall_mem_append] at hv
    have hv' : ‖v‖ ≤ 1 := hv.2 v List.mem_cons_self
    have e : dirDerivWithin univ v (fun p => J l p.1 p.2) =ᶠ[𝓝 p] fun x =>
        (coef l * v.1) * J (l + 1) x.1 x.2 + -v.2 * J l x.1 x.2 := by
      filter_upwards [hs] with x hx
      rw [dirDerivWithin_univ]
      exact (differential l hx).2 v
    rw [cds_append, cds_singleton, cds_congr_nhds e,
      (m _ _).cds_add (m _ _), (r _).cdr.cds_const_mul, (r _).cdr.cds_const_mul]
    trop [hv', norm_coef l, ih (l + 1) hv.1, ih l hv.1]

end

/-! ## Soft frequency geometry -/

section

scoped notation "K[" x "]" => max 1 ‖x‖
scoped notation "H[" x "]" => (Real.sqrt (max 1 ‖x‖))⁻¹

theorem w_pos (k : 𝓡) : 0 < w k := csqrt_pos.mpr (den_pos k)

theorem sq_w (k : 𝓡) : w k ^ 2 = 1 + k^2 :=
  sq_csqrt (den_pos _).le

theorem one_le_w (k : 𝓡) : 1 ≤ w k :=
  calc
    _ = csqrt 1 := csqrt_one.symm
    _ ≤ _ := csqrt_le_csqrt (le_add_of_nonneg_right (sq_nonneg k))

theorem abs_le_w (k : 𝓡) : |k| ≤ w k :=
  calc
    _ = csqrt (k^2) := (csqrt_sq_eq_abs _).symm
    _ ≤ _ := csqrt_le_csqrt (le_add_of_nonneg_left zero_le_one)

theorem plus_pos (k : 𝓡) : 0 < w k + |k| :=
  add_pos_of_pos_of_nonneg (w_pos k) (abs_nonneg _)

theorem w_sub (k : 𝓡) : w k - |k| = (w k + |k|)⁻¹ := by
  rw [← one_div, eq_div_iff (plus_pos k).ne', mul_comm, ← sq_sub_sq, sq_abs, sq_w,
    add_sub_cancel_right]

theorem w_sub_le (k : 𝓡) : w k - |k| ≤ 1 := by
  rw [w_sub]
  exact inv_le_one_of_one_le₀ ((one_le_w k).trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem w_neg (k : 𝓡) : w (-k) = w k := by rw [w, w, neg_sq]

theorem regular_w : Regular w :=
  ((RegularOn.const 1).add (RegularOn.id.pow 2)).csqrt (fun k _ => den_pos k)

theorem norm_den (k : 𝓡) : ‖(1 + k^2)‖ = K[k] ^ 2 := by
  rw [norm_add_of_nonneg zero_le_one (sq_nonneg _)]
  trop []

@[scoped trop_rule]
theorem norm_w (k : 𝓡) : ‖w k‖ = K[k] := by
  rw [w, norm_csqrt (den_pos _).le, norm_den]
  trop []

theorem norm_plus (k : 𝓡) : ‖(w k + |k|)‖ = K[k] := by
  rw [norm_add_of_nonneg (w_pos k).le (abs_nonneg _), norm_w, norm_abs_eq_norm, max_eq_left]
  exact le_max_right _ _

theorem cjet_id (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (fun x => x) k K[k] :=
  JetBound.id (le_max_right _ _) (fun _ h => h)

theorem cjet_w (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} w k K[k] := by
  exact (((JetBound.const 1).add ((cjet_id k).pow 2)).csqrt (den_pos k)
    (by rw [norm_den]; trop [])).mono (norm_w k).le

theorem cjet_abs {k : 𝓡} (hk : k ≠ 0) :
    JetBound {v | ‖v‖ ≤ K[k]} (fun x => |x|) k K[k] := by
  rcases hk.lt_or_gt with h | h
  · exact (cjet_id k).neg.congr ((gt_mem_nhds h).mono fun _ hx => abs_of_neg hx)
  · exact (cjet_id k).congr ((lt_mem_nhds h).mono fun _ hx => abs_of_pos hx)

theorem cjet_w_sub {k : 𝓡} (hk : k ≠ 0) :
    JetBound {v | ‖v‖ ≤ K[k]} (fun x => w x - |x|) k K[k]⁻¹ := by
  simp only [w_sub]
  exact (((cjet_w k).add (cjet_abs hk)).mono (max_self K[k]).le).inv
    (plus_pos k).ne' (norm_plus k).ge

theorem dom_k (k : 𝓡) : (k^2, w k) ∈ domain :=
  ExpOK.of_nonpos (sub_nonpos.mpr ((csqrt_sq_eq_abs k).trans_le (abs_le_w k)))

/-- Expected size of j. -/
def A (l : ℕ) (k : 𝓡) : ℝ := H[k] ^ (2 * l) * H[k]

theorem A_pos (l : ℕ) (k : 𝓡) : 0 < A l k := by
  have h : 0 < H[k] := by trop []
  exact mul_pos (pow_pos h _) h

theorem A_succ (l : ℕ) (k : 𝓡) :
    A (l + 1) k = A l k / K[k] := by
  have h : H[k] ^ 2 = K[k]⁻¹ := by trop []
  rw [A, A, Nat.mul_add, Nat.mul_one, pow_add, h, div_eq_mul_inv, mul_right_comm]

theorem A_low (l : ℕ) {k : 𝓡} (hk : ‖k‖ ≤ 1) : A l k = 1 := by
  rw [A, max_eq_left hk, Real.sqrt_one, inv_one, one_pow, mul_one]

theorem A_congr (l : ℕ) {k k' : 𝓡} (h : K[k] = K[k']) :
    A l k = A l k' := by
  rw [A, A, h]

end

/-!
## Geometry and lower bound on angular integral
-/

section

theorem tnorm {t : 𝓡} (ht : t ∈ uIcc (-1) 1) : ‖t‖ ≤ 1 := by
  rw [uIcc_of_le (by tiny_linarith)] at ht
  apply (norm_abs_eq_norm t).symm.trans_le
  exact col_unit_le ⟨abs_nonneg _, abs_le.mpr ht⟩

theorem norm_den' {t : 𝓡} (ht : ‖t‖ ≤ 1) : ‖(1 + t^2)‖ = 1 := by
  rw [norm_den]
  trop [ht]

theorem norm_one_sub_c {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    ‖(1 - c t)‖ = ‖(1 - t)‖ ^ 2 := by
  rw [one_sub_c, norm_div, norm_pow, norm_den' ht, div_one]

theorem norm_s {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    ‖s t‖ = ‖(1 + t)‖ * ‖(1 - t)‖ := by
  have h : 1 - t^2 = (1 + t) * (1 - t) := by rw [← sq_sub_sq, one_pow]
  rw [s, h, norm_div, norm_mul, norm_den' ht, div_one]

theorem norm_s_le {t : 𝓡} (ht : ‖t‖ ≤ 1) : ‖s t‖ ≤ ‖(1 - t)‖ := by
  rw [norm_s ht]
  trop [ht]

theorem norm_weight (l : ℕ) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    ‖weight l t‖ = ‖s t‖ ^ (2 * l) := by
  rw [weight, norm_div, norm_pow, norm_den' ht, div_one]

theorem norm_exp_fixed (x : ℝ) : ‖cexp (fixed x)‖ = 1 := by
  rw [cexp_fixed, norm_fixed (Real.exp_pos _).ne']

theorem j_eq (l : ℕ) (k : 𝓡) : j l k = moment l (e (k^2) (w k)) :=
  J_eq ..

/-- Exponent loss, including the quadratic falloff from the peak. -/
def loss (k t : 𝓡) : 𝓡 :=
  (w k - |k|) + |k| * (1 - c t)

theorem loss_nonneg (k t : 𝓡) : 0 ≤ loss k t :=
  add_nonneg (sub_nonneg.mpr (abs_le_w k))
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (c_le _)))

theorem e_k (k t : 𝓡) :
    e (k^2) (w k) t = cexp (-loss k t) := by
  rw [e_of_nonneg (sq_nonneg k), csqrt_sq_eq_abs, loss]
  congr 1
  ring

theorem e_k_nonneg (k t : 𝓡) : 0 ≤ e (k^2) (w k) t :=
  (e_k k t).symm ▸ cexp_nonneg _

private theorem loss_small {k t d : 𝓡} (hd : w k * d^2 = 1)
    (h : 0 ≤ 1 - t) (hle : 1 - t ≤ d) :
    loss k t ≤ 2 := by
  have hsq : 1 - c t ≤ d^2 := by
    rw [one_sub_c]
    refine le_trans (div_le_self (sq_nonneg _) ?_) (pow_le_pow_left₀ h hle 2)
    tiny_linarith only [sq_nonneg t]
  have hm := mul_le_mul (abs_le_w k) hsq (sub_nonneg.mpr (c_le t)) (w_pos k).le
  rw [hd] at hm
  rw [loss]
  tiny_linarith only [w_sub_le k, hm]

private theorem e_unit {k t : 𝓡} (h : loss k t ≤ 2) :
    ‖e (k^2) (w k) t‖ = 1 := by
  rw [e_k]
  have h0 : -loss k t ≤ 0 := neg_nonpos.mpr (loss_nonneg ..)
  refine le_antisymm (norm_cexp_le h0) ((norm_exp_fixed (-2)).symm.trans_le
    (norm_cexp_mono (.of_nonpos h0) ?_))
  have : fixed (2 : ℝ) = 2 := by simpa using fixed_natCast (𝕜 := ℝ) 2
  rwa [fixed_neg, this, neg_le_neg_iff]

private theorem get_width (k : 𝓡) :
    ∃ d : 𝓡, 0 < d ∧ d ≤ 1 ∧ w k * d^2 = 1 ∧ ‖d‖ = H[k] := by
  refine ⟨(csqrt (w k))⁻¹, inv_pos.mpr (csqrt_pos.mpr (w_pos k)), ?_, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ (csqrt_one.symm.trans_le (csqrt_le_csqrt (one_le_w k)))
  · rw [inv_pow, sq_csqrt (w_pos k).le, mul_inv_cancel₀ (w_pos k).ne']
  · rw [norm_inv, norm_csqrt (w_pos k).le, norm_w]

private theorem j_ni (l : ℕ) (k : 𝓡) :
    NearlyInternalOn (fun t => e (k^2) (w k) t * weight l t) (Icc (-1) 1) :=
  ((ni_e (dom_k k)).mul (regular_weight l).ni).mono (subset_univ _)

private theorem j_kernel_nonneg (l : ℕ) (k : 𝓡) (t) (_ht : t ∈ Icc (-1) 1) :
    0 ≤ e (k^2) (w k) t * weight l t :=
  mul_nonneg (e_k_nonneg k t) (weight_nonneg l t)

theorem lower_j (l : ℕ) (k : 𝓡) : A l k ≤ ‖j l k‖ := by
  obtain ⟨d, hd, hd', he, hdn⟩ := get_width k
  -- On a window just inside t=1, both exponential and weight are large enough.
  have len : ‖1 - d / 2 - (1 - d)‖ = H[k] := by
    rw [show 1 - d / 2 - (1 - d) = d / 2 by tiny_linarith only]
    trop [hdn]
  rw [j_eq, moment, A, mul_comm]
  nth_rw 1 [← len]
  refine (j_ni l k).norm_intervalIntegral_rect (j_kernel_nonneg l k)
    (by tiny_linarith only [hd']) (by tiny_linarith only [hd]) (by tiny_linarith only [hd]) ?_
  intro t ht
  have ht0 : 0 ≤ t := by tiny_linarith only [ht.1, hd']
  have ht1 : t ≤ 1 := by tiny_linarith only [ht.2, hd]
  have htn := col_unit_le ⟨ht0, ht1⟩
  have hu := e_unit (loss_small he (sub_nonneg.mpr ht1) (by tiny_linarith only [ht.1]))
  have hn : H[k] ≤ ‖(1 - t)‖ := by
    have hm : d / 2 ≤ 1 - t := by tiny_linarith only [ht.2]
    trop [norm_mono (by tiny_linarith only [hd]) hm, hdn]
  rw [norm_mul, hu, one_mul, norm_weight l htn, norm_s htn,
    norm_add_of_nonneg zero_le_one ht0, norm_one, max_eq_left htn, one_mul]
  exact pow_le_pow_left₀ (by trop []) hn _

theorem j_ne (l : ℕ) (k : 𝓡) : j l k ≠ 0 :=
  norm_pos_iff.mp ((A_pos l k).trans_le (lower_j l k))

theorem j_pos (l : ℕ) (k : 𝓡) : 0 < j l k := by
  refine lt_of_le_of_ne ?_ (j_ne l k).symm
  rw [j_eq, moment]
  exact intervalIntegral_nonneg (by tiny_linarith) (j_ni l k) (j_kernel_nonneg l k)

end

/-!
## Sharp conormal estimates for the normalized regular solution
-/

section

/-- Endpoint-weighted norm bound through differentiation. -/
theorem cjet_intervalIntegral_center {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E] [FiniteDimensional 𝓡 X]
    {D S : Set X} {x : X} {a b : 𝓡} {B : ℝ}
    {f : X → 𝓡 → 𝓡}
    (hs : IsOpen S) (hx : x ∈ S)
    (hr : RegularOn (Function.uncurry f) (S ×ˢ uIcc a b)) (p : 𝓡)
    (hj : ∀ t ∈ uIcc a b, ∃ C, JetBound D (fun y => f y t) x C ∧ ‖t - p‖ * C ≤ B) :
    JetBound D (fun y => intervalIntegral a b (f y)) x B := by
  refine ⟨(hr.intervalIntegral_const_open hs).regAt (hs.mem_nhds hx), fun vs hv => ?_⟩
  rw [hr.cds_intervalIntegral_const_open hs hx]
  refine norm_intervalIntegral_le_of_center
    ((hr.sliceCds_left_prod hs vs).ni.holdLeft hx) p fun t ht => ?_
  obtain ⟨C, hc, hl⟩ := hj t ht
  exact le_trans (mul_le_mul_of_nonneg_left (hc.bound vs hv) (norm_nonneg _)) hl

variable {q b k : 𝓡} {x : ℝ}

theorem dom_of_small (h : csqrt q - b ≤ fixed x) : (q, b) ∈ domain :=
  (ExpOK.fixed _).mono h

theorem norm_J (l : ℕ) (h : csqrt q - b ≤ fixed x) : ‖J l q b‖ ≤ 1 := by
  rw [J_eq, moment]
  have hf := (ni_e (dom_of_small h)).mul (regular_weight l).ni
  refine (norm_intervalIntegral_le (A := 1) (hf.mono (subset_univ _)) ?_).trans (by trop [])
  intro t ht
  have he := (norm_cexp_mono (.fixed _) ((exponent_le q b t).trans h)).trans_eq (norm_exp_fixed _)
  have hn := tnorm ht
  rw [norm_mul, e, norm_mul, norm_weight l hn]
  have hs : ‖s t‖ ≤ 1 := by trop [hn, norm_s_le hn]
  have hc := norm_ccos_le_one (csqrt (-q) * c t)
  have hp := pow_le_one₀ (norm_nonneg _) hs (n := 2 * l)
  trop [he, hc, hp]

theorem cjet_J (l : ℕ) (h : csqrt q - b ≤ fixed x) :
    JetBound {v | ‖v‖ ≤ 1} (fun p => J l p.1 p.2) (q, b) 1 :=
  cjet_J_of l (dom_of_small h) (fun _ => norm_J _ h)

theorem regular_j (l : ℕ) : Regular (j l) := by
  unfold j
  exact ((reg_J l).comp ((RegularOn.id.pow 2).prod regular_w) (fun _ _ => dom_k _) : _)

theorem j_neg (l : ℕ) (k : 𝓡) : j l (-k) = j l k := by
  rw [j, j, neg_sq, w_neg]

private theorem reg_exp :
    RegularOn (fun p : 𝓡 × 𝓡 => e (p.1^2) (w p.1) p.2) ({k | k ≠ 0} ×ˢ univ) := by
  have hi := RegularOn.id (S := {k : 𝓡 | k ≠ 0} ×ˢ (univ : Set 𝓡))
  have ha := (hi.fst.pow 2).csqrt fun _ hp => sq_pos_of_ne_zero hp.1
  have hc := regular_c.comp hi.snd (mapsTo_univ _ _)
  have hw := regular_w.comp hi.fst (mapsTo_univ _ _)
  simp only [e_of_nonneg (sq_nonneg _)]
  exact (((ha.mul hc).sub hw).cexp fun _ _ => exponent_ok (dom_k _) _ : _)

private theorem norm_loss (k t : 𝓡) :
    ‖loss k t‖ =
      max K[k]⁻¹ (‖k‖ * ‖(1 - c t)‖) := by
  rw [loss, norm_add_of_nonneg (sub_nonneg.mpr (abs_le_w _))
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (c_le _))), w_sub, norm_inv, norm_plus,
    norm_mul, norm_abs_eq_norm]

private theorem cjet_exp (hk : 1 < ‖k‖) (t : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (fun x => e (x^2) (w x) t) k ‖cexp (-loss k t)‖ := by
  simp only [e_k]
  have hn : k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hk)
  refine ((cjet_w_sub hn).add ((cjet_abs hn).mul (JetBound.const _))).neg.cexp'
    (.of_nonpos (neg_nonpos.mpr (loss_nonneg k t))) ?_
  rw [norm_neg]
  change _ ≤ max 1 ‖loss k t‖
  rw [norm_loss, max_eq_right hk.le]
  exact le_max_right _ _

private theorem weighted (l : ℕ) (hk : 1 < ‖k‖) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    ‖(t - 1)‖ * (‖cexp (-loss k t)‖ * ‖weight l t‖) ≤ A l k := by
  have hp := loss_nonneg k t
  have he := norm_cexp_le (neg_nonpos.mpr hp)
  by_cases h : cexp (-loss k t) = 0
  · rw [h, norm_zero, zero_mul, mul_zero]
    exact (A_pos l k).le
  have ho : ExpOK (loss k t) := by
    simpa only [neg_neg] using (cexp_ne_zero_iff (.of_nonpos (neg_nonpos.mpr hp))).mp h
  have ht' : ‖(1 - t)‖ ≤ H[k] := by
    have h' := ho.norm_le hp
    rw [norm_loss, norm_one_sub_c ht] at h'
    trop [h', hk]
  rw [A, norm_weight _ ht, norm_sub_rev]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ((norm_s_le ht).trans ht') (2 * l)
  have hpos : 0 ≤ ‖s t‖ ^ (2 * l) := pow_nonneg (norm_nonneg _) _
  trop [he, ht', hs, hpos]

/-- Conormal estimate, with Laplace width w^(-1/2). -/
theorem cjet_j (l : ℕ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (j l) k (A l k) := by
  rcases le_or_gt ‖k‖ 1 with hk | hk
  · rw [A_low l hk]
    have ho : csqrt (k^2) - w k ≤ fixed (0 : ℝ) := by
      rw [fixed_zero, sub_nonpos, csqrt_sq_eq_abs]
      exact abs_le_w _
    have hp := ((cjet_id k).pow 2).prod (cjet_w k)
    exact ((cjet_J l ho).comp_ball (f := fun x => (x^2, w x)) (x := k)
      (hp.mono (B := 1) (by rw [max_eq_left hk, one_pow, max_self])) : _)
  · have hs : IsOpen {k : 𝓡 | k ≠ 0} := isClosed_singleton.isOpen_compl
    rw [funext (j_eq l)]
    unfold moment
    refine cjet_intervalIntegral_center (f := fun x t => e (x^2) (w x) t * weight l t)
      hs (norm_pos_iff.mp (zero_lt_one.trans hk)) ?_ 1 ?_
    · exact (reg_exp.mul ((regular_weight l).comp RegularOn.id.snd (mapsTo_univ _ _))).mono
        (fun _ hp => ⟨hp.1, trivial⟩)
    · exact fun t ht =>
        ⟨_, (cjet_exp hk t).mul (JetBound.const _), weighted l hk (tnorm ht)⟩

theorem norm_j (l : ℕ) (k : 𝓡) : ‖j l k‖ = A l k :=
  le_antisymm (cjet_j l k).norm (lower_j l k)

end

end Bessel

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
