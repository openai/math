module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps

/-!
# Diamond pulse: exact coherent kernel, plane integral, propagation estimates

Proof of `KernelAPI` and `ZoomAPI`. Cf. `Zoom` (ADS qquartic, qpack, qpackwall).

1. Spectral algebra for the kernel formula. Characteristic sine estimates.
2. Exact kernel identities by Gaussian integral and coherent resolution.
3. Consequences for the pulse: installation, bounds, support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Spectral algebra and estimates for `response`

Use the two eigenspaces of the spatial direction. Then `skyR` has eigenvalues
`denom` evaluated at the two characteristic half-angles. Importantly, they
have precise valuation given by the max of the cell size and the characteristic
sine (in absolute value). This gives:

* Algebra, including unitarity of `skyV`.
* Price estimates on `skyT`, `response`.
* Arc bounds: isotropic changes at cell scale, or independent changes adapted
  to the characteristic sines. This refinement at a front is the main reason
  to use the eigenspace formula rather than matrix bounds.

Cf. `Zoom`, `Kernel`.
-/

section
open ZoomCalc Matrix Pack KSpin
open scoped ComplexConjugate

section

variable [Zoom]

/-! ## Algebra -/

/-- Matrix specified by eigenvalues in the direction n. -/
def spec (n : KS2) (a b : KC) : CMat 2 :=
  ((a+b)/2) • (1 : CMat 2) + ((a-b)/2) • psigma n.1

lemma spec_same (n : KS2) (a : KC) : spec n a a = a • (1 : CMat 2) := by
  rw [spec, sub_self, zero_div, zero_smul, add_zero, add_self_div_two]

lemma one_spec (n : KS2) : (1 : CMat 2) = spec n 1 1 := by
  rw [spec_same, one_smul]

lemma add_spec (n : KS2) (a b c d : KC) :
    spec n a b + spec n c d = spec n (a+c) (b+d) := by
  unfold spec
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 2 <;> ring

lemma sub_spec (n : KS2) (a b c d : KC) :
    spec n a b - spec n c d = spec n (a-c) (b-d) :=
  sub_eq_iff_eq_add.mpr (by rw [add_spec, sub_add_cancel, sub_add_cancel])

lemma smul_spec (n : KS2) (x a b : KC) :
    x • spec n a b = spec n (x*a) (x*b) := by
  unfold spec
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

lemma psigma_self (n : KS2) : psigma n.1 * psigma n.1 = 1 := by
  have e : cross3 n.1 n.1 = 0 := by
    funext i; fin_cases i <;> simp [cross3, mul_comm]
  rw [psigma_mul, e, n.2, free_psigma.zero]
  simp

lemma mul_spec (n : KS2) (a b c d : KC) :
    spec n a b * spec n c d = spec n (a*c) (b*d) := by
  unfold spec
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, psigma_self, smul_smul]
  rw [add_comm (_ • psigma _) (_ • (1 : CMat 2)), add_add_add_comm,
    ← add_smul, ← add_smul]
  congr 2 <;> ring

lemma adj_spec (n : KS2) (a b : KC) :
    (spec n a b)ᴴ = spec n (conj a) (conj b) := by
  simp only [spec, conjTranspose_add, conjTranspose_smul, conjTranspose_one, KC.star_def,
    map_div₀, map_add, map_ofNat, map_sub, psigma_conjTranspose]

lemma trace_psigma (v : Fin 3 → K) : trace (psigma v) = 0 := by
  have h (i) : trace (pauli i) = 0 := by
    rw [trace_fin_two]
    fin_cases i
    · exact add_neg_cancel (1:KC)
    · exact add_zero 0
    · exact add_zero 0
  simp only [psigma, trace_sum, trace_smul, h, smul_zero, Finset.sum_const_zero]

lemma trace_spec (n : KS2) (a b : KC) : trace (spec n a b) = a+b := by
  rw [spec, trace_add, trace_smul, trace_smul, trace_psigma, trace_one]
  simp

lemma adjugate_two (m : CMat 2) : m.adjugate = (trace m) • (1 : CMat 2) - m := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp

lemma det_spec (n : KS2) (a b : KC) : (spec n a b).det = a*b := by
  have h := adjugate_mul (spec n a b)
  rw [adjugate_two, trace_spec, ← spec_same n, sub_spec,
    add_sub_cancel_left, add_sub_cancel_right, mul_spec, mul_comm b a, spec_same] at h
  simpa using congrArg (fun M => M 0 0) h.symm

lemma inv_spec (n : KS2) {a b : KC} (ha : a ≠ 0) (hb : b ≠ 0) :
    (spec n a b)⁻¹ = spec n a⁻¹ b⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [mul_spec, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, ← one_spec])

/-! ### The eigenvalues -/

def charQ (x : K) := KC.phase (-2*x)

def oblique (u x : K) : KC := (u:KC) * K.cos x + K.sin x * KC.I

def denom (u x : K) : KC := KC.phase (-x) * oblique u x

lemma ph_plus (x : K) :
    (KC.phase x + KC.phase (-x))/2 = K.cos x := by
  rw [div_eq_iff two_ne_zero]
  apply KC.ext <;>
    simp only [KC.add_re, KC.phase_re, K.cos_neg, KC.add_im, KC.phase_im, K.sin_neg,
      KC.mul_re, KC.mul_im, KC.ofK_re, KC.ofK_im] <;> simp [mul_two]

lemma ph_minus (x : K) :
    (KC.phase x - KC.phase (-x))/2 = K.sin x * KC.I := by
  rw [div_eq_iff two_ne_zero]
  apply KC.ext <;>
    simp only [KC.sub_re, KC.phase_re, K.cos_neg, KC.sub_im, KC.phase_im, K.sin_neg,
      KC.mul_re, KC.mul_im, KC.ofK_re, KC.ofK_im] <;> simp [mul_two]

lemma charQ_eq (x : K) :
    charQ x = KC.phase (-x) * KC.phase (-x) := by
  rw [← KC.phase_add, charQ]; congr 1; ring

lemma charQ_denom (u x : K) :
    (1+(u:KC))/2 + (((u:KC)-1)/2) * charQ x = denom u x := by
  have h : KC.phase (-x) * KC.phase x = 1 := by rw [← KC.phase_add, neg_add_cancel, KC.phase_zero]
  rw [denom, oblique, ← ph_minus, ← ph_plus, charQ_eq]
  linear_combination -((1+(u:KC))/2)*h

lemma oblique_im (u x : K) : (oblique u x).im = K.sin x := by simp [oblique]

lemma oblique_re (u x : K) : (oblique u x).re = u * K.cos x := by simp [oblique]

lemma oblique_recovery (u x : K) :
    (oblique u x).re * K.cos x + ((oblique u x).im * K.sin x) * u = u := by
  rw [oblique_im, oblique_re]
  linear_combination u * K.sin_sq_add_cos_sq x

lemma oblique_ne {u : K} (hu : u ≠ 0) (x : K) : oblique u x ≠ 0 := by
  intro h
  have e := oblique_recovery u x
  rw [h] at e
  exact hu (by simpa using e.symm)

lemma denom_ne {u : K} (hu : u ≠ 0) (x : K) : denom u x ≠ 0 :=
  mul_ne_zero (KC.phase_ne_zero _) (oblique_ne hu x)

def charV (u x : K) : KC := conj (oblique u x) / oblique u x

lemma charV_unit {u : K} (hu : u ≠ 0) (x : K) : conj (charV u x) * charV u x = 1 := by
  rw [charV, map_div₀, starRingEnd_self_apply, div_mul_div_comm,
    mul_comm (oblique u x), div_self]
  exact mul_ne_zero ((map_ne_zero_iff _ (starRingEnd KC).injective).mpr (oblique_ne hu x))
    (oblique_ne hu x)

lemma charQ_charV {u : K} (hu : u ≠ 0) (x : K) :
    (1 + charQ x) * ((u:KC) / denom u x) - 1 = charV u x := by
  rw [sub_eq_iff_eq_add, ← mul_div_assoc, div_eq_iff (denom_ne hu x), denom,
    mul_left_comm (charV u x + 1), add_mul (charV u x), one_mul, charV,
    div_mul_cancel₀ _ (oblique_ne hu x)]
  have e : conj (oblique u x) + oblique u x = ((u:KC) * K.cos x) * 2 := by
    rw [oblique, map_add, map_mul, map_mul, KC.conj_ofK, KC.conj_ofK, KC.conj_ofK, KC.conj_I]; ring
  rw [e, ← ph_plus, charQ_eq]
  have h : KC.phase (-x) * KC.phase x = 1 := by rw [← KC.phase_add, neg_add_cancel, KC.phase_zero]
  linear_combination -(u:KC)*h

lemma adj_qmat_polar (χ : K) (n : KS2) :
    (qmat (KS3.polar χ n).1)ᴴ = spec n (KC.phase χ) (KC.phase (-χ)) := by
  change ((↑(KS3.z _) : KC) • (1 : CMat 2) -
    KC.I • psigma (KS3.xyz (KS3.polar χ n)))ᴴ = _
  rw [spec, ph_plus, ph_minus, KS3.z_polar, KS3.xyz_polar,
    conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    KC.star_def, KC.conj_ofK, KC.star_def, KC.conj_I, psigma_conjTranspose,
    neg_smul, sub_neg_eq_add, psigma_smul, smul_smul, mul_comm KC.I]

lemma skyQ_spec (t χ : K) (n : KS2) :
    skyQ t (KS3.polar χ n) = spec n (charQ ((t-χ)/2)) (charQ ((t+χ)/2)) := by
  rw [skyQ, adj_qmat_polar, smul_spec, ← KC.phase_add, ← KC.phase_add]
  unfold charQ; congr 2 <;> ring

lemma skyR_spec (u t χ : K) (n : KS2) :
    skyR u t (KS3.polar χ n) = spec n (denom u ((t-χ)/2)) (denom u ((t+χ)/2)) := by
  rw [skyR, skyQ_spec, smul_spec, ← spec_same n, add_spec, charQ_denom, charQ_denom]

lemma det_skyR (u t χ : K) (n : KS2) :
    (skyR u t (KS3.polar χ n)).det = denom u ((t-χ)/2) * denom u ((t+χ)/2) := by
  rw [skyR_spec, det_spec]

lemma skyT_spec {u : K} (hu : u ≠ 0) (t χ : K) (n : KS2) :
    skyT u t (KS3.polar χ n) =
      spec n ((u:KC) / denom u ((t-χ)/2)) ((u:KC) / denom u ((t+χ)/2)) := by
  rw [skyT, skyR_spec, inv_spec _ (denom_ne hu _) (denom_ne hu _), smul_spec,
    ← div_eq_mul_inv, ← div_eq_mul_inv]

lemma skyV_spec {u : K} (hu : u ≠ 0) (t χ : K) (n : KS2) :
    skyV u t (KS3.polar χ n) = spec n (charV u ((t-χ)/2)) (charV u ((t+χ)/2)) := by
  rw [skyV, skyQ_spec, one_spec n, add_spec, skyT_spec hu, mul_spec, sub_spec,
    charQ_charV hu, charQ_charV hu]

lemma det_skyR_ne {u : K} (hu : u ≠ 0) (t : K) (r : KS3) : (skyR u t r).det ≠ 0 := by
  rw [← r.polar_chi, det_skyR]
  exact mul_ne_zero (denom_ne hu _) (denom_ne hu _)

lemma skyV_unit {u : K} (hu : u ≠ 0) (t : K) (r : KS3) : (skyV u t r)ᴴ * skyV u t r = 1 := by
  rw [← r.polar_chi, skyV_spec hu, adj_spec, mul_spec, charV_unit hu, charV_unit hu, ← one_spec]

end

/-! ## Price bounds -/

/- Small arithmetic helpers; L means left free of cost. -/

namespace Costs

variable {A R : Type} [Prices A] [Prices R] {p : ℝ}

lemma smulL [SMul R A] [PriceSMul R A] {r : R} {x : A}
    (h : Price 0 r) (g : Price p x) : Price p (r • x) :=
  (h.smul g).mono (zero_add p).ge

lemma smulR [SMul R A] [PriceSMul R A] {r : R} {x : A}
    (h : Price p r) (g : Price 0 x) : Price p (r • x) :=
  (h.smul g).mono (add_zero p).ge

lemma mulL [Mul A] [PriceMul A] {x y : A}
    (h : Price 0 x) (g : Price p y) : Price p (x * y) :=
  (h.mul g).mono (zero_add p).ge

lemma mulR [Mul A] [PriceMul A] {x y : A}
    (h : Price p x) (g : Price 0 y) : Price p (x * y) :=
  (h.mul g).mono (add_zero p).ge

lemma stepMul [Ring A] [PriceGroup A] [PriceMul A] {x y x₀ y₀ : A}
    (h : Price 0 x₀) (g : Price 0 y)
    (hx : Price p (x-x₀)) (hy : Price p (y-y₀)) : Price p (x*y-x₀*y₀) :=
  Price.sub_trans (b := x₀*y) (by rw [← sub_mul]; exact mulR hx g)
    (by rw [← mul_sub]; exact mulL h hy)

lemma stepSMul [Ring R] [AddCommGroup A] [Module R A] [PriceGroup A] [PriceSMul R A]
    {x x₀ : R} {y y₀ : A} (h : Price 0 x₀) (g : Price 0 y)
    (hx : Price p (x-x₀)) (hy : Price p (y-y₀)) : Price p (x • y-x₀ • y₀) :=
  Price.sub_trans (b := x₀ • y) (by rw [← sub_smul]; exact smulR hx g)
    (by rw [← smul_sub]; exact smulL h hy)

lemma stepExact [AddCommGroup A] [PriceGroup A] {x x₀ : A} {q : ℝ}
    (h : ExactPrice p x₀) (hx : Price q (x-x₀)) (hq : p < q) : ExactPrice p x := by
  simpa only [add_sub_cancel] using h.add (hx.high hq)

lemma halfK [Zoom] {x : K} (h : Price p x) : Price p (x/2) := by zprice [h]
lemma halfC [Zoom] {x : KC} (h : Price p x) : Price p (x/2) := by zprice [h]

end Costs
open Costs

variable [Zoom] {p : ℝ}

lemma price_spec (n : KS2) {a b : KC} (ha : Price p a) (hb : Price p b) :
    Price p (spec n a b) :=
  (smulR (halfC (ha.add hb)) .one).add (smulR (halfC (ha.sub hb))
    (free_psigma.price (show Price 0 n.1 from KSph.price_zero n)))

lemma price_Q (t : K) (r : KS3) : Price 0 (skyQ t r) := by
  rw [← r.polar_chi, skyQ_spec]
  exact price_spec _ (.phase _) (.phase _)

/-- Scale u is positive of valuation U ≥ 0. -/
structure CellScale (U : ℝ) (u : K) : Prop where
  bound : 0 ≤ U
  pos : 0 < u
  val : ExactPrice U u

namespace CellScale
variable {U : ℝ} {u : K} (h : CellScale U u)
include h

lemma ne : u ≠ 0 := h.pos.ne'

lemma price : Price 0 u := h.val.price.mono h.bound

lemma denom_price (x : K) : Price 0 (denom u x) :=
  mulL (.phase _) ((mulL h.price.ofK (Price.cos _).ofK).add (mulL (Price.sin _).ofK .I))

/-- Valuation of denom: bounded by U, and by the valuation of sin. -/
lemma denom_val (x : K) :
    ∃ e, ExactPrice e (denom u x) ∧ 0 ≤ e ∧ e ≤ U ∧ Price e (K.sin x) := by
  obtain ⟨e,he⟩ := exists_exact (denom_ne h.ne x)
  have ho := mulL (Price.phase x) he.price
  rw [denom, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul] at ho
  have pu := (mulR ho.re (.cos x)).add (mulR (mulR ho.im (.sin x)) h.price)
  rw [oblique_recovery] at pu
  exact ⟨e, he, (h.denom_price x).le he.low, pu.le h.val.low, oblique_im u x ▸ ho.im⟩

lemma denom_low (x : K) : Low U (denom u x) :=
  let ⟨_,he,_,hle,_⟩ := h.denom_val x
  he.low.mono hle

lemma price_div (x : K) : Price 0 ((u:KC) / denom u x) :=
  (h.val.price.ofK.div (h.denom_low x)).mono (sub_self U).ge

lemma price_inv_R (t : K) (r : KS3) : Price (-U) (skyR u t r)⁻¹ := by
  rw [← r.polar_chi, skyR_spec, inv_spec _ (denom_ne h.ne _) (denom_ne h.ne _)]
  exact price_spec _ (h.denom_low _).inv (h.denom_low _).inv

lemma price_T (t : K) (r : KS3) : Price 0 (skyT u t r) := by
  rw [← r.polar_chi, skyT_spec h.ne]
  exact price_spec _ (h.price_div _) (h.price_div _)

/-- Away from the fronts, skyT and hence skyV+1 have better price. -/
lemma price_off {t χ : K} (n : KS2) {b : ℝ} (hm : Low b (K.sin ((t-χ)/2)))
    (hp : Low b (K.sin ((t+χ)/2))) :
    Price (U-b) (skyV u t (KS3.polar χ n) + 1) := by
  have H {x} (hx : Low b (K.sin x)) : Price (U-b) ((u:KC) / denom u x) :=
    let ⟨_,he,_,_,hs⟩ := h.denom_val x
    h.val.price.ofK.div (he.low.mono (hs.le hx))
  rw [skyV, sub_add_cancel, skyT_spec h.ne]
  exact mulL (Price.one.add (price_Q _ _)) (price_spec _ (H hm) (H hp))

/-- The radial weight pays for the entire denominator. -/
lemma price_weight (t χ : K) (n : KS2) :
    ∃ a, Price a (u^2 * (u+|K.sin χ|)) ∧ Low a ((u:KC) * (skyR u t (KS3.polar χ n)).det) := by
  obtain ⟨e,he,_,eu,se⟩ := h.denom_val ((t-χ)/2)
  obtain ⟨d,hd,_,du,sd⟩ := h.denom_val ((t+χ)/2)
  have pc : Price (e+d-U) (K.sin χ) := by
    rw [show χ = (t+χ)/2 - (t-χ)/2 by ring, K.sin_sub]
    exact ((mulR sd (.cos _)).mono (by linarith only [eu])).sub
      ((mulL (.cos _) se).mono (by linarith only [du]))
  rw [det_skyR, sq]
  exact ⟨_, ((h.val.price.mul h.val.price).mul
    ((h.val.price.mono (by linarith only [du,eu])).add pc.abs)).mono
      (show U+(e+d) ≤ _ by linarith only),
    (h.val.ofK.mul (he.mul hd)).low⟩

end CellScale

lemma price_labelV {Z : Zond} (h : Price p Z) : Price p (Grav.kLabelV Z) :=
  smulL (by zprice []) ((free_asSpin.price h.fst).add (smulL .I (free_asSpin.price h.snd)))

lemma price_labelW {Z : Zond} (h : Price p Z) : Price p (Grav.kLabelW Z) :=
  smulL (by zprice []) ((free_asSpin.price h.fst).sub (smulL .I (free_asSpin.price h.snd)))

lemma price_vecDot {x y : CVec 2} {q : ℝ} (hx : Price p x) (hy : Price q y) :
    Price (p+q) (x ⬝ᵥ y) := Price.sum fun i _ => (hx.apply i).mul (hy.apply i)

lemma price_eps : Price 0 eps := by
  rw [price_matrix_iff]
  intro i j; fin_cases i <;> fin_cases j
  · exact Price.zero
  · exact Price.one
  · exact Price.one.neg
  · exact Price.zero

lemma price_spinOne {x : CVec 2} (hx : Price p x) (i : Fin 3) :
    Price (p+p) (spinOne x i) :=
  price_vecDot hx (((mulL price_eps (price_pauli i)).mulVec hx).mono (zero_add p).ge)

lemma price_pol {x : CVec 2} (hx : Price p x) : Price (4*p) (pol x) :=
  price_matrix_iff.mpr fun i j =>
    ((price_spinOne hx i).mul (price_spinOne hx j)).mono (by linarith only)

lemma price_response {U : ℝ} {u : K} (h : CellScale U u) {Z : Zond} (hz : Price p Z)
    (t χ : K) (n : KS2) :
    Price (4*p) ((u^2 * (u+|K.sin χ|)) • response u Z t (KS3.polar χ n)) := by
  obtain ⟨a,hw,hd⟩ := h.price_weight t χ n
  rw [response, ← smul_assoc, KC.smul_def, ← mul_assoc, ← mul_div_assoc]
  refine smulL (mulL ?_ (price_exp_exponent Z (skyV_unit h.ne _ _)))
    (price_pol (((h.price_T _ _).mulVec (price_labelV hz)).mono (zero_add p).ge))
  exact ((mulR hw.ofK (mulL (mulL (.ofNat 8) Price.pi_const.ofK) (.phase _))).div hd).mono
    (sub_self a).ge

/-! ## Liftability -/

lemma inv_two (m : CMat 2) :
    m⁻¹ = m.det⁻¹ • (trace m • (1 : CMat 2) - m) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_two]

section

variable {α β : Type} [Reps α β] {s : Set α}

lemma lifts_vecDot {x y : α → CVec 2} (hx : LiftsOn x s) (hy : LiftsOn y s) :
    LiftsOn (fun a => x a ⬝ᵥ y a) s := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact ((hx.apply _).mul (hy.apply _)).add ((hx.apply _).mul (hy.apply _))

lemma lifts_pol {x : α → CVec 2} (hx : LiftsOn x s) :
    LiftsOn (fun a => pol (x a)) s :=
  have h i : LiftsOn (fun a => spinOne (x a) i) s := lifts_vecDot hx ((LiftsOn.const _).mulVec hx)
  LiftsOn.matrix fun i j => (h i).mul (h j)

lemma lifts_det {m : α → CMat 2} (hm : LiftsOn m s) :
    LiftsOn (fun a => (m a).det) s := by
  simp only [det_fin_two]
  exact ((hm.entry _ _).mul (hm.entry _ _)).sub ((hm.entry _ _).mul (hm.entry _ _))

lemma lifts_inv {m : α → CMat 2} (hm : LiftsOn m s) (hn : ∀ a ∈ s, (m a).det ≠ 0) :
    LiftsOn (fun a => (m a)⁻¹) s := by
  simp only [inv_two, trace_fin_two]
  exact ((lifts_det hm).inv hn).smul
    ((((hm.entry 0 0).add (hm.entry 1 1)).smul (.const _)).sub hm)

lemma lifts_response {u : K} (hu : u ≠ 0) (Z : Zond) {t : α → K} (ht : LiftsOn t s) (r : KS3) :
    LiftsOn (fun a => response u Z (t a) r) s := by
  have hQ : LiftsOn (fun a => skyQ (t a) r) s := ht.neg.phase.smul (.const _)
  have hR : LiftsOn (fun a => skyR u (t a) r) s :=
    (LiftsOn.const _).add ((LiftsOn.const _).smul hQ)
  have hT : LiftsOn (fun a => skyT u (t a) r) s :=
    (LiftsOn.const _).smul (lifts_inv hR fun _ _ => det_skyR_ne hu _ _)
  have hV : LiftsOn (fun a => skyV u (t a) r) s :=
    (((LiftsOn.const _).add hQ).matMul hT).sub (.const _)
  have he : LiftsOn (fun a => exponent Z (skyV u (t a) r)) s :=
    (lifts_vecDot (.const _) (hV.mulVec (.const _))).sub (.const _)
  exact ((((LiftsOn.const _).mul ((LiftsOn.const _).mul ht).phase).div
    ((LiftsOn.const _).mul (lifts_det hR))
    (fun _ _ => mul_ne_zero ((KC.ofK_eq_zero u).not.mpr hu) (det_skyR_ne hu _ _))).mul
    (he.cexp fun _ _ => exponent_ok Z (skyV_unit hu _ _))).smul
      (lifts_pol (hT.mulVec (.const _)))

end

/-! ## Step estimates

Moving from base point to second point. Two controls are especially
important for arc regularity:

* the determinant doesn't grow in size (the denominator is allowed to start tiny),
* and V changes little. We get the latter via T and Q.
-/

variable {q U : ℝ}

structure Step (q : ℝ) (u₀ t₀ : K) (r₀ : KS3) (u t : K) (r : KS3) : Prop where
  dt : Price 0 (t-t₀)
  dQ : Price q (skyQ t r - skyQ t₀ r₀)
  dT : Price q (skyT u t r - skyT u₀ t₀ r₀)
  det {a} : ExactPrice a (skyR u₀ t₀ r₀).det → Price a (skyR u t r).det

lemma Step.dV {u₀ t₀ u t : K} {r₀ r : KS3} (h : Step q u₀ t₀ r₀ u t r) (hu : CellScale U u) :
    Price q (skyV u t r - skyV u₀ t₀ r₀) := by
  rw [skyV, skyV, sub_sub_sub_cancel_right]
  exact stepMul (Price.one.add (price_Q _ _)) (hu.price_T _ _)
    (by rw [add_sub_add_left_eq_sub]; exact h.dQ) h.dT

/-- The coefficients in R depend Lipschitzly on u. -/
lemma step_mix {A : Type} [AddCommGroup A] [Module KC A] [Prices A] [PriceGroup A]
    [PriceSMul KC A] {u₀ u : KC} {x y₀ y : A}
    (hu : Price 0 u₀) (hx : Price 0 x) (hy : Price 0 y)
    (du : Price p (u-u₀)) (dy : Price p (y-y₀)) :
    Price p ((((1+u)/2) • x + ((u-1)/2) • y) - (((1+u₀)/2) • x + ((u₀-1)/2) • y₀)) := by
  rw [add_sub_add_comm, ← sub_smul, ← sub_div, add_sub_add_left_eq_sub]
  exact (smulR (halfC du) hx).add (stepSMul (halfC (hu.sub .one)) hy
    (by rw [← sub_div, sub_sub_sub_cancel_right]; exact halfC du) dy)

/-! ### Isotropic -/

lemma price_adj {m : CMat 2} (hm : Price p m) : Price p mᴴ :=
  price_matrix_iff.mpr fun i j => (price_matrix_iff.mp hm j i).conj

lemma price_det {m : CMat 2} (hm : Price 0 m) : Price 0 m.det := by
  have e := price_matrix_iff.mp hm
  rw [det_fin_two]
  exact (mulL (e _ _) (e _ _)).sub (mulL (e _ _) (e _ _))

lemma resolvent {R R₀ : CMat 2} (h : R.det ≠ 0) (h₀ : R₀.det ≠ 0) (x x₀ : KC) :
    x • R⁻¹ - x₀ • R₀⁻¹ =
      (x-x₀) • R⁻¹ - (x₀ • R₀⁻¹) * ((R-R₀) * R⁻¹) := by
  rw [sub_smul, smul_mul_assoc, sub_mul, Matrix.mul_nonsing_inv _ h.isUnit,
    mul_sub, mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ h₀.isUnit, one_mul, smul_sub]
  abel

lemma step_det {R R₀ : CMat 2} {a : ℝ} (h : ExactPrice a R₀.det)
    (hd : Price 0 ((R-R₀) * R₀⁻¹)) : Price a R.det := by
  have hc := hd.add Price.one
  rw [sub_mul, Matrix.mul_nonsing_inv _ h.ne_zero.isUnit, sub_add_cancel] at hc
  have e := mulL (price_det hc) h.price
  rwa [← det_mul, mul_assoc, Matrix.nonsing_inv_mul _ h.ne_zero.isUnit, mul_one] at e

lemma step_Q {t t₀ : K} {r r₀ : KS3}
    (dt : Price p (t-t₀)) (dr : Price p (r.1-r₀.1)) :
    Price p (skyQ t r - skyQ t₀ r₀) := by
  unfold skyQ
  refine stepSMul (.phase _)
    (price_adj (free_qmat.price (show Price 0 r.1 from KSph.price_zero r))) (.phase_sub ?_) ?_
  · rw [neg_sub_neg]; exact dt.sub_symm
  · rw [← conjTranspose_sub, ← free_qmat.sub]
    exact price_adj (free_qmat.price dr)

/-- Isotropic step: changes a factor smaller than the cell size. -/
lemma step_iso {u u₀ t t₀ : K} {r r₀ : KS3} (hq : 0 ≤ q)
    (h₀ : CellScale U u₀) (h : CellScale U u) (du : Price (U+q) (u-u₀))
    (dt : Price (U+q) (t-t₀)) (dr : Price (U+q) (r.1-r₀.1)) :
    Step q u₀ t₀ r₀ u t r := by
  have dc : Price (U+q) ((u:KC)-u₀) := by rw [← KC.ofK_sub]; exact du.ofK
  have dQ := step_Q dt dr
  have dR : Price (U+q) (skyR u t r - skyR u₀ t₀ r₀) :=
    step_mix h₀.price.ofK .one (price_Q _ _) dc dQ
  have ar : q ≤ U+q + -U := by linarith only
  refine ⟨dt.mono (add_nonneg h.bound hq), dQ.mono (by linarith only [h.bound]), ?_, fun he =>
    step_det he ((dR.mul (h₀.price_inv_R _ _)).mono (hq.trans ar))⟩
  rw [skyT, skyT, resolvent (det_skyR_ne h.ne _ _) (det_skyR_ne h₀.ne _ _)]
  have i := h.price_inv_R t r
  exact ((dc.smul i).mono ar).sub (mulL (h₀.price_T _ _) ((dR.mul i).mono ar))

/-! ### Characteristic -/

lemma step_spec {n n₀ : KS2} {a b a₀ b₀ : KC} (dn : Price q (n.1-n₀.1))
    (ha : Price 0 a₀) (hb : Price 0 b₀)
    (da : Price q (a-a₀)) (db : Price q (b-b₀)) :
    Price q (spec n a b - spec n₀ a₀ b₀) := by
  apply Price.sub_trans (b := spec n a₀ b₀)
  · rw [sub_spec]
    exact price_spec _ da db
  · rw [spec, spec, add_sub_add_left_eq_sub, ← smul_sub, ← free_psigma.sub]
    exact smulL (halfC (ha.sub hb)) (free_psigma.price dn)

/-- Single eigenvalue estimates in a characteristic step. -/
structure LegStep (q : ℝ) (u₀ x₀ u x : K) : Prop where
  dx : Price 0 (x-x₀)
  dQ : Price q (charQ x - charQ x₀)
  dT : Price q ((u:KC) / denom u x - (u₀:KC) / denom u₀ x₀)
  fixed : ∃ e, ExactPrice e (denom u₀ x₀) ∧ ExactPrice e (denom u x)

lemma step_ratio {x y x₀ y₀ : KC} {e : ℝ}
    (hy₀ : ExactPrice e y₀) (hy : ExactPrice e y)
    (hr : Price 0 (x₀/y₀)) (dx : Price (e+q) (x-x₀)) (dy : Price (e+q) (y-y₀)) :
    Price q (x/y - x₀/y₀) := by
  have eq : x/y - x₀/y₀ = ((x-x₀) - (x₀/y₀)*(y-y₀)) / y := by
    rw [eq_div_iff hy.ne_zero, sub_mul, div_mul_cancel₀ _ hy.ne_zero,
      mul_sub, div_mul_cancel₀ _ hy₀.ne_zero]
    abel
  rw [eq]
  exact ((dx.sub (mulL hr dy)).div hy.low).mono (by linarith only)

lemma denom_mix (u x : K) :
    denom u x = ((1+(u:KC))/2) • (1:KC) + (((u:KC)-1)/2) • charQ x := by
  rw [smul_eq_mul, mul_one, smul_eq_mul, charQ_denom]

lemma step_leg {u u₀ y y₀ : K} (hq : 0 < q)
    (h₀ : CellScale U u₀) (du : Price (U+q) (u-u₀))
    (dy : Price q ((y-y₀) / (u₀+|K.sin (y₀/2)|))) :
    LegStep q u₀ (y₀/2) u (y/2) := by
  obtain ⟨e,he,en,eu,se⟩ := h₀.denom_val (y₀/2)
  have dx : Price (e+q) (y/2-y₀/2) := by
    have hn := add_pos_of_pos_of_nonneg h₀.pos (abs_nonneg (K.sin (y₀/2)))
    have h := dy.mul ((h₀.val.price.mono eu).add se.abs)
    rw [div_mul_cancel₀ _ hn.ne', add_comm q e] at h
    rw [← sub_div]; exact halfK h
  have dQ : Price (e+q) (charQ (y/2) - charQ (y₀/2)) := by
    apply Price.phase_sub
    rw [← mul_sub]; exact mulL (.neg (.ofNat 2)) dx
  have dc : Price (e+q) ((u:KC)-u₀) := by
    rw [← KC.ofK_sub]
    exact du.ofK.mono (by linarith only [eu])
  have dR : Price (e+q) (denom u (y/2) - denom u₀ (y₀/2)) := by
    rw [denom_mix, denom_mix]
    exact step_mix h₀.price.ofK .one (.phase _) dc dQ
  have he' := stepExact he dR (by linarith only [hq])
  exact ⟨dx.mono (add_nonneg en hq.le), dQ.mono (by linarith only [en]),
    step_ratio he he' (h₀.price_div _) dc dR, e, he, he'⟩

lemma step_characteristic {u u₀ t t₀ χ χ₀ : K} {n n₀ : KS2}
    (h₀ : CellScale U u₀) (h : CellScale U u)
    (hm : LegStep q u₀ ((t₀-χ₀)/2) u ((t-χ)/2))
    (hp : LegStep q u₀ ((t₀+χ₀)/2) u ((t+χ)/2))
    (dn : Price q (n.1 - n₀.1)) :
    Step q u₀ t₀ (KS3.polar χ₀ n₀) u t (KS3.polar χ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hm.dx.add hp.dx using 1; ring
  · rw [skyQ_spec, skyQ_spec]
    exact step_spec dn (.phase _) (.phase _) hm.dQ hp.dQ
  · rw [skyT_spec h.ne, skyT_spec h₀.ne]
    exact step_spec dn (h₀.price_div _) (h₀.price_div _) hm.dT hp.dT
  · intro a
    rw [det_skyR, det_skyR]
    obtain ⟨e,e₀,e₁⟩ := hm.fixed
    obtain ⟨d,d₀,d₁⟩ := hp.fixed
    intro ha
    exact (e₁.mul d₁).price.mono (ha.price.le (e₀.mul d₀).low)

/-! ## Arc bounds -/

lemma arc_halfK {x : K → K} (hx : Arc x) : Arc (fun s => x s / 2) := by
  simp only [div_eq_mul_inv]
  exact hx.mul (.const _)

lemma arc_halfC {x : K → KC} (hx : Arc x) : Arc (fun s => x s / 2) := by
  simp only [div_eq_mul_inv]
  exact hx.mul (.const _)

lemma arc_conj {x : K → KC} (hx : Arc x) : Arc (fun s => conj (x s)) :=
  (hx.re.mk hx.im.neg).congr fun _ _ => KC.ext (by simp) (by simp)

lemma arc_vecDot {x y : K → CVec 2} (hx : Arc x) (hy : Arc y) :
    Arc (fun s => x s ⬝ᵥ y s) := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact ((hx.apply _).mul (hy.apply _)).add ((hx.apply _).mul (hy.apply _))

lemma arc_mulVec {m : K → CMat 2} {x : K → CVec 2} (hm : Arc m) (hx : Arc x) :
    Arc (fun s => m s *ᵥ x s) :=
  arc_pi_iff.mpr fun i => arc_vecDot (arc_pi_iff.mpr (arc_matrix_iff.mp hm i)) hx

lemma arc_pol {x : K → CVec 2} (hx : Arc x) : Arc (fun s => pol (x s)) :=
  have h i : Arc (fun s => spinOne (x s) i) := arc_vecDot hx (arc_mulVec (.const _) hx)
  arc_matrix_iff.mpr fun i j => (h i).mul (h j)

lemma arc_spec {n : K → KS2} {a b : K → KC} (hn : Arc n) (ha : Arc a) (hb : Arc b) :
    Arc (fun s => spec (n s) (a s) (b s)) :=
  ((arc_halfC (ha.add hb)).smul' (.const _)).add
    ((arc_halfC (ha.sub hb)).smul' (free_psigma.arc (KSph.arc_iff.mp hn)))

lemma arc_charQ [ElemTheory] {x : K → K} (hx : Arc x)
    (dx : ∀ s ∈ delta, Price 0 (x s - x 0)) : Arc (fun s => charQ (x s)) :=
  ((Arc.const _).mul hx).phase fun s hs => by
    rw [← mul_sub]; exact mulL (.neg (.ofNat 2)) (dx s hs)

lemma arc_adj {m : K → CMat 2} (hm : Arc m) : Arc (fun s => (m s)ᴴ) :=
  arc_matrix_iff.mpr fun i j => arc_conj (arc_matrix_iff.mp hm j i)

lemma arc_det {m : K → CMat 2} (hm : Arc m) : Arc (fun s => (m s).det) := by
  simp only [det_fin_two]
  have e := arc_matrix_iff.mp hm
  exact ((e _ _).mul (e _ _)).sub ((e _ _).mul (e _ _))

lemma arc_inv [ArcTheory] {m : K → CMat 2} (hm : Arc m)
    (hd : ∀ s ∈ delta, Price p (m s).det) (hl : Low p (m 0).det) :
    Arc (fun s => (m s)⁻¹) := by
  simp only [inv_two, trace_fin_two]
  have e := arc_matrix_iff.mp hm
  exact ((arc_det hm).inv hd hl).smul' ((((e _ _).add (e _ _)).smul' (.const _)).sub hm)

lemma price_dexponent {m m₀ : CMat 2} {Z : Zond}
    (hz : Price p Z) (dm : Price q (m-m₀)) :
    Price (p+(q+p)) (exponent Z m - exponent Z m₀) := by
  rw [exponent, exponent, sub_sub_sub_cancel_right, ← dotProduct_sub, ← sub_mulVec]
  exact price_vecDot (price_pi_iff.mpr fun i => ((price_labelW hz).apply i).conj)
    (dm.mulVec (price_labelV hz))

/-- Path control that will transfer from kernel to arbitrary-profile pulses. -/
structure SkyPath (q : ℝ) (u t : K → K) (r : K → KS3) : Prop where
  h_t : Arc t
  h_Q : Arc (fun s => skyQ (t s) (r s))
  step : ∀ s ∈ delta, Step q (u 0) (t 0) (r 0) (u s) (t s) (r s)

variable {u t : K → K} {r : K → KS3}

/-- Arc regularity for constant coherent labels. The exponent
change pays for two powers of the label. -/
lemma SkyPath.arc_response [ArcTheory] [ElemTheory] (h : SkyPath q u t r)
    (cell : ∀ s ∈ delta, CellScale U (u s)) (hu : Arc u)
    {Z : Zond} (hz : Price (-p) Z) (hq : 2*p ≤ q) :
    Arc (fun s => response (u s) Z (t s) (r s)) := by
  have c₀ := cell 0 zero_mem_delta
  obtain ⟨a,ha⟩ := exists_exact (det_skyR_ne c₀.ne (t 0) (r 0))
  have hR : Arc (fun s => skyR (u s) (t s) (r s)) :=
    ((arc_halfC ((Arc.const _).add hu.ofK)).smul' (.const _)).add
      ((arc_halfC (hu.ofK.sub (.const _))).smul' h.h_Q)
  have hT : Arc (fun s => skyT (u s) (t s) (r s)) :=
    hu.ofK.smul' (arc_inv hR (fun s hs => (h.step s hs).det ha) ha.low)
  have hV : Arc (fun s => skyV (u s) (t s) (r s)) :=
    (((Arc.const _).add h.h_Q).mul hT).sub (.const _)
  have he : Arc (fun s => exponent Z (skyV (u s) (t s) (r s))) :=
    (arc_vecDot (.const _) (arc_mulVec hV (.const _))).sub (.const _)
  have hF := he.cexp (exponent_ok Z (skyV_unit c₀.ne _ _)) fun s hs =>
    (price_dexponent hz ((h.step s hs).dV (cell s hs))).mono (by linarith only [hq])
  have hp : Arc (fun s => KC.phase (-3*t s)) :=
    ((Arc.const _).mul h.h_t).phase fun s hs => by
      rw [← mul_sub]; exact mulL (.neg (.ofNat 3)) (h.step s hs).dt
  exact ((((Arc.const _).mul hp).div (hu.ofK.mul (arc_det hR))
    (fun s hs => (cell s hs).val.price.ofK.mul ((h.step s hs).det ha))
    (c₀.val.ofK.mul ha).low).mul hF).smul'
      (arc_pol (arc_mulVec hT (.const _)))

lemma Fan.scale {v : K} {x : WallOsc} (h : Fan p U v x) : CellScale U v :=
  ⟨by linarith only [h.pos,h.width], h.u_pos, h.u_price⟩

namespace FanPath
variable {x : K → WallOsc} (h : FanPath p U u x)
include h

lemma pos : 0 < p := (h.fan 0 zero_mem_delta).pos

lemma scale : ∀ s ∈ delta, CellScale U (u s) := fun s hs => (h.fan s hs).scale

variable [ElemTheory]

lemma path_iso (ht : Arc t) (hr : Arc r)
    (dt : ∀ s ∈ delta, High (U+20*p) (t s - t 0))
    (dr : ∀ s ∈ delta, High (U+20*p) ((r s).1 - (r 0).1)) :
    SkyPath (10*p) u t r := by
  have hq : 0 ≤ 10*p := by linarith only [h.pos]
  have le : U+10*p ≤ U+20*p := by linarith only [h.pos]
  have step s hs := step_iso hq (h.scale 0 zero_mem_delta) (h.scale s hs)
    (h.du s hs).price ((dt s hs).price.mono le) ((dr s hs).price.mono le)
  refine ⟨ht, ?_, step⟩
  exact (ht.neg.phase fun s hs => by rw [neg_sub_neg]; exact (step s hs).dt.sub_symm).smul'
    (arc_adj (free_qmat.arc (KSph.arc_iff.mp hr)))

lemma path_characteristic {χ : K → K} {n : K → KS2}
    (ht : Arc t) (hc : Arc χ) (hn : Arc n)
    (dm : ∀ s ∈ delta, High (10*p)
      ((t s - χ s - (t 0 - χ 0)) / (u 0 + |K.sin ((t 0 - χ 0)/2)|)))
    (dp : ∀ s ∈ delta, High (10*p)
      ((t s + χ s - (t 0 + χ 0)) / (u 0 + |K.sin ((t 0 + χ 0)/2)|)))
    (dn : ∀ s ∈ delta, High (10*p) ((n s).1 - (n 0).1)) :
    SkyPath (10*p) u t (fun s => KS3.polar (χ s) (n s)) := by
  have c₀ := h.scale 0 zero_mem_delta
  have hq : 0 < 10*p := by linarith only [h.pos]
  have hm s hs := step_leg hq c₀ (h.du s hs).price (dm s hs).price
  have hp s hs := step_leg hq c₀ (h.du s hs).price (dp s hs).price
  refine ⟨ht, ?_, fun s hs =>
    step_characteristic c₀ (h.scale s hs) (hm s hs) (hp s hs) (dn s hs).price⟩
  simp only [skyQ_spec]
  exact arc_spec hn
    (arc_charQ (arc_halfK (ht.sub hc)) fun s hs => (hm s hs).dx)
    (arc_charQ (arc_halfK (ht.add hc)) fun s hs => (hp s hs).dx)

end FanPath
end

/-!
# Closing the triangle of kernel identities

The formula for `ray` on coherent states, hence the field kernel by coherent
resolution. See `Kernel` for strategy.
-/

section
open ZoomCalc Matrix Pack KSpin Set
open scoped ComplexConjugate

section
variable [Zoom]

/-! ## Scale and diamond algebra -/

lemma space_smul_K (u : K) (z : Sp) : space (u • z) = u • space z := rfl

lemma dual_smul_K (u : K) (z : Sp) : dual (u • z) = (u:KC) • dual z := by
  simp only [dual, Pi.smul_apply, space_smul_K, smul_eq_mul, KC.ofK_mul, psigma_smul, smul_add,
    smul_smul, mul_neg]

lemma dPhase_smul_left (u : K) (X z : Sp) : dPhase (u • X) z = u * dPhase X z := by
  simp only [dPhase, space_smul_K, smul_dotProduct, Pi.smul_apply, smul_eq_mul]
  ring

variable {u t : K} {r : KS3}

section Gaussian

variable [KGaussian]

lemma det_M_ne (h : dOmega t r ≠ 0) : (dMat (dParam t r)).det ≠ 0 := by
  rw [KGaussian.det_coord h]
  exact div_ne_zero (mul_ne_zero two_ne_zero (KC.phase_ne_zero _)) ((KC.ofK_eq_zero _).not.mpr h)

lemma skyR_mul (hu : u ≠ 0) (h : dOmega t r ≠ 0) :
    skyR u t r * dMat (dParam t r) = (u:KC) • dMat (u⁻¹ • dParam t r) := by
  have H := (KC.ofK_eq_zero _).not.mpr hu
  rw [skyR, ← KGaussian.cayley h, dCayley, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, sub_mul, smul_mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_M_ne h)),
    one_mul, dMat, dMat, dual_smul_K, KC.ofK_inv, smul_sub (u:KC), smul_comm KC.I (u:KC)⁻¹,
    smul_inv_smul₀ H]
  module

lemma det_N (hu : u ≠ 0) (h : dOmega t r ≠ 0) :
    (dMat (u⁻¹ • dParam t r)).det =
      (skyR u t r).det * (dMat (dParam t r)).det / (u:KC)^2 := by
  rw [← det_mul, skyR_mul hu h, det_smul, Fintype.card_fin,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ((KC.ofK_eq_zero _).not.mpr hu))]

lemma det_N_ne (hu : u ≠ 0) (h : dOmega t r ≠ 0) :
    (dMat (u⁻¹ • dParam t r)).det ≠ 0 := by
  rw [det_N hu h]
  exact div_ne_zero (mul_ne_zero (det_skyR_ne hu t r) (det_M_ne h))
    (pow_ne_zero 2 ((KC.ofK_eq_zero _).not.mpr hu))

lemma skyT_eq (hu : u ≠ 0) (h : dOmega t r ≠ 0) :
    skyT u t r = dMat (dParam t r) * (dMat (u⁻¹ • dParam t r))⁻¹ := by
  symm
  conv_lhs => rw [← one_mul (dMat _), ← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (det_skyR_ne hu t r))]
  rw [mul_assoc (skyR u t r)⁻¹, skyR_mul hu h, mul_assoc, smul_mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_N_ne hu h)), mul_smul_comm, mul_one]
  rfl

lemma cayley_N (hu : u ≠ 0) (h : dOmega t r ≠ 0) :
    dCayley (u⁻¹ • dParam t r) = skyV u t r := by
  rw [skyV, ← KGaussian.cayley h, skyT_eq hu h, dCayley, dCayley, add_sub_cancel,
    smul_mul_assoc, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_M_ne h)), one_mul]

lemma dIntegral_coherent (hu : u ≠ 0) (h : dOmega t r ≠ 0) (Z : Zond) :
    dIntegral u (coherent Z) t r = response u Z t r := by
  have hi : ∀ z, dPhase (dParam t r) z / u = dPhase (u⁻¹ • dParam t r) z := by
    simp only [dPhase_smul_left, div_eq_inv_mul, implies_true]
  simp only [dIntegral, hi]
  rw [KGaussian.gaussian (det_N_ne hu h) (by rw [cayley_N hu h]; exact skyV_unit hu t r),
    cayley_N hu h, mulVec_smul, mulVec_mulVec, ← skyT_eq hu h, pol_smul, response, smul_smul,
    smul_smul]
  refine congrArg (· • _) ?_
  rw [det_N hu h, KGaussian.det_coord h, show -2*t = -3*t+t by ring, KC.phase_add,
    KC.ofK_mul, KC.ofK_pow, KC.ofK_mul, KC.ofK_ofNat]
  have := (KC.ofK_eq_zero _).not.mpr h
  have := (KC.ofK_eq_zero _).not.mpr hu
  have := KC.phase_ne_zero t
  have := det_skyR_ne hu t r
  field_simp
  ring

end Gaussian

/-! ## The crucial comparison at unit scale -/

lemma twEnergy_pair (Z : Zond) : twEnergy Z = pairZ Z Z / 4 := by
  rw [pairZ_prod, pairZ_eq_dot, pairZ_eq_dot, add_div]
  rfl

lemma twEnergy_wall (Z : Zond) : twEnergy (twWall Z) = twEnergy Z := by
  rw [twEnergy_pair, kOrth_twWall, twEnergy_pair]

lemma response_one (Z : Zond) (t : K) (r : KS3) :
    response 1 Z t r = TT.coherentField (twWall Z) (t,r) := by
  unfold response TT.coherentField
  have e : skyR 1 t r = 1 := by simp [skyR]
  have f : skyT 1 t r = 1 := by simp [skyT, e]
  have g : skyV 1 t r = skyQ t r := by rw [skyV, f, mul_one, add_sub_cancel_left]
  simp only [TT.beamV_twWall, TT.beamW_twWall, twEnergy_wall, e, f, g, one_mulVec,
    KC.ofK_one, det_one, mul_one, div_one, exponent, skyQ, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

lemma unitaryWall : KUnitary twWall := ⟨kOrth_twWall, kSympl_twWall⟩

lemma wsqueeze_one (x : WallOsc) : wsqueeze 1 x = x :=
  funext fun z => by simp [wsqueeze]

lemma soft_coherent [RotateTheory] [ElemTheory] (Z : Zond) : SoftZ (coherent Z) := by
  rw [coherent_eq]
  exact softZ_kVac.weylShift Z

lemma ray_one_coherent [RotateTheory] [ElemTheory] [TT.KTheory] (Z : Zond) (t : K) (r : KS3) :
    ray 1 (coherent Z) t r = response 1 Z t r := by
  rw [ray, winst, wsqueeze_one, (soft_coherent Z).wtime_zero, coherent_eq, kJump_eq,
    kRotate_coherent unitaryWall, ← coherent_eq, TT.KTheory.graviton_coherent, response_one]

/-! ## Passing to general profiles by coherent resolution -/

variable {x : WallOsc}

lemma ray_resolution [WallMotionTheory] (hu : 0 < u) (hx : SoftZ x) (t : K) (r : KS3) :
    ray u x t r = ((2*K.pi)^4)⁻¹ • ∫ᶻ Z, kwin kVac x Z • ray u (coherent Z) t r := by
  unfold ray
  rw [kGraviton_winst_stft hx _ hu]
  simp only [coherent_eq, kwin]

lemma synth [RotateTheory] [PhaseTheory] (hx : SoftZ x) (z : Sp) :
    ((2*K.pi)^4)⁻¹ • (∫ᶻ Z, kwin kVac x Z • coherent Z z) = x z := by
  have h := softZ_kVac.kwinSynth_kwin softZ_kVac hx
  rw [kip2_kVac, one_smul] at h
  have h := congrFun h z
  rw [kwinSynth, fourierScale_sq, card_index_pi_k, Nat.card_fin, inv_pow] at h
  simp only [coherent_eq]
  exact h

lemma lifts_coherent [RotateTheory] {α β : Type} [Reps α β] {s : Set α}
    {Z : α → Zond} {z : α → Sp} (hZ : LiftsOn Z s) (hz : LiftsOn z s) :
    LiftsOn (fun i => coherent (Z i) (z i)) s := by
  simp only [coherent_eq, weylShift]
  exact .smul (hZ.snd.pairZ (hz.sub (.smul (.const _) hZ.fst))).phase
    (softZ_kVac.lifts.comp (hz.sub hZ.fst) (fun _ _ => mem_univ _))

lemma test_resolution [IntegrationTheory] [GenericTheory] [PhaseTheory] [RotateTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Module KC A] [IsScalarTower K KC A]
    {b : Sp → A} (hb : Lifts b) (hx : SoftZ x) :
    ((2*K.pi)^4)⁻¹ • (∫ᶻ Z, kwin kVac x Z • ∫ᶻ z, coherent Z z • b z) = ∫ᶻ z, x z • b z := by
  have ha := softZ_kVac.kwin hx
  simp only [← integralZ_csmul, ← smul_assoc (kwin ..)]
  rw [integralZ_swap, ← integralZ_smul]
  · simp only [integralZ_csmul_const, ← smul_assoc ((2*K.pi)^4)⁻¹, synth hx]
  · exact .csmul (.smul (ha.lifts.comp (.fst .id) (fun _ _ => mem_univ _))
      (lifts_coherent (.fst .id) (.snd .id))) (hb.comp (.snd .id) (fun _ _ => mem_univ _))
  · rw [volumeZ_set, volumeZ_set, univ_prod_univ]
    apply BoundSupportZ.hasCompactSupport
    obtain ⟨p,hp⟩ := ha.boundSupportZ
    refine ⟨min p 0, ?_⟩
    rintro ⟨Z,z⟩ h
    have h' : kwin kVac x Z * coherent Z z ≠ 0 :=
      fun eq => h (show (kwin kVac x Z * coherent Z z) • b z = 0 by rw [eq, zero_smul])
    have hZ := (hp Z (left_ne_zero_of_mul h')).mono (min_le_left p 0)
    have hz := (price_of_coherent (right_ne_zero_of_mul h')).mono (min_le_right p 0)
    exact hZ.pair (by simpa only [sub_add_cancel] using hz.add hZ.fst)

lemma dPhase_quad (X z : Sp) :
    dPhase X z = (-X 0 * 2) * spDot z z + 2 * spDot z (spSigma (space X) z) := by
  simp only [dPhase, nullVec_time, nullVec_space, dotProduct_smul, smul_eq_mul,
    spDot_sigma, ← erg_spDot]
  ring

lemma lifts_dPhase (X : Sp) : Lifts (dPhase X) := by
  change Lifts (fun z => dPhase X z)
  simp only [dPhase_quad]
  exact .add (.mul (.const _) (free_spDot.lifts .id .id))
    (.mul (.const _) (free_spDot.lifts .id (free_spSigma.lifts (.const _) .id)))

lemma dPhase_smul_right (X : Sp) (k : K) (z : Sp) :
    dPhase X (k • z) = k^2 * dPhase X z := by
  simp only [dPhase_quad, free_spSigma.smul_right, free_spDot.smul_left,
    free_spDot.smul_right, smul_eq_mul]
  ring

def dTest (u t : K) (r : KS3) (z : Sp) : CMat 3 :=
  (KC.phase (-2*t) / ((4 * dOmega t r * u^3 : K) : KC)) •
    (KC.phase (dPhase (dParam t r) z / u)) • pol (dMat (dParam t r) *ᵥ asSpin z)

lemma lifts_dTest (hu : u ≠ 0) (t : K) (r : KS3) : Lifts (dTest u t r) :=
  .csmul (.const _) (.csmul ((lifts_dPhase _).div (.const u) (fun _ _ => hu)).phase
    (lifts_pol (.mulVec (.const _) (free_asSpin.lifts .id))))

lemma dIntegral_test (u : K) (x : WallOsc) (t : K) (r : KS3) :
    dIntegral u x t r = ∫ᶻ z, x z • dTest u t r z := by
  simp only [dTest, smul_comm (x _) (KC.phase _ / _), smul_smul (x _),
    integralZ_csmul, dIntegral]

lemma ray_one [IntegrationTheory] [GenericTheory] [PhaseTheory] [RotateTheory]
    [ElemTheory] [KGaussian] [TT.KTheory] [WallMotionTheory]
    (hx : SoftZ x) (h : dOmega t r ≠ 0) :
    ray 1 x t r = dIntegral 1 x t r := by
  rw [ray_resolution one_pos hx]
  simp only [ray_one_coherent, ← dIntegral_coherent one_ne_zero h, dIntegral_test]
  exact test_resolution (lifts_dTest one_ne_zero _ _) hx

/-! ## Squeeze invariance -/

lemma soft_wsqueeze (hx : SoftZ x) (hu : 0 < u) : SoftZ (wsqueeze u x) :=
  (hx.dilate (K.sqrt_pos.mpr hu).ne').const_smul _

lemma ofK_smul {A : Type} [SMul K A] [MulAction KC A] [IsScalarTower K KC A]
    (c : K) (a : A) : (c:KC) • a = c • a :=
  IsScalarTower.algebraMap_smul KC c a

lemma dTest_squeeze (hu : 0 < u) (t : K) (r : KS3) (z : Sp) :
    u • dTest u t r (K.sqrt u • z) = dTest 1 t r z := by
  rw [dTest, dTest, dPhase_smul_right, K.sq_sqrt hu.le, mul_div_cancel_left₀ _ hu.ne', div_one,
    asSpin_smul, ← ofK_smul (K.sqrt u), mulVec_smul, pol_smul, ← ofK_smul u,
    ← KC.ofK_pow, show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt hu.le]
  simp only [smul_smul, one_pow, mul_one]
  refine congrArg (· • _) ?_
  rw [KC.ofK_mul, KC.ofK_pow, KC.ofK_pow, div_mul_eq_div_div]
  have := (KC.ofK_eq_zero _).not.mpr hu.ne'
  field_simp

lemma squeeze_volume [LinChangeTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : Sp → A} (hf : IntegrableZ f volumeZ) (hu : 0 < u) :
    u^2 • (∫ᶻ z, f (K.sqrt u • z)) = ∫ᶻ z, f z := by
  let e := LinearEquiv.smulOfNeZero K Sp (K.sqrt u) (K.sqrt_pos.mpr hu).ne'
  have hd : LinearMap.det e.toLinearMap = u^2 := by
    change LinearMap.det (K.sqrt u • (LinearMap.id : Sp →ₗ[K] Sp)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_cart, card_index_pi_k,
      Nat.card_fin, show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt hu.le, mul_one]
  change u^2 • (∫ᶻ z, f (e z)) = _
  rw [volumeZ_comp_linearEquiv hf e, hd, abs_of_nonneg (sq_nonneg _),
    smul_inv_smul₀ (pow_ne_zero _ hu.ne')]

lemma dIntegral_squeeze [LinChangeTheory] [IntegrationTheory]
    (hu : 0 < u) (hx : SoftZ x) (t : K) (r : KS3) :
    dIntegral u x t r = dIntegral 1 (wsqueeze u x) t r := by
  have hi : IntegrableZ (fun z => x z • dTest u t r z) volumeZ := by
    obtain ⟨p,hp⟩ := hx.boundSupportZ
    exact integrableZ_volumeZ.mpr ⟨hx.lifts.csmul (lifts_dTest hu.ne' t r),
      p, fun z h => hp z (fun e => h (by simp only [e, zero_smul]))⟩
  rw [dIntegral_test, dIntegral_test, ← squeeze_volume hi hu, ← integralZ_smul]
  congr 1
  funext z
  rw [sq, mul_smul, smul_comm u (x _), dTest_squeeze hu, ← smul_assoc]
  rfl

lemma ray_from_one (u : K) (x : WallOsc) (t : K) (r : KS3) :
    ray u x t r = ray 1 (wsqueeze u x) t r := by
  simp only [ray, winst, wsqueeze_one]

/-! ## Liftability, then crossing horizons -/

lemma band_wsqueeze {p U : ℝ} (hx : Band p x) (hu : 0 < u)
    (h₁ : Price (-U) u) (h₂ : Price (-U) u⁻¹) :
    Band (p + max U 0 / 2) (wsqueeze u x) := by
  obtain ⟨v,hv⟩ := exists_exact hu.ne'
  have hb := (hx.dilate (hv.sqrt hu.le)).const_smul u
  have := h₁.le hv.low
  have := h₂.le hv.inv.low
  have := le_max_left U 0
  exact hb.mono (by linarith) (by linarith)

lemma ray_rotate [RotateTheory] (hu : 0 < u) (hx : SoftZ x) (t : K) (r : KS3) :
    ray u x t r = kGraviton (kRotate twWall (wsqueeze u x)) (t,r) := by
  rw [ray, winst, (soft_wsqueeze hx hu).wtime_zero, kJump_eq]

lemma ray_lifts [RotateTheory] [TT.KTheory] {α β : Type} [Reps α β]
    {s : Set α} {p U : ℝ} {u : α → K} {x : α → WallOsc} {t : α → K} {r : α → KS3} (hp : 0 ≤ p)
    (hu : ∀ a ∈ s, 0 < u a ∧ Price (-U) (u a) ∧ Price (-U) (u a)⁻¹)
    (hx : ∀ a ∈ s, Band p (x a))
    (lu : LiftsOn u s) (lx : LiftsOn (Function.uncurry x) (s ×ˢ univ))
    (lt : LiftsOn t s) (lr : LiftsOn r s) :
    LiftsOn (fun a => ray (u a) (x a) (t a) (r a)) s := by
  have hu' : LiftsOn (fun v : α × Sp => u v.1) (s ×ˢ univ) :=
    lu.comp (.fst .id) fun _ h => h.1
  have ls : LiftsOn (Function.uncurry (fun a => wsqueeze (u a) (x a))) (s ×ˢ univ) :=
    hu'.smul (lx.comp (.pair (.fst .id) (hu'.sqrt.smul (.snd .id)))
      fun _ h => ⟨h.1, mem_univ _⟩)
  have hb := fun a h => band_wsqueeze (hx a h) (hu a h).1 (hu a h).2.1 (hu a h).2.2
  have lg := TT.KTheory.liftsOn
    (fun a h => (hb a h).kRotate (by positivity) unitaryWall)
    (liftsOn_kRotate (kOrth_twWall.free.lifts (.snd .id)) ls hb)
  exact (lg.comp (.pair .id (lt.pair lr)) (fun _ h => ⟨h, mem_univ _⟩)).congr
    (fun a h => (ray_rotate (hu a h).1 (hx a h).softZ _ _).symm)

lemma lifts_time [RotateTheory] [TT.KTheory] (hu : 0 < u) (hx : SoftZ x) (r : KS3) :
    Lifts (fun t => ray u x t r) := by
  obtain ⟨v,hv⟩ := exists_exact hu.ne'
  obtain ⟨p,hp,hb⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  exact ray_lifts (U := |v|) hp (fun _ _ => ⟨hu, hv.price.mono (neg_abs_le _),
    hv.inv.price.mono (neg_le_neg (le_abs_self _))⟩) (fun _ _ => hb)
    (.const u) (hx.lifts.comp (.snd .id) (fun _ _ => mem_univ _)) .id (.const r)

lemma off_horizon_dense (t : K) (r : KS3) (p : ℝ) :
    ∃ s, Price p (s-t) ∧ dOmega s r ≠ 0 := by
  by_contra! h
  let a := min (mon p) (K.pi/2)
  have ha : 0 < a := lt_min (mon_pos p) (half_pos K.pi_pos)
  have pa : Price p a := (ExactPrice.mon p).price.of_le ha.le (min_le_left ..)
  have hn := (K.sin_pos_of_pos_of_lt_pi ha
    ((min_le_right ..).trans_lt (half_lt_self K.pi_pos))).ne'
  have hc : K.cos a - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro hc
    have e := K.sin_sq_add_cos_sq a
    rw [hc, one_pow] at e
    exact pow_ne_zero 2 hn (by linear_combination e)
  unfold dOmega at h
  have h₀ := h t (by rw [sub_self]; exact .zero)
  have h₁ := h (t+a) (by simpa only [add_sub_cancel_left] using pa)
  have h₂ := h (t-a) (by rw [sub_right_comm, sub_self, zero_sub]; exact pa.neg)
  rw [K.cos_add] at h₁
  rw [K.cos_sub] at h₂
  have hs : K.sin t = 0 := (mul_eq_zero.mp (show K.sin t * K.sin a = 0 by
    linear_combination (h₂-h₁)/2)).resolve_right hn
  have hc' : K.cos t = 0 := (mul_eq_zero.mp (show K.cos t * (K.cos a - 1) = 0 by
    linear_combination (h₁+h₂)/2 - h₀)).resolve_right hc
  simpa [hs, hc'] using K.sin_sq_add_cos_sq t

lemma horizon_extension {f g : K → CMat 3} (hf : Lifts f) (hg : Lifts g)
    (h : ∀ s, dOmega s r ≠ 0 → f s = g s) (t : K) : f t = g t := by
  ext i j : 1
  let d := fun s => f s i j - g s i j
  have ld : Lifts d := (hf.entry i j).sub (hg.entry i j)
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨p,hp⟩ := exists_exact (show d t ≠ 0 from ne)
  have hb : {z | Price (p+1) (z - d t)} ∈ nhdsZ (d t) :=
    mem_nhdsZ_iff.mpr ⟨p+1, fun _ hz => hz⟩
  obtain ⟨q,hq⟩ := mem_nhdsZ_iff.mp ((ld.tendsto (a := t) .univ) hb)
  obtain ⟨s,hs,hs'⟩ := off_horizon_dense t r q
  have pp : Price (p+1) (d s - d t) := hq s hs
  rw [show d s = 0 by simp [d, h s hs'], zero_sub] at pp
  exact (lt_add_one p).not_ge ((by simpa only [neg_neg] using pp.neg : Price (p+1) (d t)).le hp.low)

lemma ray_eq_integral
    [IntegrationTheory] [GenericTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
    [ElemTheory] [KGaussian] [TT.KTheory] [WallMotionTheory]
    (hu : 0 < u) (hx : SoftZ x) (h : dOmega t r ≠ 0) :
    ray u x t r = dIntegral u x t r := by
  rw [ray_from_one, ray_one (soft_wsqueeze hx hu) h, ← dIntegral_squeeze hu hx]

end

theorem makeKernelAPI
    [IntegrationTheory] [GenericTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
    [ElemTheory] [KGaussian] [TT.KTheory] [WallMotionTheory] : KernelAPI where
  ray_integral hu hx _ _ h := ray_eq_integral hu hx h
  ray_coherent hu Z t r := by
    have hx := soft_coherent Z
    exact horizon_extension (lifts_time hu hx r) (lifts_response hu.ne' Z .id r)
      (fun _ h => (ray_eq_integral hu hx h).trans (dIntegral_coherent hu.ne' h _)) t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Diamond.makeKernelAPI

end

/-!
# Consequences for the diamond pulse

Resolve the pulse as an integral of the kernel against window coefficients.
This immediately gives estimates. To sharpen the support estimate we resolve
after shifting a small amount of squeeze (comparable to packet bandwidth)
from the installation into the input:

* If off both fronts, the unitary of the kernel is still close to -1.
* Thus nonvanishing forces a nonzero coefficient localized at low-cost position,
  hence also the input hits such a position.
* But we can arrange the shift so this would hit the hole (annular condition).
-/

open ZoomCalc Matrix Pack KSpin Set

section
variable [Zoom]

/-! ## Relation to installation, including reflection -/

lemma ray_shift [InstallTheory] [WallMotionTheory] {u : K} {x : WallOsc} (hu : 0 < u)
    (hx : SoftZ x) (q t : K) (r : KS3) :
    kGraviton (winst q u x) (t,r) = ray u x (t-q) r := by
  rw [ray, ← kGraviton_wtime ((install 0 hu).pre.soft hx), (install 0 hu).wtime_winst hx, zero_add]

lemma ray_inst [InstallTheory] [WallMotionTheory] [TT.KTheory] {u : K} {x : Rad} (hu : 0 < u)
    (hx : ess x) (q t : K) (r : KS3) :
    kGraviton (inst q u x) (t,r) =
      ray u (fun z => x z 0) (t-q) r + ray u (fun z => x (antip z) 1) (t-q) (-r) := by
  have h₁ := hx.1.apply 1
  have h : (fun z => x z 1) ∘ phase (K.pi / 2) ∘ antip = fun z => x (antip z) 1 := by
    funext z
    simp only [Function.comp_apply]
    rw [hx.2 _ _ _, show winding 1 * (K.pi / 2) = K.pi + K.pi by change 4 * _ = _; ring,
      KC.phase_add, KC.phase_pi, neg_mul_neg, one_mul, one_mul]
  have hi := install q hu
  have ha : SoftZ (fun z => x (antip z) 1) := kOrth_antip.soft_comp h₁
  rw [inst, TT.KTheory.graviton_add (hi.pre.soft (hx.1.apply 0))
      (osc_laws.flip.soft (hi.pre.soft h₁)), hi.wflip_winst h₁, h, Pi.add_apply,
    kGraviton_winvert (hi.pre.soft ha),
    ray_shift hu (hx.1.apply 0), ray_shift hu ha]

/-! ## Coherent resolution of a pulse -/

variable {u : K} {x : WallOsc} {p U : ℝ}

lemma ray_formula [KernelAPI] [WallMotionTheory] (hu : 0 < u) (hx : SoftZ x) (t : K) (r : KS3) :
    ray u x t r = (fourierScale Sp)^2 • ∫ᶻ Z, kwin kVac x Z • response u Z t r := by
  rw [ray_resolution hu hx, fourierScale_sq, card_index_pi_k, Nat.card_fin, inv_pow]
  simp only [ray_coherent hu]

lemma band_kwinVac [PhaseTheory] [RotateTheory] (hx : Band p x) (hp : 0 ≤ p) :
    Band p (kwin kVac x) :=
  (band_kVac.mono hp hp).kwin hx

lemma lifts_response_label (hu : u ≠ 0) (t : K) (r : KS3) :
    Lifts (fun Z => response u Z t r) := by
  have hv : Lifts Grav.kLabelV := .smul (.const _) (.add (free_asSpin.lifts (.fst .id))
    (.smul (.const _) (free_asSpin.lifts (.snd .id))))
  have hw : Lifts Grav.kLabelW := .smul (.const _) (.sub (free_asSpin.lifts (.fst .id))
    (.smul (.const _) (free_asSpin.lifts (.snd .id))))
  have hE : Lifts twEnergy := by
    change Lifts (fun Z => twEnergy Z)
    simp only [twEnergy_pair, div_eq_mul_inv]
    exact .mul (.pairZ .id .id) (.const _)
  have he : Lifts (fun Z => exponent Z (skyV u t r)) :=
    (lifts_vecDot (.pi fun i => (hw.apply i).conj) (.mulVec (.const _) hv)).sub hE.ofK
  exact .smul (.mul (.const _) (he.cexp fun _ _ => exponent_ok _ (skyV_unit hu _ _)))
    (lifts_pol (.mulVec (.const _) hv))

section
variable [IntegrationTheory] [RotateTheory] [PhaseTheory] [KernelAPI] [WallMotionTheory]
  [ElemTheory]

lemma arc_ray [ArcTheory] {u t : K → K} {r : K → KS3} {x : K → WallOsc}
    (h : FanPath p U u x) (g : SkyPath (10*p) u t r) :
    Arc (fun s => ray (u s) (x s) (t s) (r s)) := by
  have hx s hs := (h.fan s hs).band.softZ
  have b s hs := band_kwinVac (h.fan s hs).band h.pos.le
  have ax := arc_kwin (.const kVac) h.arc_x (fun _ _ => softZ_kVac) hx
  refine Arc.congr ?_ (fun s hs => (ray_formula (h.scale s hs).pos (hx s hs) (t s) (r s)).symm)
  refine .smul' (.const _) (arc_integralZ (fun Z _ => ?_) (fun s hs => ?_))
  · by_cases hz : Price (-p) Z
    · exact (ax.apply Z).smul' (g.arc_response h.scale h.arc_u hz (by linarith only [h.pos]))
    · exact (Arc.const 0).congr (fun s hs => by simp only [(b s hs).eq_zero hz, zero_smul])
  · exact integrableZ_volumeZ.mpr
      ⟨(b s hs).lifts.smul (lifts_response_label (h.scale s hs).ne _ _),
        -p, fun _ hn => (b s hs).support _ (fun e => hn (by simp only [e, zero_smul]))⟩

omit [IntegrationTheory] [RotateTheory] [PhaseTheory] [KernelAPI] [WallMotionTheory] [ElemTheory] in
lemma index_zond : Nat.card (Cart.Index Zond) = 8 := by
  rw [← finrank_cart, Module.finrank_prod, finrank_cart, card_index_pi_k, Nat.card_fin]

lemma price_ray [KIPTheory] (h : Fan p U u x) {a : ℝ} (hx : Price a x)
    (t χ : K) (n : KS2) :
    Price (a-100*p) ((u^2 * (u+|K.sin χ|)) • ray u x t (KS3.polar χ n)) := by
  have b := band_kwinVac h.band h.pos.le
  have ph := h.band.price_knorm2 hx
  rw [card_index_pi_k, Nat.card_fin] at ph
  have pk := softZ_kVac.price_kwin h.band.softZ (a := 0) (by rw [knorm2_kVac]; exact .one) ph
  rw [ray_formula h.u_pos h.band.softZ, smul_comm, ← integralZ_smul]
  simp only [smul_comm (u^2 * (u+|K.sin χ|)) (kwin ..)]
  refine Costs.smulL (((ExactPrice.fourierScale Sp).price.pow 2).mono (by norm_num)) ?_
  refine (price_volumeZ (p := -p)
    (b.lifts.smul (.smul (.const _) (lifts_response_label h.scale.ne _ _)))
    (b := 0 + (a - ↑(4 : ℕ) * p / 2) + 4 * -p)
    (fun Z => ?_) (fun Z hn => b.support Z (fun e => hn (by simp only [e, zero_smul])))).mono ?_
  · by_cases hz : Price (-p) Z
    · exact (pk.apply Z).smul (price_response h.scale hz _ _ _)
    · simp only [b.eq_zero hz, zero_smul]
      exact Price.zero
  · rw [index_zond]
    push_cast
    linarith only [h.pos]

end

/-! ## Sharp support after a secondary squeeze -/

lemma hit_ray [RotateTheory] [PhaseTheory] [KernelAPI] [WallMotionTheory]
    {t : K} {r : KS3} (hu : 0 < u) (hx : Band p x) (hp : 0 ≤ p)
    (hne : ray u x t r ≠ 0) (hv : Price p (skyV u t r + 1)) :
    ∃ z, x z ≠ 0 ∧ Price 0 z := by
  obtain ⟨Z,hk,he⟩ : ∃ Z, kwin kVac x Z ≠ 0 ∧ (exponent Z (skyV u t r)).exp ≠ 0 := by
    by_contra! hf
    apply hne
    have zero (Z) : kwin kVac x Z • response u Z t r = 0 := by
      by_cases hk : kwin kVac x Z = 0
      · rw [hk, zero_smul]
      · rw [response, hf Z hk, mul_zero, zero_smul, smul_zero]
    simp only [ray_formula hu hx.softZ, zero, integralZ_zero, smul_zero]
  obtain ⟨z,hzne,hz⟩ := exists_of_kwin_ne_zero hk
  refine ⟨z,hzne,?_⟩
  have hplus := hv.mulVec (price_labelV ((band_kwinVac hx hp).support Z hk))
  rw [add_neg_cancel, add_mulVec, one_mulVec] at hplus
  have hspin := hplus.sub (price_mismatch (skyV_unit hu.ne' _ _) he)
  rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, Grav.kLabel_add] at hspin
  have hz₀ := free_asReal.price hspin
  rw [asReal_asSpin] at hz₀
  rw [← ground_eq] at hz
  exact add_sub_cancel Z.1 z ▸ hz₀.add (price_of_ground hz)

lemma ray_comp_squeeze (hu : 0 < u) (v : K) (x : WallOsc) (t : K) (r : KS3) :
    ray u (wsqueeze v x) t r = ray (u*v) x t r := by
  rw [ray_from_one u, ray_from_one (u*v)]
  refine congrArg (fun y => ray 1 y t r) (funext fun z => ?_)
  rw [wsqueeze, wsqueeze, wsqueeze, smul_smul, smul_smul, K.sqrt_mul hu.le, mul_comm v.sqrt]

lemma choose_squeeze {a b : K} (hp : 0 < p) (ha : ¬Price (U-4*p) a)
    (hb : ¬Price (U-4*p) b) :
    ∃ k, p < k ∧ k < 2*p ∧ Low (U-4*k) a ∧ Low (U-4*k) b := by
  obtain ⟨A,hA⟩ := exists_exact (show a ≠ 0 from fun h => ha (h.symm ▸ Price.zero))
  obtain ⟨B,hB⟩ := exists_exact (show b ≠ 0 from fun h => hb (h.symm ▸ Price.zero))
  have A' : A < U-4*p := lt_of_not_ge fun h => ha (hA.price.mono h)
  have B' : B < U-4*p := lt_of_not_ge fun h => hb (hB.price.mono h)
  obtain ⟨k,hk,h⟩ := exists_between (show p < min (2*p) (min ((U-A)/4) ((U-B)/4)) by
    rw [lt_min_iff, lt_min_iff]; constructor; · linarith only [hp]
    exact ⟨by linarith only [A'], by linarith only [B']⟩)
  rw [lt_min_iff, lt_min_iff] at h
  exact ⟨k,hk,h.1,hA.low.mono (by linarith only [h.2.1]), hB.low.mono (by linarith only [h.2.2])⟩

lemma support_ray [RotateTheory] [PhaseTheory] [KernelAPI] [WallMotionTheory]
    (h : Fan p U u x) {t χ : K} {n : KS2} (hne : ray u x t (KS3.polar χ n) ≠ 0) :
    Price (U-4*p) (K.sin ((t-χ)/2)) ∨ Price (U-4*p) (K.sin ((t+χ)/2)) := by
  by_contra! hh
  obtain ⟨k,k₁,k₂,h₁,h₂⟩ := choose_squeeze h.pos hh.1 hh.2
  let v := mon (2*k)
  have hv : 0 < v := mon_pos _
  have c : CellScale (U-2*k) (u/v) :=
    ⟨by linarith only [k₂,h.width,h.pos], div_pos h.u_pos hv,
      h.u_price.div (ExactPrice.mon _)⟩
  have vs : ExactPrice k v.sqrt := (mul_div_cancel_left₀ k two_ne_zero) ▸
    ((ExactPrice.mon (2*k)).sqrt hv.le)
  have kp : 0 < k := h.pos.trans k₁
  have b : Band (p+k) (wsqueeze v x) :=
    ((h.band.dilate vs).const_smul v).mono le_rfl (by linarith only [kp])
  have hn : ray (u/v) (wsqueeze v x) t (KS3.polar χ n) ≠ 0 := by
    rwa [ray_comp_squeeze c.pos, div_mul_cancel₀ _ hv.ne']
  obtain ⟨z,hz,hz₀⟩ := hit_ray c.pos b (add_pos h.pos kp).le hn
    ((c.price_off n h₁ h₂).mono (by linarith only [k₁]))
  exact h.annular _ (fun eq => hz (by rw [wsqueeze, eq, smul_zero]))
    ((Costs.smulR vs.price hz₀).high k₁)

end

theorem makeZoomAPI [TT.KTheory] [InstallTheory] [WallMotionTheory] [KernelAPI]
    [IntegrationTheory] [RotateTheory] [PhaseTheory] [KIPTheory] [ArcTheory] [ElemTheory] :
    ZoomAPI where
  kGraviton_winst := ray_shift
  kGraviton_inst := ray_inst
  plane hu hx _ _ h := ray_integral hu hx h
  lifts_ray := ray_lifts
  support := support_ray
  price := price_ray
  arc h _ _ ht hr dt dr := arc_ray h (h.path_iso ht hr dt dr)
  polar h _ _ _ ht hc hn dm dp dn :=
    arc_ray h (h.path_characteristic ht hc hn dm dp dn)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Diamond.makeZoomAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
