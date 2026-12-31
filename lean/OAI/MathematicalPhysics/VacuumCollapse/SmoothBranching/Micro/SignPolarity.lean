module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignHClass
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hamiltonian scaling, frequency reversal and Sobolev shifts

Calculations around dilation (in particular negative dilation, which
interchanges the two wave signs). In wave formulas it suffices to
describe the canonical polarity `σ = false`, with Hamiltonian negative
for a flat wave. See `WC.p_pol`, `WC.rate_pol`, `WC.boostedRate_pol`.

Also:
* Hamilton scaling formulas (`hamVF_scale`, `hamApply_scale`)
* Sobolev shifts compose (`sobShift_add`)
* wave speed positivity and homogeneity
* homogeneous symbol calculus for time-dependent symbols (`HPath`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type}

/-! ## Dilations -/

open ContinuousLinearMap in
def dilPhaseL (c : ℝ) : PS n →L[ℝ] PS n :=
  (fst ..).prod (c • snd ..)

lemma dilPhaseL_apply (c : ℝ) (z : PS n) : dilPhaseL c z = dilPhase c z := rfl

lemma dilPhase_mul (b c : ℝ) (z : PS n) :
    dilPhase (b*c) z = dilPhase b (dilPhase c z) :=
  Prod.ext rfl (mul_smul ..)

lemma dilPhase_one (z : PS n) : dilPhase 1 z = z :=
  Prod.ext rfl (one_smul ..)

variable {c : ℝ}

lemma dilPhase_inv (hc : c ≠ 0) (z : PS n) :
    dilPhase c⁻¹ (dilPhase c z) = z := by
  rw [← dilPhase_mul, inv_mul_cancel₀ hc, dilPhase_one]

lemma dilPhase_pol_pol (σ : Bool) (z : PS n) : dilPhase (pol σ) (dilPhase (pol σ) z) = z := by
  rw [← dilPhase_mul, ← pow_two, pol_sq, dilPhase_one]

lemma dilPhase_nonzero (hc : c ≠ 0) {z : PS n} (hz : z.2 ≠ 0) :
    (dilPhase c z).2 ≠ 0 :=
  smul_ne_zero hc hz

lemma dilPhase_deckPhase (c : ℝ) (i : Λ n) (z : PS n) :
    dilPhase c (deckPhase i z) = deckPhase i (dilPhase c z) := rfl

lemma fderiv_dilPhase (hc : c ≠ 0) (a : PS n → E) (z v : PS n) :
    fderiv ℝ (a ∘ dilPhase c) z v = fderiv ℝ a (dilPhase c z) (dilPhase c v) := by
  let e : PS n ≃L[ℝ] PS n :=
    ContinuousLinearEquiv.equivOfInverse (dilPhaseL c) (dilPhaseL c⁻¹)
      (dilPhase_inv hc) (fun v => by
        rw [dilPhaseL_apply, dilPhaseL_apply, ← dilPhase_mul, mul_inv_cancel₀ hc, dilPhase_one])
  change fderiv ℝ (a ∘ e) z v = _
  rw [e.comp_right_fderiv]
  rfl

/-! ## Hamilton scaling -/

section

variable {p q : PS n → ℝ} {z : PS n}

/-- If `p(x,cξ) = c q(x,ξ)`, dilation by c intertwines Hamilton flows. -/
lemma hamVF_scale (hc : c ≠ 0)
    (hp : p ∘ dilPhase c =ᶠ[𝓝 z] c • q) :
    hamVF p (dilPhase c z) = dilPhase c (hamVF q z) := by
  have eqn (v : PS n) :
      fderiv ℝ p (dilPhase c z) (dilPhase c v) = c * fderiv ℝ q z v := by
    rw [← fderiv_dilPhase hc, hp.fderiv_eq, fderiv_const_smul_field]
    rfl
  apply Prod.ext
  · funext i
    let v : PS n := (0, Pi.single i 1)
    have dv : dilPhase c v = c • v := Prod.ext (smul_zero _).symm rfl
    apply mul_left_cancel₀ hc
    have h := eqn v
    rw [dv, map_smul] at h
    exact h
  · funext i
    let v : PS n := (Pi.single i 1, 0)
    have dv : dilPhase c v = v := Prod.ext rfl (smul_zero _)
    change - fderiv ℝ p _ v = c * (- fderiv ℝ q z v)
    rw [mul_neg]
    exact congrArg Neg.neg (by simpa only [dv] using eqn v)

lemma hamApply_scale (hc : c ≠ 0)
    (hp : p ∘ dilPhase c =ᶠ[𝓝 z] c • q) (a : PS n → E) :
    hamApply p a (dilPhase c z) = hamApply q (a ∘ dilPhase c) z := by
  rw [hamApply, hamApply, hamVF_scale hc hp, fderiv_dilPhase hc]

lemma hamVF_congr (h : p =ᶠ[𝓝 z] q) : hamVF p z = hamVF q z := by
  simp only [hamVF, h.fderiv_eq]

lemma hamApply_congr {a b : PS n → E} (hp : p =ᶠ[𝓝 z] q) (ha : a =ᶠ[𝓝 z] b) :
    hamApply p a z = hamApply q b z := by
  rw [hamApply, hamApply, hamVF_congr hp, ha.fderiv_eq]

lemma hamApply_const_smul_right (c : ℝ) (p : PS n → ℝ) (a : PS n → E) :
    hamApply p (c • a) = c • hamApply p a := by
  funext z
  rw [hamApply, fderiv_const_smul_field]
  rfl

lemma hamVF_const_smul (c : ℝ) (p : PS n → ℝ) :
    hamVF (c • p) = c • hamVF p := by
  funext z
  rw [Pi.smul_apply, hamVF, hamVF, fderiv_const_smul_field]
  refine Prod.ext rfl (funext fun i => ?_)
  exact (mul_neg ..).symm

lemma hamApply_const_smul_left (c : ℝ) (p : PS n → ℝ) (a : PS n → E) :
    hamApply (c • p) a = c • hamApply p a := by
  funext z
  rw [hamApply, hamVF_const_smul, Pi.smul_apply, map_smul]
  rfl

end

/-! ## Radial rates -/

open scoped ContDiff

section

lemma freqRad_zero : freqRad (n := n) 0 = 1 := funext fun _ => Real.rpow_zero _

lemma freqRad_dil (s c : ℝ) (z : PS n) :
    freqRad s (dilPhase c z) = |c| ^ s * freqRad s z := by
  rw [freqRad, freqRad]
  simp only [dilPhase, rad_smul]
  exact Real.mul_rpow (abs_nonneg _) (rad_nonneg _)

variable {z : PS n}

lemma freqRad_pos (hz : z.2 ≠ 0) (s : ℝ) : 0 < freqRad s z :=
  Real.rpow_pos_of_pos (rad_pos_iff.mpr hz) _

lemma freqRad_add (hz : z.2 ≠ 0) (s t : ℝ) :
    freqRad (s+t) z = freqRad s z * freqRad t z :=
  Real.rpow_add (rad_pos_iff.mpr hz) _ _

lemma contDiffAt_freqRad {k : ℕ∞ω} (hz : z.2 ≠ 0) (s : ℝ) :
    ContDiffAt ℝ k (freqRad s) z :=
  ((contDiffAt_rad hz).comp z contDiffAt_snd).rpow_const_of_ne (rad_pos_iff.mpr hz).ne'

lemma fderiv_freqRad (hz : z.2 ≠ 0) (s : ℝ) (v : PS n) :
    fderiv ℝ (freqRad s) z v = s * freqRad (s-1) z * (dir z.2 ⬝ᵥ v.2) := by
  have h := (((differentiableAt_rad hz).hasFDerivAt.comp z hasFDerivAt_snd).rpow_const
    (p := s) (.inl (rad_pos_iff.mpr hz).ne')).fderiv
  unfold freqRad
  rw [← fderiv_rad hz]
  exact congrArg (fun f => f v) h

lemma fderiv_freqRad_div (s : ℝ) (z v : PS n) :
    fderiv ℝ (freqRad s) z v / freqRad s z = s * ((dir z.2 ⬝ᵥ v.2) / rad z.2) := by
  by_cases hs : s = 0
  · subst s
    simp [freqRad_zero]
  by_cases hz : z.2 = 0
  · simp [freqRad, hz, Real.zero_rpow hs]
  rw [fderiv_freqRad hz, div_eq_iff (freqRad_pos hz _).ne',
    freqRad, freqRad, Real.rpow_sub_one (rad_pos_iff.mpr hz).ne']
  ring

end

/-- Logarithmic rate of change of radial frequency along a ray. -/
def radialRate (p : PS n → ℝ) (z : PS n) : ℝ :=
  (dir z.2 ⬝ᵥ (hamVF p z).2) / rad z.2

lemma freqRad_rate (p : PS n → ℝ) (s : ℝ) (z : PS n) :
    hamApply p (freqRad s) z / freqRad s z = s * radialRate p z :=
  fderiv_freqRad_div ..

lemma radialRate_congr {p q : PS n → ℝ} {z : PS n} (h : p =ᶠ[𝓝 z] q) :
    radialRate p z = radialRate q z := by
  rw [radialRate, radialRate, hamVF_congr h]

lemma radialRate_scale {p q : PS n → ℝ} {z : PS n} (hc : c ≠ 0)
    (hp : p ∘ dilPhase c =ᶠ[𝓝 z] c • q) :
    radialRate p (dilPhase c z) = radialRate q z := by
  have h : freqRad (n := n) 1 ∘ dilPhase c = (|c| ^ (1:ℝ)) • freqRad 1 :=
    funext (freqRad_dil 1 c)
  rw [← one_mul (radialRate p _), ← freqRad_rate, hamApply_scale hc hp, h,
    hamApply_const_smul_right, freqRad_dil, Pi.smul_apply, smul_eq_mul,
    Real.rpow_one, mul_div_mul_left _ _ (abs_ne_zero.mpr hc), freqRad_rate, one_mul]

section

variable [Fintype I] [DecidableEq I]
variable (s t : ℝ) (p : PS n → ℝ) (l : MSym n I I)

lemma sobShift_eq (z : PS n) :
    sobShift s p l z = l z + (s * radialRate p z) • 1 := by
  rw [sobShift, freqRad_rate]

lemma sobShift_zero : sobShift 0 p l = l := by
  funext z
  rw [sobShift_eq, zero_mul, zero_smul, add_zero]

lemma sobShift_add : sobShift (s+t) p l = sobShift s p (sobShift t p l) := by
  funext z
  rw [sobShift_eq, sobShift_eq, sobShift_eq, add_comm s, add_mul, add_smul, add_assoc]

lemma sobShift_add_right (l' : MSym n I I) :
    sobShift s p (l+l') = sobShift s p l + l' :=
  funext fun _ => add_right_comm ..

variable {p l} {q : PS n → ℝ} {k : MSym n I I} {z : PS n}

lemma sobShift_congr (hp : p =ᶠ[𝓝 z] q) (hl : l z = k z) :
    sobShift s p l z = sobShift s q k z := by
  rw [sobShift_eq, sobShift_eq, radialRate_congr hp, hl]

lemma sobShift_scale (hc : c ≠ 0)
    (hp : p ∘ dilPhase c =ᶠ[𝓝 z] c • q) (hl : l (dilPhase c z) = k z) :
    sobShift s p l (dilPhase c z) = sobShift s q k z := by
  rw [sobShift_eq, sobShift_eq, radialRate_scale hc hp, hl]

end

/-! ## Polarity -/

lemma inv_pol (σ : Bool) : (pol σ)⁻¹ = pol σ := by cases σ <;> simp [pol]

lemma abs_pol (σ : Bool) : |pol σ| = 1 := by cases σ <;> simp [pol]

lemma freqRad_pol (σ : Bool) (s : ℝ) (z : PS n) :
    freqRad s (dilPhase (pol σ) z) = freqRad s z := by
  rw [freqRad_dil, abs_pol, Real.one_rpow, one_mul]

section

variable (σ : Bool) (p : PS n → ℝ)

lemma pol_comp_eq :
    p ∘ dilPhase (pol σ) = pol σ • (fun x => pol σ * p (dilPhase (pol σ) x)) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sq, pol_sq, one_mul]
  rfl

lemma hamApply_pol (a : PS n → E) (z : PS n) :
    hamApply (fun x => pol σ * p (dilPhase (pol σ) x)) (fun x => a (dilPhase (pol σ) x)) z
      = hamApply p a (dilPhase (pol σ) z) :=
  (hamApply_scale (pol_ne σ) (.of_eq (pol_comp_eq σ p)) a).symm

lemma sobShift_pol [Fintype I] [DecidableEq I] (l : MSym n I I) (s : ℝ) (z : PS n) :
    sobShift s (fun x => pol σ * p (dilPhase (pol σ) x)) (fun x => l (dilPhase (pol σ) x)) z
      = sobShift s p l (dilPhase (pol σ) z) :=
  (sobShift_scale s (pol_ne σ) (.of_eq (pol_comp_eq σ p)) rfl).symm

end

/-! ## Wave formulas -/

namespace WC

variable (w w' : WC n I)

lemma D_dil (c : ℝ) (z : PS n) :
    w.D (dilPhase c z) = c * w.D z := by
  rw [D, D]
  simp only [dilPhase, dotProduct_smul, smul_eq_mul]

lemma Hsq_dil (c : ℝ) (z : PS n) :
    w.Hsq (dilPhase c z) = c ^ 2 * w.Hsq z := by
  rw [Hsq, Hsq, D_dil]
  simp only [dilPhase, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma H_dil (c : ℝ) (z : PS n) :
    w.H (dilPhase c z) = |c| * w.H z := by
  rw [H, H, Hsq_dil, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma p_dil (hc : 0 ≤ c) (σ) (z : PS n) :
    w.p σ (dilPhase c z) = c * w.p σ z := by
  rw [p, p, H_dil, D_dil, abs_of_nonneg hc]
  ring

lemma H_pol (σ : Bool) (z : PS n) : w.H (dilPhase (pol σ) z) = w.H z := by
  rw [H_dil, abs_pol, one_mul]

lemma p_pol' (σ : Bool) (z : PS n) :
    w.p false (dilPhase (pol σ) z) = pol σ * w.p σ z := by
  rw [p, p, H_pol, D_dil, pol_false, one_mul, mul_sub, ← mul_assoc, mul_neg,
    ← sq, pol_sq, one_mul]

lemma p_pol (σ : Bool) (z : PS n) :
    w.p σ z = pol σ * w.p false (dilPhase (pol σ) z) := by
  rw [p_pol', ← mul_assoc, ← sq, pol_sq, one_mul]

lemma p_sub (σ : Bool) (z : PS n) :
    w.p (!σ) z - w.p σ z = 2 * (pol σ * w.H z) := by
  rw [p, p, pol_not]
  ring

lemma H_nonneg (z : PS n) : 0 ≤ w.H z := Real.sqrt_nonneg _

namespace Hyp

variable {w} {M : ℝ}

lemma M_pos (hw : w.Hyp M) : 0 < M := zero_lt_one.trans_le hw.one_le

lemma rad_sq_le (hw : w.Hyp M) (z : PS n) :
    rad z.2 ^ 2 ≤ M * w.Hsq z := by
  rw [rad_sq]
  exact hw.pos ..

lemma Hsq_nonneg (hw : w.Hyp M) (z : PS n) : 0 ≤ w.Hsq z :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hw.rad_sq_le z)) hw.M_pos

lemma H_sq (hw : w.Hyp M) (z : PS n) : w.H z ^ 2 = w.Hsq z :=
  Real.sq_sqrt (hw.Hsq_nonneg _)

lemma rad_le_H (hw : w.Hyp M) (z : PS n) :
    rad z.2 ≤ Real.sqrt M * w.H z := by
  simpa only [H, Real.sqrt_sq (rad_nonneg _), Real.sqrt_mul hw.M_pos.le]
    using Real.sqrt_le_sqrt (hw.rad_sq_le z)

lemma H_pos (hw : w.Hyp M) {z : PS n} (hz : z.2 ≠ 0) : 0 < w.H z :=
  pos_of_mul_pos_right ((rad_pos_iff.mpr hz).trans_le (hw.rad_le_H z)) (Real.sqrt_nonneg _)

end Hyp

private lemma rateAux {M : Type} [AddCommGroup M] [Module ℝ M]
    (hc : c ≠ 0) (r p : ℝ) (a b : M) :
    (2 * (c * r))⁻¹ • (c • a - (c * p) • b) = (2 * r)⁻¹ • (a - p • b) := by
  rw [mul_smul, ← smul_sub, smul_smul, mul_left_comm 2 c, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc, mul_one]

section
variable [DecidableEq I]

private lemma rayRate_scale (hc : c ≠ 0) {σ τ : Bool} {z : PS n}
    (hp : w.p τ (dilPhase c z) = c * w.p σ z)
    (hr : pol τ * w.H (dilPhase c z) = c * (pol σ * w.H z)) :
    w.rayRate w' τ (dilPhase c z) = w.rayRate w' σ z := by
  have h : (∑ i, (dilPhase c z).2 i • w.correctedSpace w' (dilPhase c z).1 i) =
      c • ∑ i, z.2 i • w.correctedSpace w' z.1 i := by
    simp only [dilPhase, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [rayRate, rayRate, hp, hr, h, rateAux hc]
  rfl

lemma rayRate_dil (hc : 0 < c) (σ) (z : PS n) :
    w.rayRate w' σ (dilPhase c z) = w.rayRate w' σ z :=
  w.rayRate_scale w' hc.ne' (w.p_dil hc.le σ z) (by rw [H_dil, abs_of_pos hc, mul_left_comm])

lemma rayRate_pol (σ : Bool) (z : PS n) :
    w.rayRate w' σ z = w.rayRate w' false (dilPhase (pol σ) z) :=
  (w.rayRate_scale w' (pol_ne σ) (w.p_pol' σ z)
    (by rw [H_pol, pol_false, ← mul_assoc, ← sq, pol_sq])).symm

variable [Fintype I]

lemma rate_dil (hc : 0 < c) (s : ℝ) (σ) (z : PS n) :
    w.rate w' s σ (dilPhase c z) = w.rate w' s σ z :=
  sobShift_scale _ hc.ne' (.of_eq (funext (w.p_dil hc.le σ))) (w.rayRate_dil w' hc σ z)

lemma rate_pol (s : ℝ) (σ) (z : PS n) :
    w.rate w' s σ z = w.rate w' s false (dilPhase (pol σ) z) :=
  (sobShift_scale _ (pol_ne σ) (.of_eq (funext (w.p_pol' σ))) (w.rayRate_pol w' σ z).symm).symm

lemma rate_base : w.rate w' (1/2) = w.rayRate w' := by
  funext σ
  rw [rate, sub_self, sobShift_zero]

lemma rate_add (s t : ℝ) (σ) :
    w.rate w' (s+t) σ = sobShift s (w.p σ) (w.rate w' t σ) := by
  rw [rate, rate, add_sub_assoc, sobShift_add]

end

variable {m0 m1 : MSym n I I}

lemma addRate_dil (hc : 0 < c) (σ) {z : PS n}
    (h0 : m0 (dilPhase c z) = c • m0 z)
    (h1 : m1 (dilPhase c z) = m1 z) :
    w.addRate m0 m1 σ (dilPhase c z) = w.addRate m0 m1 σ z := by
  rw [addRate, addRate, H_dil, abs_of_pos hc, p_dil _ hc.le, h0, h1,
    mul_left_comm (pol σ) c, rateAux hc.ne']

lemma addRate_pol (σ) {z : PS n}
    (h0 : m0 (dilPhase (pol σ) z) = pol σ • m0 z)
    (h1 : m1 (dilPhase (pol σ) z) = m1 z) :
    w.addRate m0 m1 σ z = w.addRate m0 m1 false (dilPhase (pol σ) z) := by
  have hr : pol false * w.H (dilPhase (pol σ) z) = pol σ * (pol σ * w.H z) := by
    rw [pol_false, H_pol, ← mul_assoc, ← sq, pol_sq]
  rw [addRate, addRate, p_pol', h0, h1, hr, rateAux (pol_ne σ)]

variable [DecidableEq I] [Fintype I]

lemma boostedRate_dil (hc : 0 < c) (s : ℝ) (σ) {z : PS n}
    (h0 : m0 (dilPhase c z) = c • m0 z)
    (h1 : m1 (dilPhase c z) = m1 z) :
    w.boostedRate w' m0 m1 s σ (dilPhase c z) = w.boostedRate w' m0 m1 s σ z :=
  congrArg₂ (· + ·) (w.rate_dil w' hc s σ z) (w.addRate_dil hc σ h0 h1)

lemma boostedRate_pol (s : ℝ) (σ) {z : PS n}
    (h0 : m0 (dilPhase (pol σ) z) = pol σ • m0 z)
    (h1 : m1 (dilPhase (pol σ) z) = m1 z) :
    w.boostedRate w' m0 m1 s σ z =
      w.boostedRate w' m0 m1 s false (dilPhase (pol σ) z) :=
  congrArg₂ (· + ·) (w.rate_pol w' s σ z) (w.addRate_pol σ h0 h1)

variable (m0 m1)

lemma boostedRate_base (σ) :
    w.boostedRate w' m0 m1 (1/2) σ = w.rayRate w' σ + w.addRate m0 m1 σ := by
  rw [boostedRate, rate_base]

lemma boostedRate_add (s t : ℝ) (σ) :
    w.boostedRate w' m0 m1 (s+t) σ = sobShift s (w.p σ) (w.boostedRate w' m0 m1 t σ) := by
  rw [boostedRate, boostedRate, sobShift_add_right, rate_add]

end WC

/-! ## Time-dependent homogeneous symbols -/

open Function

variable {T : Set ℝ} {k : ℕ} {m l d : ℝ}

lemma HClass.comp_dil {a : PS n → E} (ha : HClass k m a) (hc : c ≠ 0) :
    HClass k m (a ∘ dilPhase c) where
  cd hz := (ha.cd (dilPhase_nonzero hc hz)).comp _ (dilPhaseL c).contDiff.contDiffAt
  dil hz _ hr := by
    rw [comp_apply, ← dilPhase_mul, mul_comm, dilPhase_mul]
    exact ha.dil (dilPhase_nonzero hc hz) hr
  deck hz i := by
    rw [comp_apply, dilPhase_deckPhase]
    exact ha.deck (dilPhase_nonzero hc hz) i

lemma HClass.path {a : PS n → E} (ha : HClass k m a) :
    HPath T k m (fun _ => a) :=
  ⟨fun _ _ hz => (ha.cd hz).comp _ contDiffAt_snd,
   fun _ _ hz => ha.dil hz, fun _ _ hz => ha.deck hz⟩

namespace HPath

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {a b : ℝ → PS n → E} {u : ℝ → PS n → F}

lemma slice (ha : HPath T k m a) {t : ℝ} (ht : t ∈ T) :
    HClass k m (a t) :=
  ⟨fun hz => (ha.cd ht hz).comp _ (contDiffAt_const.prodMk contDiffAt_id),
   ha.dil ht, ha.deck ht⟩

lemma mkSlice
    (cd : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 → ContDiffAt ℝ k (uncurry a) (t,z))
    (h : ∀ t ∈ T, HClass k m (a t)) :
    HPath T k m a :=
  ⟨fun ht => fun hz => cd _ ht _ hz, fun ht => (h _ ht).dil, fun ht => (h _ ht).deck⟩

lemma of_le (ha : HPath T k m a) {j : ℕ} (hj : j ≤ k) : HPath T j m a :=
  ⟨fun ht => fun hz => (ha.cd ht hz).of_le (Nat.cast_le.mpr hj), ha.dil, ha.deck⟩

lemma restrict (ha : HPath T k m a) {S} (hs : S ⊆ T) : HPath S k m a :=
  ⟨fun ht => ha.cd (hs ht), fun ht => ha.dil (hs ht), fun ht => ha.deck (hs ht)⟩

lemma order (ha : HPath T k m a) (h : m = l) : HPath T k l a := h ▸ ha

lemma comp_dil (ha : HPath T k m a) (hc : c ≠ 0) :
    HPath T k m (fun t => a t ∘ dilPhase c) :=
  mkSlice
    (fun t ht z hz => (ha.cd ht (dilPhase_nonzero hc hz)).comp (t,z)
      (contDiffAt_fst.prodMk ((dilPhaseL c).contDiff.contDiffAt.comp _ contDiffAt_snd)))
    (fun _ ht => (ha.slice ht).comp_dil hc)

protected lemma zero : HPath T k m (fun _ (_ : PS n) => (0 : E)) :=
  HClass.zero.path

protected lemma const (x : E) : HPath T k 0 (fun _ (_ : PS n) => x) :=
  (HClass.const x).path

protected lemma add (ha : HPath T k m a) (hb : HPath T k m b) :
    HPath T k m (fun t z => a t z + b t z) :=
  mkSlice (fun _ ht _ hz => (ha.cd ht hz).add (hb.cd ht hz))
    (fun _ ht => (ha.slice ht).add (hb.slice ht))

protected lemma sub (ha : HPath T k m a) (hb : HPath T k m b) :
    HPath T k m (fun t z => a t z - b t z) :=
  mkSlice (fun _ ht _ hz => (ha.cd ht hz).sub (hb.cd ht hz))
    (fun _ ht => (ha.slice ht).sub (hb.slice ht))

protected lemma sum {α : Type*} {s : Finset α} {v : α → ℝ → PS n → E}
    (h : ∀ i ∈ s, HPath T k m (v i)) :
    HPath T k m (fun t z => ∑ i ∈ s, v i t z) :=
  mkSlice (fun _ ht _ hz => ContDiffAt.sum (fun i hi => (h i hi).cd ht hz))
    (fun _ ht => HClass.sum fun i hi => (h i hi).slice ht)

lemma map (ha : HPath T k m a) (L : E →L[ℝ] F) :
    HPath T k m (fun t z => L (a t z)) :=
  mkSlice (fun _ ht _ hz => L.contDiff.contDiffAt.comp _ (ha.cd ht hz))
    (fun _ ht => (ha.slice ht).map L)

lemma op (ha : HPath T k m a) (hu : HPath T k l u)
    (L : E → F → G) (hL : ContDiff ℝ k (uncurry L))
    (hd : ∀ r : ℝ, 0 < r → ∀ x y, L (r ^ m • x) (r ^ l • y) = r ^ d • L x y) :
    HPath T k d (fun t z => L (a t z) (u t z)) :=
  mkSlice (fun _ ht _ hz => hL.contDiffAt.comp _ ((ha.cd ht hz).prodMk (hu.cd ht hz)))
    (fun _ ht => (ha.slice ht).op (hu.slice ht) L hL hd)

lemma bilinear (ha : HPath T k m a) (hu : HPath T k l u)
    (L : E →L[ℝ] F →L[ℝ] G) :
    HPath T k (m+l) (fun t z => L (a t z) (u t z)) :=
  mkSlice (fun _ ht _ hz => (L.contDiff.contDiffAt.comp _ (ha.cd ht hz)).clm_apply (hu.cd ht hz))
    (fun _ ht => (ha.slice ht).bilinear (hu.slice ht) L)

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected lemma smul {r : ℝ → PS n → R}
    (hr : HPath T k m r) (ha : HPath T k l a) :
    HPath T k (m+l) (fun t z => r t z • a t z) :=
  hr.bilinear ha (ContinuousLinearMap.lsmul ..)

lemma const_smul (ha : HPath T k m a) (r : R) :
    HPath T k m (fun t z => r • a t z) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R r)

end

/-! ### Derivatives -/

lemma cd_fderiv (ha : HPath T (k+1) m a)
    {t : ℝ} (ht : t ∈ T) {z : PS n} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ k (fun x : ℝ × PS n => fderiv ℝ (a x.1) x.2) (t,z) :=
  ContDiffAt.fderiv (f := fun x => a x.1)
    ((ha.cd ht hz).comp ((t,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd (by simp)

protected lemma px (ha : HPath T (k+1) m a) (i : Fin n) :
    HPath T k m (fun t => px i (a t)) :=
  mkSlice (fun _ ht _ hz => (ha.cd_fderiv ht hz).clm_apply contDiffAt_const)
    (fun _ ht => (ha.slice ht).px i)

protected lemma pξ (ha : HPath T (k+1) m a) (i : Fin n) :
    HPath T k (m - 1) (fun t => pξ i (a t)) :=
  mkSlice (fun _ ht _ hz => (ha.cd_fderiv ht hz).clm_apply contDiffAt_const)
    (fun _ ht => (ha.slice ht).pξ i)

lemma cd_hTime (ha : HPath T (k+1) m a)
    {t : ℝ} (ht : t ∈ T) {z : PS n} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ k (uncurry (hTime a)) (t,z) :=
  (ContDiffAt.fderiv (f := fun x s => a s x.2)
    ((ha.cd ht hz).comp ((t,z),t) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    contDiffAt_fst (by simp)).clm_apply contDiffAt_const

lemma diff (ha : HPath T k m a) (hk : 1 ≤ k)
    {t : ℝ} (ht : t ∈ T) {z : PS n} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (uncurry a) (t,z) :=
  (ha.cd ht hz).differentiableAt (by exact_mod_cast Nat.ne_of_gt hk)

lemma deriv (ha : HPath T k m a) (hk : 1 ≤ k)
    {t : ℝ} (ht : t ∈ T) {z : PS n} (hz : z.2 ≠ 0) :
    HasDerivAt (fun s => a s z) (hTime a t z) t :=
  ((ha.diff hk ht hz).comp (f := fun s => (s,z)) t
    (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt

protected lemma hTime (ha : HPath T (k+1) m a) (hu : UniqueDiffOn ℝ T) :
    HPath T k m (hTime a) := by
  have hk := Nat.succ_pos k
  refine ⟨fun ht => ha.cd_hTime ht, ?_, ?_⟩
  · intro t ht z hz r hr
    exact (hu t ht).eq_deriv T
      (ha.deriv hk ht (dilPhase_nonzero hr.ne' hz)).hasDerivWithinAt
      (((ha.deriv hk ht hz).const_smul _).hasDerivWithinAt.congr
        (fun _ hs => ha.dil hs hz hr) (ha.dil ht hz hr))
  · intro t ht z hz i
    exact (hu t ht).eq_deriv T
      (ha.deriv hk ht (z := deckPhase i z) hz).hasDerivWithinAt
      ((ha.deriv hk ht hz).hasDerivWithinAt.congr
        (fun _ hs => ha.deck hs hz i) (ha.deck ht hz i))

/-! ### Matrices -/

section

variable {J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {v : ℝ → MSym n J K} {w : ℝ → MSym n I J}

lemma mmul (hv : HPath T k m v) (hw : HPath T k l w) :
    HPath T k (m+l) (fun t z => v t z * w t z) :=
  hv.bilinear hw cmatMulL

protected lemma conjTranspose (hv : HPath T k m v) :
    HPath T k m (fun t z => (v t z)ᴴ) :=
  hv.map cmatStarL

protected lemma pbracket (hv : HPath T (k+1) m v) (hw : HPath T (k+1) l w) :
    HPath T k (m+l-1) (fun t => pbracket (v t) (w t)) :=
  HPath.sum fun j _ =>
    (((hv.pξ j).mmul (hw.px j)).order (sub_add_eq_add_sub ..)).sub
      (((hv.px j).mmul (hw.pξ j)).order (add_sub_assoc ..).symm)

end

/-! ### Hamiltonian -/

variable {p : ℝ → PS n → ℝ}

protected lemma hamApply (hp : HPath T (k+1) m p) (ha : HPath T (k+1) l a) :
    HPath T k (m+l-1) (fun t => hamApply (p t) (a t)) := by
  simp only [hamApply_eq]
  exact HPath.sum fun j _ =>
    (((hp.pξ j).smul (ha.px j)).order (sub_add_eq_add_sub ..)).sub
      (((hp.px j).smul (ha.pξ j)).order (add_sub_assoc ..).symm)

protected lemma radialRate (hp : HPath T (k+1) 1 p) :
    HPath T k 0 (fun t => radialRate (p t)) := by
  have e : (fun t => radialRate (p t)) =
      fun t z => hamApply (p t) (freqRad 1) z • freqRad (-1) z := by
    funext t z
    rw [← one_mul (radialRate _ _), ← freqRad_rate, smul_eq_mul, div_eq_mul_inv]
    rw [freqRad, freqRad, Real.rpow_neg (rad_nonneg _)]
  rw [e]
  exact ((hp.hamApply (HClass.freqRad 1).path).smul (HClass.freqRad (-1)).path).order (by norm_num)

protected lemma sobShift [Fintype I] [DecidableEq I]
    {v : ℝ → MSym n I I} (hp : HPath T (k+1) 1 p) (hv : HPath T k 0 v) (s : ℝ) :
    HPath T k 0 (fun t => sobShift s (p t) (v t)) := by
  rw [show (fun t => sobShift s (p t) (v t)) =
      fun t z => v t z + (s * radialRate (p t) z) • 1
      from funext fun t => funext (sobShift_eq s _ _)]
  exact hv.add (((hp.radialRate.const_smul s).smul (HPath.const 1)).order (zero_add _))

end HPath

/-! ## Along curves -/

section

variable {a : ℝ → PS n → E} {t : ℝ}

lemma fderiv_hTime {z : PS n} (ha : DifferentiableAt ℝ (uncurry a) (t,z)) (v : PS n) :
    fderiv ℝ (uncurry a) (t,z) (1,v) = hTime a t z + fderiv ℝ (a t) z v := by
  have h1 : hTime a t z = fderiv ℝ (uncurry a) (t,z) (1,0) :=
    (ha.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,z)) t
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have h2 : fderiv ℝ (a t) z v = fderiv ℝ (uncurry a) (t,z) (0,v) := by
    have h := ha.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id _))
    exact DFunLike.congr_fun h.fderiv v
  rw [h1, h2, ← map_add]
  exact congrArg _ (Prod.ext (add_zero _).symm (zero_add _).symm)

variable {z : ℝ → PS n} {p : PS n → ℝ}

lemma advect (ha : DifferentiableAt ℝ (uncurry a) (t,z t))
    (h : HasDerivAt z (hamVF p (z t)) t) :
    HasDerivAt (fun s => a s (z s)) (hTime a t (z t) + hamApply p (a t) (z t)) t := by
  rw [hamApply, ← fderiv_hTime ha]
  exact ha.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,z s)) t ((hasDerivAt_id _).prodMk h)

lemma advectWithin (ha : DifferentiableAt ℝ (uncurry a) (t,z t))
    (h : HasDerivWithinAt z (hamVF p (z t)) T t) :
    HasDerivWithinAt (fun s => a s (z s)) (hTime a t (z t) + hamApply p (a t) (z t)) T t := by
  rw [hamApply, ← fderiv_hTime ha]
  exact ha.hasFDerivAt.comp_hasDerivWithinAt (f := fun s => (s,z s)) t
    ((hasDerivAt_id _).hasDerivWithinAt.prodMk h)

end

namespace Hamilton

variable {p : ℝ → PS n → ℝ}

lemma restrict (hp : Hamilton T k p) {S} (hs : S ⊆ T) (ho : IsOpen S)
    (hc : IsPreconnected S) : Hamilton S k p :=
  ⟨ho, hc, hp.one, hp.path.restrict hs⟩

lemma of_le (hp : Hamilton T k p) {j : ℕ} (hj : 1 ≤ j) (h : j ≤ k) : Hamilton T j p :=
  ⟨hp.isOpen, hp.conn, hj, hp.path.of_le (Nat.succ_le_succ h)⟩

lemma scale (hp : Hamilton T k p) (hc : c ≠ 0) (r : ℝ) :
    Hamilton T k (fun t z => r * p t (dilPhase c z)) :=
  ⟨hp.isOpen, hp.conn, hp.one, (hp.path.comp_dil hc).const_smul r⟩

end Hamilton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
