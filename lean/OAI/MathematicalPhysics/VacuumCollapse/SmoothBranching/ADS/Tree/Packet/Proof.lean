module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Packet calculus

Proof of the calibration packet API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Packet.Proof

set_option autoImplicit false

noncomputable section

section

open Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate Real CartVolume
open scoped FastInstances FastInstances.Normed FastComplex

attribute [local irreducible] ip2 norm2 spn

/-! ## High-leg energy

Use the exact coherent-state energy variance before projection.
-/

namespace Variance

open Osc Matrix

variable (Z : V 4 × V 4)

def wave := disp Z oscVac

def d := pairing Z Z / 2

def eta := number (wave Z) - (d Z : ℂ) • wave Z

theorem unit : (1 : CM 4)ᴴ * 1 = 1 := by simp

theorem dot : star (label Z) ⬝ᵥ label Z = d Z := by
  simpa only [conjTranspose_one, one_mulVec, dispPair_self, Complex.ofReal_zero,
    mul_zero, add_zero, d, Complex.ofReal_div, Complex.ofReal_ofNat]
    using Osc.Proof.dot_label_rotated unit Z Z

theorem ip_wave : ip2 (wave Z) (wave Z) = 1 := by
  rw [ip2_self, wave, norm2_disp, norm2_oscVac, one_pow, Complex.ofReal_one]

theorem rapid [SchAPI] : Rapid (wave Z) := rapid_oscVac.disp _

theorem eigen [OscAPI] i : annih 1 i (wave Z) = label Z i • wave Z := by
  rw [wave, annih_coherent, conjTranspose_one, one_mulVec]

variable [SchAPI] [OscAPI]

theorem rapid_eta : Rapid (eta Z) :=
  (rapOp_number.rapid (rapid Z)).sub ((rapid Z).smul _)

def term i := label Z i • create 1 i (wave Z)

theorem rapid_term i : Rapid (term Z i) :=
  ((rapOp_create _ _).rapid (rapid Z)).smul _

theorem num : number (wave Z) = ∑ i, term Z i := by
  rw [number_eq unit (rapid Z)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eigen, create_smul _ _ (rapid Z), term]

theorem ip {b} (hb : Rapid b) :
    ip2 (eta Z) b =
      ∑ i, conj (label Z i) * (ip2 (wave Z) (annih 1 i b) - label Z i * ip2 (wave Z) b) := by
  rw [eta, (rapObs_ip2' hb).sub (rapOp_number.rapid (rapid Z)) ((rapid Z).smul _),
    num, (rapObs_ip2' hb).sum (fun i _ ↦ rapid_term Z i), ip2_smul_left, Complex.conj_ofReal,
    ← dot, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [term, ip2_smul_left, ip_create _ _ (rapid Z) hb, Pi.star_apply,
      Complex.star_def, mul_sub, mul_assoc]

theorem orth : ip2 (eta Z) (wave Z) = 0 := by
  rw [ip Z (rapid Z)]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [eigen, ip2_smul_right, sub_self, mul_zero]

theorem ip_raise j : ip2 (eta Z) (create 1 j (wave Z)) = conj (label Z j) := by
  have hc := (rapOp_create 1 j).rapid (rapid Z)
  rw [ip Z hc, Finset.sum_eq_single j]
  · rw [annih_create unit _ _ (rapid Z), eigen, create_smul _ _ (rapid Z), ite_eq_left rfl,
      (rapid Z).ip2_add_right (hc.smul _) (rapid Z), ip2_smul_right, ip_wave,
      add_sub_cancel_left, mul_one]
  · intro i _ ne
    rw [annih_create unit _ _ (rapid Z), eigen, create_smul _ _ (rapid Z), ite_eq_right ne,
      add_zero, ip2_smul_right, sub_self, mul_zero]
  · simp

theorem norm : norm2 (eta Z) = √(d Z) := by
  rw [← Real.sqrt_sq (norm2_nonneg (eta Z))]
  congr 1
  apply Complex.ofReal_injective
  rw [← ip2_self]
  conv_lhs => arg 2; rw [eta]
  rw [(rapid_eta Z).rapObs_ip2.sub (rapOp_number.rapid (rapid Z)) ((rapid Z).smul _),
    ip2_smul_right, orth, mul_zero, sub_zero, num,
    (rapid_eta Z).rapObs_ip2.sum (fun i _ ↦ rapid_term Z i), ← dot, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [term, ip2_smul_right, ip_raise, Pi.star_apply, Complex.star_def, mul_comm]

theorem matrix {g} (hg : Grav.State g) :
    ip2 g (Grav.energy (coherent Z.1 Z.2)) =
      ((d Z : ℂ)/2 + 1) * ip2 g (coherent Z.1 Z.2) +
      ip2 g (eta Z) / ↑(weight Z.1 Z.2) / 2 := by
  have drop f (hf : Rapid f) : ip2 g (Grav.proj f) = ip2 g f := by
    rw [← Grav.ip2_proj hg.rapid hf, hg.proj_eq]
  have hc : coherent Z.1 Z.2 = (weight Z.1 Z.2 : ℂ)⁻¹ • Grav.proj (wave Z) := by
    rw [coherent, weight, Grav.coherent_eq, ← Complex.ofReal_inv, Complex.coe_smul]
    rfl
  rw [hc, Grav.energy_smul (Grav.state_proj (rapid Z)).rapid, Grav.energy_proj (rapid Z),
    ip2_smul_right, ip2_smul_right, drop _ (rapid Z),
    drop _ (Grav.rapOp_energy.rapid (rapid Z)), Grav.Proof.energy_number,
    eta, hg.rapid.rapObs_ip2.add ((rapOp_number.rapid (rapid Z)).smul _) (rapid Z),
    hg.rapid.rapObs_ip2.sub (rapOp_number.rapid (rapid Z)) ((rapid Z).smul _),
    ip2_smul_right, ip2_smul_right]
  ring

theorem limit {z : ℕ → V 4 × V 4} {r : ℕ → ℝ} {g : ℕ → GravOsc} {s : ℝ} {t : ℂ}
    (hg : ∀ m, Grav.State (g m)) (hn : ∀ᶠ m in atTop, norm2 (g m) = 1)
    (hr : Tendsto r atTop atTop)
    (hd : Tendsto (fun m ↦ d (z m)/r m^2) atTop (𝓝 s))
    (hw : Tendsto (fun m ↦ r m * weight (z m).1 (z m).2) atTop atTop)
    (ht : Tendsto (fun m ↦ ip2 (g m) (coherent (z m).1 (z m).2)) atTop (𝓝 t)) :
    Tendsto (fun m ↦ ip2 (g m) (Grav.energy (coherent (z m).1 (z m).2)) / (r m:ℂ)^2)
      atTop (𝓝 ((s:ℂ) / 2 * t)) := by
  have he : Tendsto (fun m ↦ ip2 (g m) (eta (z m)) / ↑(weight (z m).1 (z m).2) / (r m:ℂ)^2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hd.sqrt.div_atTop hw)
    filter_upwards [hn, hr.eventually (eventually_gt_atTop 0)] with m hm hp
    have h := (hg m).rapid.ip2_le (rapid_eta (z m))
    rw [hm, norm, one_mul] at h
    have wn : 0 ≤ weight (z m).1 (z m).2 := norm2_nonneg _
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le, div_div _ (r m), ← mul_assoc, ← sq,
      norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le, norm_div,
      Complex.norm_real, Real.norm_of_nonneg wn, div_div, mul_comm _ (r m ^ 2)]
    exact div_le_div_of_nonneg_right h (by positivity)
  have h₀ := (hr.inv_tendsto_atTop.ofReal).pow 2
  have u := (((hd.ofReal.div_const 2).add h₀).mul ht).add (he.div_const 2)
  rw [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, add_zero] at u
  refine u.congr fun m ↦ ?_
  rw [matrix (z m) (hg m), Pi.inv_apply]
  push_cast
  ring

theorem high_energy {a ξ : V 4} {p} (hp : 2 ≤ p) (hor : Horizontal a ξ)
    (ha : rad a ≠ 0) (hx : rad ξ ≠ 0) (s : Bool) :
    Tendsto
      (fun m ↦ ip2 (high (mirror s a) (mirror s ξ) p m) (Grav.energy (high a ξ p m)) /
        (m:ℂ)^(2*p))
      atTop (𝓝 (if s then 0 else ↑(pairing ξ ξ / 4))) := by
  have hr : Tendsto (fun m : ℕ ↦ (m:ℝ)^p) atTop atTop :=
    (tendsto_pow_atTop (by omega : p ≠ 0)).comp tendsto_natCast_atTop_atTop
  have e : (if s then 0 else (↑(pairing ξ ξ / 4) : ℂ)) =
      (↑(pairing ξ ξ / 2) : ℂ) / 2 * if s then 0 else 1 := by
    push_cast
    split_ifs <;> ring
  rw [e, mul_comm 2 p]
  simp_rw [pow_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow _ p]
  refine limit (z := fun m ↦ ((m:ℝ) • a, (m:ℝ)^p • ξ)) (fun _ ↦ state_high ..)
    (norm_high hp (hor.mirror s) (rad_mirror_ne hx s)) hr ?_ ?_ (ip_high hp hor ha hx s)
  · have h := ((((tendsto_nat_over_pow hp).pow 2).mul_const (pairing a a)).add_const
      (pairing ξ ξ)).div_const 2
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [d, pairing_prod, smul_pairing, pairing_smul]
    field_simp
  · have h := (high_norm_asym hp hor hx).pos_mul_atTop (mass_pos hx)
      (Real.tendsto_sqrt_atTop.comp hr)
    refine h.congr fun m ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]

end Variance

/-! ## Low leg: measurable homogeneous weights -/

namespace Low

open Spin (phase)
variable {a b : V 4} {δ : ℝ}

def Far (δ : ℝ) (b : V 4) (m : ℕ) (x : V 4) :=
  ∀ t, m * δ ≤ ‖phase t x - (m:ℝ) • b‖

theorem far_vac (hd : 0 < δ) (b : V 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < (m:ℝ) → ∀ x, Far δ b m x → ∀ t,
      ‖oscVac (phase t x - (m:ℝ) • b)‖ ≤ C / ((m:ℝ)^3 * (1+‖x‖)^k) := by
  let A := orthoSize (V 4)
  have hA : 0 < A := orthoSize_pos _
  let B := 1 + A * (1 + δ⁻¹ * ‖b‖)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(δ⁻¹^3 * B^k) * spn (3+k) (oscVac (E := V 4)),
    mul_nonneg (by positivity) (spn_nonneg ..), fun m hm x h t ↦ ?_⟩
  let y := phase t x - (m:ℝ) • b
  have my : (m:ℝ) ≤ δ⁻¹ * (1 + ‖y‖) := by
    rw [le_inv_mul_iff₀ hd, mul_comm]
    exact (h t).trans (le_add_of_nonneg_left zero_le_one)
  have z : ‖phase t x‖ ≤ ‖y‖ + m * ‖b‖ := by
    rw [← Real.norm_of_nonneg hm.le, ← norm_smul]
    exact norm_le_norm_sub_add _ _
  have xy : 1 + ‖x‖ ≤ B * (1 + ‖y‖) := by
    have xo : ‖x‖ ≤ A * ‖phase t x‖ := (ortho_phase t).norm_ge x
    unfold B
    linarith only [xo, mul_le_mul_of_nonneg_left z hA.le, hA, norm_nonneg y,
      mul_le_mul_of_nonneg_right my (show 0 ≤ A * ‖b‖ by positivity)]
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (δ⁻¹ * (1+‖y‖))^3 * (B * (1+‖y‖))^k * ‖oscVac y‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (rapid_oscVac.norm_bound (3+k) y) (by positivity)

variable [SchAPI] [OscAPI]

theorem pointwise (hb : rad b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ x B,
      (∀ t, ‖oscVac (phase t x - (m:ℝ) • b)‖ ≤ B) →
        ‖low b m x‖ ≤ (C * m) * B := by
  obtain ⟨C,hC,h⟩ := (normalized_low hb).poly
  refine ⟨C,hC.le,?_⟩
  filter_upwards [h] with m hm x B hB
  rw [pow_one] at hm
  rw [low, coherent, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm2_nonneg _))]
  refine mul_le_mul hm ?_ (norm_nonneg _) (by positivity)
  rw [Grav.proj_apply_angle]
  refine (norm_integral_le_of_norm_le_const (C:=B) (.of_forall fun t ↦ ?_)).trans (by simp)
  rw [Grav.twist, norm_mul, norm_pow, norm_cis, one_pow, one_mul, Grav.coherent_eq, norm_disp]
  exact hB t

theorem tail (ha : rad a ≠ 0) (hb : rad b ≠ 0) (hd : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ x, Far δ b m x →
      ‖low a m x‖ * ‖low b m x‖ ≤ (C / m) / (1+‖x‖)^k := by
  obtain ⟨A,hA,ga⟩ := pointwise ha
  obtain ⟨B,hB,gb⟩ := pointwise hb
  obtain ⟨D,hD,gd⟩ := far_vac hd b k
  let S := spn 0 (oscVac (E := V 4))
  have hS : 0 ≤ S := spn_nonneg ..
  refine ⟨A*S*B*D, by positivity, ?_⟩
  filter_upwards [ga,gb,eventually_gt_atTop 0] with m hm hm' hp x hx
  refine (mul_le_mul (hm x S (fun _ ↦ rapid_oscVac.norm_le 0 _))
    (hm' x _ (gd m (by positivity) x hx)) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp (discharger := assumption)

end Low

namespace Low

open Spin (phase)
variable {F : V 4 → ℝ} {k : ℕ} {a b : V 4}

def err (F : V 4 → ℝ) (b : V 4) (m : ℕ) (x : V 4) := F x / (m:ℝ)^2 - F b

theorem near
    (hi : ∀ t x, F (phase t x) = F x)
    (hs : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r^2 * F x)
    (hc : ContinuousAt F b) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ m : ℕ, 0 < (m:ℝ) → ∀ x, ¬Far δ b m x → ‖err F b m x‖ ≤ ε := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨δ,hd,fun m hm x hx ↦ ?_⟩
  obtain ⟨t,ht⟩ := not_forall.mp hx
  let y := (m:ℝ)⁻¹ • phase t x
  have my : (m:ℝ) • y = phase t x := smul_inv_smul₀ hm.ne' _
  have yb : dist y b < δ := by
    rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ hm,
      ← Real.norm_of_nonneg hm.le, ← norm_smul, smul_sub, my, Real.norm_of_nonneg hm.le]
    exact lt_of_not_ge ht
  rw [err, ← hi t, ← my, hs _ hm, mul_div_cancel_left₀ _ (by positivity),
    ← dist_eq_norm]
  exact (h yb).le

theorem envelope (hf : Integrable (fun x ↦ F x / (1+‖x‖)^k)) (b) :
    ∃ d, Integrable d ∧ ∀ m : ℕ, 1 ≤ (m:ℝ) → ∀ x,
      ‖err F b m x‖ / (1+‖x‖)^(k+5) ≤ d x := by
  have h5 : Integrable (fun x : V 4 ↦ ‖F b‖ / (1+‖x‖)^5) := by
    have hd : (Module.finrank ℝ (V 4) : ℝ) < ↑(5 : ℕ) := by norm_num [V]
    refine ((integrable_one_add_norm hd).const_mul ‖F b‖).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
  refine ⟨_,hf.norm.add h5,fun m hm x ↦ ?_⟩
  rw [Pi.add_apply, norm_div, Real.norm_of_nonneg (show 0 ≤ (1+‖x‖)^k by positivity)]
  have h : ‖err F b m x‖ ≤ ‖F x‖ + ‖F b‖ := by
    refine (norm_sub_le ..).trans (add_le_add ?_ le_rfl)
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hm)
  refine (div_le_div_of_nonneg_right h (show 0 ≤ (1+‖x‖)^(k+5) by positivity)).trans ?_
  rw [add_div]
  have : 1 ≤ 1+‖x‖ := by simp
  gcongr <;> omega

variable {u v : GravOsc}

theorem weighted (hf : Integrable (fun x ↦ F x / (1+‖x‖)^k)) (hu : Rapid u) :
    Integrable (fun x ↦ u x * F x) := by
  have h : Continuous (fun x ↦ u x * ↑((1+‖x‖)^k)) :=
    hu.continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_norm).pow k))
  refine (hf.ofReal.bdd_mul (c:=spn k u) h.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)).congr (.of_forall fun x ↦ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    exact hu.norm_bound k x
  · change u x * ↑((1+‖x‖)^k) * ↑(F x / _) = _
    rw [mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity)]

variable [SchAPI]

theorem int_sq (hu : Rapid u) : Integrable (fun x ↦ ‖u x‖^2) := by
  refine (hu.mul hu).integrable.norm.congr (.of_forall fun x ↦ ?_)
  simp only [norm_mul, sq]

theorem pair_bound (hu : Rapid u) (hv : Rapid v) (nu : norm2 u = 1) (nv : norm2 v = 1)
    {g : V 4 → ℝ} {d : V 4 → ℝ} {ε : ℝ} (he : 0 ≤ ε) (hd : Integrable d)
    (h : ∀ x, ‖u x‖ * ‖v x‖ * ‖g x‖ ≤ ε * (‖u x‖ * ‖v x‖) + d x) :
    ‖∫ x, conj (u x) * v x * g x‖ ≤ ε + ∫ x, d x := by
  have hi := ((int_sq hu).add (int_sq hv)).const_mul (ε/2)
  refine le_trans (norm_integral_le_of_norm_le (hi.add hd) (.of_forall fun x ↦ ?_)) ?_
  · rw [norm_mul, Complex.norm_real, norm_mul, Complex.norm_conj]
    simp only [Pi.add_apply]
    refine (h x).trans ?_
    linarith only [mul_nonneg he (sq_nonneg (‖u x‖ - ‖v x‖))]
  · rw [integral_add' hi hd, integral_const_mul, integral_add' (int_sq hu) (int_sq hv),
      ← norm2_sq, ← norm2_sq, nu, nv]
    exact le_of_eq (by ring)

variable (hf : Integrable (fun x ↦ F x / (1+‖x‖)^k))
include hf

theorem pair_err (hu : Rapid u) (hv : Rapid v) (m) :
    (∫ x, conj (u x) * v x * ↑(err F b m x)) =
      (∫ x, conj (u x) * v x * F x) / (m:ℂ)^2 - ip2 u v * F b := by
  have hr := hu.conj.mul hv
  rw [ip2, ← integral_mul_const, ← integral_div,
    ← integral_sub ((weighted hf hr).div_const _) (hr.integrable.mul_const _)]
  apply integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [err, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_sub, mul_div_assoc]

variable [OscAPI]
  (hi : ∀ t x, F (phase t x) = F x)
  (hs : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r^2 * F x)

include hi hs

theorem limit (ha : rad a ≠ 0) (hb : rad b ≠ 0) (hc : ContinuousAt F b) :
    Tendsto (fun m ↦ ∫ x, conj (low a m x) * low b m x * ↑(err F b m x)) atTop (𝓝 0) := by
  obtain ⟨d,hd,gd⟩ := envelope hf b
  refine Metric.tendsto_nhds.mpr (fun ε he ↦ ?_)
  obtain ⟨δ,hδ,n⟩ := near hi hs hc (half_pos he)
  obtain ⟨C,hC,t⟩ := tail ha hb hδ (k+5)
  have h : Tendsto (fun m : ℕ ↦ ε / 2 + C / m * ∫ x, d x) atTop (𝓝 (ε/2)) := by
    simpa only [zero_mul, add_zero] using
      (((tendsto_natCast_atTop_atTop.const_div_atTop C).mul_const (∫ x, d x)).const_add (ε/2))
  filter_upwards [norm_low ha, norm_low hb, eventually_ge_atTop 1, t,
    h.eventually (gt_mem_nhds (half_lt_self he))] with m na nb hm ht hp
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hp
  rw [← integral_const_mul]
  refine pair_bound (state_low ..).rapid (state_low ..).rapid na nb (half_pos he).le
    (hd.const_mul _) (fun x ↦ ?_)
  have hx := gd m m1 x
  by_cases hfar : Far δ b m x
  · apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (ht x hfar) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  · have dx : 0 ≤ d x := le_trans (by positivity) hx
    rw [mul_comm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (n m (by positivity) x hfar) (by positivity)) (by positivity)

theorem weighted_limit (hb : rad b ≠ 0) (hc : ContinuousAt F b) (s : Bool) :
    Tendsto (fun m ↦ (∫ x, conj (low (mirror s b) m x) * low b m x * F x) / (m:ℂ)^2)
      atTop (𝓝 (if s then 0 else (F b : ℂ))) := by
  have h := (limit hf hi hs (rad_mirror_ne hb s) hb hc).add ((ip_low hb s).mul_const ↑(F b))
  rw [zero_add, ite_mul, zero_mul, one_mul] at h
  exact h.congr (fun m ↦ by rw [pair_err hf (state_low ..).rapid (state_low ..).rapid, sub_add_cancel])

end Low

/-! ## Raw transformations -/

variable {p : ℕ} {C : Pr} {ξ : V 4} {L : ℕ → ℝ}
  {F : ℕ → PairFn} {a : ℂ}

def mult (C : Pr) (u : PairFn) (w : ℝ → PairFn) (t : ℝ) : PairFn :=
  fun y ↦ u (C + t • y) * w t y

theorem carry_mult (u : PairFn) (w : ℝ → PairFn) (m : ℕ) (hm : 0 < m) :
    carry p C ξ L m (mult C u w (m:ℝ)⁻¹) = u * carry p C ξ L m (w (m:ℝ)⁻¹) := by
  have h : (m:ℝ) ≠ 0 := by positivity
  funext x
  simp only [carry, dilate, disp, center, mult, Pi.smul_apply, Pi.mul_apply]
  rw [← smul_sub, inv_smul_smul₀ h, add_sub_cancel]
  simp only [Complex.real_smul]
  ring

section
variable [SchAPI]

theorem carry_diff (v : Pr) (f : PairFn) (m : ℕ) (hm : 0 < m) (hf : Rapid f) (x) :
    (probeScale p m)⁻¹ • fderiv ℝ (carry p C ξ L m f) x v =
      carry p C ξ L m
        (fun y ↦ (m:ℂ)⁻¹^p * fderiv ℝ f y v + Complex.I * pairing ξ v.1 * f y) x := by
  let P := disp (center p C ξ m) f
  have hr : Rapid P := hf.disp _
  have d := (hr.differentiable ((m:ℝ) • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (m:ℝ))
  have d' := (d.const_smul ((m:ℝ)^4)).const_smul (L m)
  change HasFDerivAt (carry p C ξ L m f) _ x at d'
  rw [d'.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  unfold P
  rw [Osc.Proof.fderiv_disp hf.differentiable]
  simp only [carry, Pi.smul_apply, dilate, disp, center, Complex.real_smul, pairing_prod,
    smul_pairing, zero_pairing, add_zero, probeScale]
  push_cast
  have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [pow_succ, inv_pow]
  have hp : (m:ℂ)^p ≠ 0 := pow_ne_zero _ this
  field_simp (discharger := assumption)

theorem rap_mult (C : Pr) {u : PairFn} {w : ℝ → PairFn} (hw : RapAt w 0)
    (hu : u.HasTemperateGrowth) : RapAt (mult C u w) 0 :=
  hw.param_temp_mul (hu.comp ((Function.HasTemperateGrowth.const C).add
    ((ContinuousLinearMap.fst ℝ ℝ Pr).hasTemperateGrowth.smul
      (ContinuousLinearMap.snd ℝ ℝ Pr).hasTemperateGrowth)))

theorem mul (hf : Raw p C ξ L F a) {u : PairFn} (hu : u.HasTemperateGrowth) :
    Raw p C ξ L (fun m x ↦ u x * F m x) (u C * a) := by
  obtain ⟨w,hw,hw₀,h⟩ := hf
  refine ⟨_,rap_mult C hw hu,?_,?_⟩
  · funext y
    simp [mult, hw₀, mul_assoc]
  · filter_upwards [h, eventually_gt_atTop 0] with m hm hp
    rw [hm, carry_mult _ _ _ hp]
    rfl

theorem diff_const (hf : Raw p C ξ L F a) (hp : 2 ≤ p) (v : Pr) :
    Raw p C ξ L (fun m x ↦ (probeScale p m)⁻¹ • fderiv ℝ (F m) x v)
      (Complex.I * pairing ξ v.1 * a) := by
  obtain ⟨w,hw,hw₀,h⟩ := hf
  let z := Complex.I * pairing ξ v.1
  have d := (rapOp_fderiv_apply v).rapAt hw
  have ht : (fun q : ℝ × Pr ↦ (q.1 : ℂ)^p).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Pr)).hasTemperateGrowth.pow p
  refine ⟨_, (d.param_temp_mul ht).add (hw.param_temp_mul (.const z)), ?_, ?_⟩
  · funext x
    simp [hw₀, z, zero_pow (by omega : p ≠ 0), mul_assoc]
  · filter_upwards [h, small_tendsto.eventually hw.eventually, eventually_gt_atTop 0]
      with m hm hr hm'
    funext x
    rw [hm, carry_diff v _ m hm' hr.rapid]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
    rfl

theorem diff (hf : Raw p C ξ L F a) (hp : 2 ≤ p) {V : Pr → Pr}
    (hv : V.HasTemperateGrowth) :
    Raw p C ξ L (fun m ↦ (probeScale p m)⁻¹ • (fun x ↦ fderiv ℝ (F m) x (V x)))
      (Complex.I * pairing ξ (V C).1 * a) := by
  let b := Module.finBasis ℝ Pr
  let c i x := b.repr (V x) i
  let T := (pairingL ξ).comp (ContinuousLinearMap.fst ℝ _ (SmoothBranching.V 4))
  have hc i : (fun x ↦ (c i x : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap).hasTemperateGrowth.comp hv
  have h := Raw.sum (s:=Finset.univ) (fun i _ ↦ mul (diff_const hf hp (b i)) (hc i))
  have eq : Complex.I * pairing ξ (V C).1 * a =
      ∑ i, c i C * (Complex.I * pairing ξ (b i).1 * a) := by
    change Complex.I * T (V C) * a = _
    conv_lhs =>
      rw [← b.sum_repr (V C), map_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_left_comm, mul_assoc]
      rfl
  rw [eq]
  refine h.congr (.of_forall fun m ↦ ?_)
  funext x
  simp only [Pi.smul_apply]
  rw [← b.sum_repr (V x), map_sum, Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_comm]; rfl

end

theorem disp_pre {N} (hn : Ortho N) (Z : Pr × Pr) (f : PairFn) (x) :
    disp (N Z.1, N Z.2) f (N x) = disp Z (fun y ↦ f (N y)) x := by
  simp only [disp, ← hn.map_smul, ← hn.toLin.map_sub, hn.map_pairing]

theorem flip [SchAPI] (hf : Raw p C ξ L F a) (s : Signs) :
    Raw p (flips s C) (mirror s.1 ξ) L (fun m x ↦ F m (flips s x)) a := by
  obtain ⟨w,hw,hw₀,h⟩ := hf
  have ho := ortho_flips s
  refine ⟨_,ho.tame.toRapOp.rapAt hw,?_,?_⟩
  · funext x
    simp only [hw₀, Pi.smul_apply, oscVac, ho.map_pairing]
  · filter_upwards [h] with m hm
    let Z := center p (flips s C) (mirror s.1 ξ) m
    have he : center p C ξ m = (flips s Z.1, flips s Z.2) := by
      simp only [Z, center, ho.map_smul, flips_flips]
      simp only [flips, mirror_smul, mirror_mirror, (ortho_mirror _).toLin.map_zero]
    funext x
    rw [hm]
    simp only [carry, dilate, Pi.smul_apply, he, ← ho.map_smul, disp_pre ho]
    rfl

/-! ## Projected overlap estimate

The norm squared can be computed as a torus average of unprojected
overlaps. By STFT decay, only angles of order m^(-p) and m^(-1)
respectively can contribute. The resulting bound is uniform in the
projection charge. This estimate only uses phase-space separation,
not horizontality (the latter is crucial for asymptotic equality).
-/

namespace Overlap

open Spin (phase)

def w (x : ℝ) := ((1 + ‖x‖)^2)⁻¹

theorem wn x : 0 ≤ w x := by unfold w; positivity

def D := (2*π)⁻¹ * ∫ x, w x

theorem avg {r : ℝ} (hr : 0 < r) : r * ∫ t, w (r*t) ∂angle ≤ D := by
  have hi : Integrable w := by
    have hd : (Module.finrank ℝ ℝ : ℝ) < ↑(2 : ℕ) := by norm_num
    refine (integrable_one_add_norm hd).congr (.of_forall fun x ↦ ?_)
    change (1 + ‖x‖) ^ _ = _
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rfl
  rw [← smul_eq_mul, angle_scale _ hr.le, smul_eq_mul, D]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (.of_forall fun x ↦ ?_)
  by_cases hx : r⁻¹ * x ∈ Set.Ioc (-π) π
  · rw [Set.indicator_of_mem hx, mul_inv_cancel_left₀ hr.ne', Real.norm_of_nonneg (wn _)]
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact wn x

theorem sep {v : V 4} (hv : rad v ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-π) π, ∀ r M : ℝ,
      ‖r • v - phase (-t) (r • v)‖ ≤ M → 1 + ‖r*t‖ ≤ B * (1 + M) := by
  let c := 2 * pairing v v * (2/π^2)
  let K := ‖pairingL (E:=V 4)‖
  have vp := pairing_pos hv
  have cp : 0 < c := by unfold c; positivity
  refine ⟨1 + √(K/c), by positivity, fun t ht r M h ↦ ?_⟩
  let x := r • v - phase (-t) (r • v)
  have lo : c * (r*t)^2 ≤ pairing x x := by
    rw [phase_distance, Real.cos_neg, smul_pairing, pairing_smul,
      ← mul_assoc r, ← sq]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (le_sub_comm.mp (Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ht)))
      (show 0 ≤ 2 * (r^2 * pairing v v) by positivity))
    unfold c
    ring
  have up : pairing x x ≤ K * ‖x‖^2 := by
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans (pairingL.le_opNorm₂ x x)
  have sq : (r*t)^2 ≤ K/c * ‖x‖^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ cp, mul_comm _ c]
    exact lo.trans up
  have hs := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs,
    ← Real.norm_eq_abs] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by positivity))
  linarith only [hs, Real.sqrt_nonneg (K/c), norm_nonneg x]

def rot (t : ℝ × ℝ) (Z : Pr × Pr) := (phases (-t) Z.1, phases (-t) Z.2)

def kernel (p : ℕ) (m : ℕ) (t : ℝ × ℝ) :=
  w ((m:ℝ)^p*t.1) * w ((m:ℝ)*t.2)

theorem sep2 (hs : Spot p C ξ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∀ᵐ t ∂angles,
      1 ≤ B * kernel p m t * (1 + ‖center p C ξ m - rot t (center p C ξ m)‖)^4 := by
  obtain ⟨A,hA,fa⟩ := sep hs.radial
  obtain ⟨B,hB,fb⟩ := sep hs.reg.snd
  refine ⟨A^2 * B^2, by positivity, fun m ↦ ?_⟩
  filter_upwards [ae_angles] with t ht
  let Y := center p C ξ m - rot t (center p C ξ m)
  have ha := fa t.1 ht.1 ((m:ℝ)^p) ‖Y‖ ((norm_fst_le Y.2).trans (norm_snd_le Y))
  have hb := fb t.2 ht.2 m ‖Y‖ ((norm_snd_le Y.1).trans (norm_fst_le Y))
  unfold kernel w
  rw [← mul_inv, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul,
    show (1+‖Y‖)^4 = (1+‖Y‖)^2 * (1+‖Y‖)^2 from pow_add _ 2 2,
    mul_mul_mul_comm, ← mul_pow A, ← mul_pow B]
  gcongr

theorem kernel_nonneg (p m t) : 0 ≤ kernel p m t := mul_nonneg (wn _) (wn _)

theorem int_kernel (p m) : Integrable (kernel p m) angles := by
  have h : Continuous w :=
    (continuous_const.add continuous_norm).pow 2 |>.inv₀ (fun x ↦ show (1+‖x‖)^2 ≠ 0 by positivity)
  exact integrable_angles ((h.comp (continuous_const.mul continuous_fst)).mul
    (h.comp (continuous_const.mul continuous_snd)))

theorem avg2 (p m) (hm : 0 < m) :
    probeScale p m * ∫ t, kernel p m t ∂angles ≤ D^2 := by
  unfold kernel angles probeScale
  rw [integral_prod_mul (fun t ↦ w ((m:ℝ)^p*t)) (fun t ↦ w ((m:ℝ)*t)), pow_succ,
    mul_mul_mul_comm, sq]
  exact mul_le_mul (avg (by positivity)) (avg (by positivity))
    (mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ wn _)))
    (mul_nonneg (by positivity) (integral_nonneg wn))

theorem twist_disp k t (Z : Pr × Pr) f :
    twist k t (disp Z f) =
      character k t • disp (rot t Z) (fun x ↦ f (phases t x)) := by
  funext x
  rw [twist, Pi.smul_apply, ← disp_pre (ortho_phases t) (rot t Z)]
  simp only [rot, phases_phases_neg, smul_eq_mul, Prod.mk.eta]

variable [SchAPI]

theorem ip_est :
    ∃ n, ∃ A : ℝ, 0 ≤ A ∧ ∀ k t (Z : Pr × Pr), ∀ ⦃f⦄, Rapid f →
      (1 + ‖Z - rot t Z‖)^4 * ‖ip2 (disp Z f) (twist k t (disp Z f))‖ ≤
        A * (spn n f)^2 := by
  obtain ⟨A,hA,h⟩ := spn_stft_est Pr 4
  let n := 2*4 + Module.finrank ℝ Pr + 1
  refine ⟨n,A * orthoCost Pr n,mul_nonneg hA.le (orthoCost_pos ..).le,
    fun k t Z f hf ↦ ?_⟩
  rw [twist_disp, ip2_smul_right, norm_mul, norm_character, one_mul, ← stft, stft_disp,
    norm_mul, Complex.norm_exp, Complex.div_ofNat_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, zero_div, Real.exp_zero, one_mul]
  have ho := ortho_phases t
  refine ((hf.stft (ho.rapid hf)).norm_bound ..).trans ((h hf (ho.rapid hf)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (ho.spn_comp hf n)
    (mul_nonneg hA.le (spn_nonneg ..))).trans ?_
  exact le_of_eq (by unfold n; ring)

theorem sq_avg (k) {f : PairFn} (hf : Rapid f) :
    norm2 (projectAs k f)^2 = ‖∫ t, ip2 f (twist k t f) ∂angles‖ := by
  rw [← hf.rapObs_ip2.integral (rapInt_twist k hf)]
  change _ = ‖ip2 f (projectAs k f)‖
  rw [← projectAs_projectAs k hf.continuous, ← ip2_projectAs k hf (rapid_projectAs k hf),
    ip2_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    projectAs_projectAs k hf.continuous]

theorem bound_sq (hs : Spot p C ξ) :
    ∃ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ m, 0 < m → ∀ k, ∀ ⦃f⦄, Rapid f →
      probeScale p m * norm2 (projectAs k (disp (center p C ξ m) f))^2 ≤
        B * (spn n f)^2 := by
  obtain ⟨n,A,hA,h⟩ := ip_est
  obtain ⟨B,hB,b⟩ := sep2 hs
  refine ⟨n,B*A*D^2,by positivity,fun m hm k f hf ↦ ?_⟩
  let Z := center p C ξ m
  let U := B * (A * (spn n f)^2)
  rw [sq_avg k (hf.disp _)]
  have hu := (int_kernel p m).const_mul U
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hu ((b m).mono ?_))
    (show 0 ≤ probeScale p m by unfold probeScale; positivity)).trans ?_
  · intro t ht
    refine (le_mul_of_one_le_left (norm_nonneg _) ht).trans ?_
    unfold U
    rw [mul_assoc, mul_right_comm B (A * _)]
    exact mul_le_mul_of_nonneg_left (h k t Z hf) (mul_nonneg hB (kernel_nonneg ..))
  · rw [integral_const_mul, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (avg2 p m hm) (show 0 ≤ U by unfold U; positivity)).trans ?_
    exact le_of_eq (by unfold U; ring)

theorem bound (hs : Spot p C ξ) :
    ∃ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ m, 0 < m → ∀ k, ∀ ⦃f⦄, Rapid f →
      √(probeScale p m) * norm2 (projectAs k (disp (center p C ξ m) f)) ≤ B * spn n f := by
  obtain ⟨n,A,hA,h⟩ := bound_sq hs
  refine ⟨n,√A,by positivity,fun m hm k f hf ↦ ?_⟩
  have ht := Real.sqrt_le_sqrt (h m hm k hf)
  rwa [Real.sqrt_mul (by unfold probeScale; positivity), Real.sqrt_mul hA,
    Real.sqrt_sq (norm2_nonneg _), Real.sqrt_sq (spn_nonneg ..)] at ht

end Overlap

theorem scale_bound (hs : Scale p C ξ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m in atTop, ‖L m‖ ≤ B * √(probeScale p m) := by
  refine ⟨_, add_nonneg (norm_nonneg ((mass ξ * mass C.2)⁻¹)) zero_le_one, ?_⟩
  filter_upwards [hs.limit.norm.eventually (ge_mem_nhds (lt_add_one _)), eventually_gt_atTop 0]
    with m hm hp
  rwa [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by unfold probeScale; positivity)] at hm

variable [SchAPI]

theorem proj_bound (hs : Scale p C ξ L) :
    ∃ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m in atTop, ∀ k, ∀ ⦃f⦄, Rapid f →
      norm2 (projectAs k (carry p C ξ L m f)) ≤ B * spn n f := by
  obtain ⟨n,A,hA,h⟩ := Overlap.bound hs.toSpot
  obtain ⟨B,hB,b⟩ := scale_bound hs
  refine ⟨n,B*A,by positivity,?_⟩
  filter_upwards [b, eventually_gt_atTop 0] with m hm hp k f hf
  rw [carry, ← Complex.coe_smul, projectAs_csmul, projectAs_dilate, norm2_smul,
    norm2_dilate (by positivity), Complex.norm_real]
  refine (mul_le_mul_of_nonneg_right hm (norm2_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h m hp k hf) hB

theorem projected (hf : Raw p C ξ L F a) (hs : Scale p C ξ L) (k) :
    ∃ A, ∀ᶠ m in atTop, norm2 (projectAs k (F m)) ≤ A := by
  obtain ⟨w,hw,_,e⟩ := hf
  obtain ⟨n,B,hB,h⟩ := proj_bound hs
  obtain ⟨M,b⟩ := (hw.continuous.comp small_tendsto).bounded n
  refine ⟨B*M,?_⟩
  filter_upwards [h, b, e, small_tendsto.eventually hw.eventually] with m hm bm em hr
  rw [em]
  exact (hm k hr.rapid).trans (mul_le_mul_of_nonneg_left bm hB)

theorem projected_zero (hf : Raw p C ξ L F 0) (hs : Scale p C ξ L) (k) :
    ∃ A, ∀ᶠ m : ℕ in atTop, (m:ℝ) * norm2 (projectAs k (F m)) ≤ A := by
  obtain ⟨w,hw,w₀,e⟩ := hf
  obtain ⟨n,B,hB,h⟩ := proj_bound hs
  obtain ⟨M,b⟩ := (hw.slope 1).bounded n
  have t : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨small_tendsto,?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact show (m:ℝ)⁻¹ ≠ 0 by positivity
  refine ⟨B*M,?_⟩
  filter_upwards [h, t.eventually b, e, small_tendsto.eventually hw.eventually] with m hm bm em hr
  rw [em]
  refine (mul_le_mul_of_nonneg_left (hm k hr.rapid) (Nat.cast_nonneg _)).trans ?_
  rw [inv_inv, zero_add, smul_eq_mul, mul_one, w₀, zero_smul, sub_zero, hr.rapid.spn_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at bm
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left bm hB

/-! ## The vacuum carries the probe -/

def vac (p C ξ L m) := carry p C ξ L m oscVac

theorem vac_raw : Raw p C ξ L (vac p C ξ L) 1 :=
  ⟨_,RapAt.const rapid_oscVac _,(one_smul ..).symm,EventuallyEq.rfl⟩

def W (p : ℕ) (C : Pr) (ξ : V 4) (m : ℕ) :=
  weight ((m:ℝ) • C.1) ((m:ℝ)^p • ξ) * weight ((m:ℝ) • C.2) 0

omit [SchAPI] in
theorem vac_tensor (x : Pr) : oscVac x = oscVac x.1 * oscVac x.2 := by
  rw [oscVac, pairing_prod, Module.finrank_prod, pow_add, Complex.ofReal_add, neg_add,
    add_div, Complex.exp_add, mul_mul_mul_comm]
  rfl

section
variable [OscAPI]

omit [SchAPI] in
theorem center_tensor (m) :
    disp (center p C ξ m) oscVac =
      tensor (Grav.coherent ((m:ℝ) • C.1) ((m:ℝ)^p • ξ))
        (Grav.coherent ((m:ℝ) • C.2) 0) := by
  funext x
  rw [tensor_apply, Grav.coherent_eq, Grav.coherent_eq, disp, pairing_prod,
    Complex.ofReal_add, mul_add, Complex.exp_add, vac_tensor, mul_mul_mul_comm]
  rfl

omit [SchAPI] in
theorem canonical (m) :
    projectCh (vac p C ξ (fun m ↦ (W p C ξ m)⁻¹) m) =
      dilate m (probe C ξ p m) := by
  rw [vac, carry, projectCh, ← Complex.coe_smul, projectAs_csmul, Complex.coe_smul,
    projectAs_dilate, center_tensor, ← projectCh, projectCh_tensor]
  funext x
  simp only [W, weight, dilate, probe, high, low, coherent, tensor_apply, Pi.smul_apply,
    Complex.real_smul, mul_inv, Complex.ofReal_mul]
  ring

theorem W_lim (hs : Spot p C ξ) :
    Tendsto (fun m ↦ √(probeScale p m) * W p C ξ m) atTop (𝓝 (mass ξ * mass C.2)) :=
  ((high_norm_asym hs.hp hs.hor hs.radial).mul (low_norm_asym hs.reg.snd)).congr
    fun _ ↦ by rw [mul_mul_mul_comm, probeScale, pow_succ, Real.sqrt_mul (by positivity), W]

theorem probe_raw (hs : Spot p C ξ) :
    ∃ L F, Scale p C ξ L ∧ Raw p C ξ L F 1 ∧
    ∀ᶠ m in atTop, projectCh (F m) = dilate m (probe C ξ p m) := by
  refine ⟨_,_,⟨hs,?_⟩,vac_raw,.of_forall canonical⟩
  exact ((W_lim hs).inv₀ (mul_pos (mass_pos hs.radial) (mass_pos hs.reg.snd)).ne').congr
    fun m ↦ by rw [mul_inv_rev, div_eq_mul_inv]

theorem factor (hs : Scale p C ξ L) :
    Tendsto (fun m ↦ L m * W p C ξ m) atTop (𝓝 1) := by
  have t := hs.limit.mul (W_lim hs.toSpot)
  rw [inv_mul_cancel₀ (mul_pos (mass_pos hs.radial) (mass_pos hs.reg.snd)).ne'] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_assoc, div_mul_cancel₀ _ (by unfold probeScale; positivity)]

theorem proj_vac (hs : Scale p C ξ L) :
    ∀ᶠ m in atTop,
      projectCh (vac p C ξ L m) = (L m * W p C ξ m : ℝ) • dilate m (probe C ξ p m) := by
  filter_upwards [(factor hs).eventually (lt_mem_nhds zero_lt_one)] with m hm
  rw [← canonical, projectCh, ← Complex.coe_smul, ← projectAs_csmul,
    Complex.coe_smul, vac, vac, carry, carry, smul_smul, mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul hm.ne'), mul_one]

end

/-! ## The pairing limit -/

variable {M : ℕ → ℝ} {G : ℕ → PairFn} {b : ℂ}

theorem vac_lim [OscAPI] (hs : Scale p C ξ L) (ht : Scale p C ξ M) :
    Tendsto (fun m ↦ ip2 (projectCh (vac p C ξ M m)) (projectCh (vac p C ξ L m))) atTop (𝓝 1) := by
  have h := (factor ht).ofReal.mul (factor hs).ofReal
  rw [Complex.ofReal_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [proj_vac hs, proj_vac ht, hs.toSpot.probe_norm,
    eventually_gt_atTop 0] with m em dm nm hm
  rw [em, dm, ← Complex.coe_smul (M m * _), ip2_smul_left, Complex.conj_ofReal,
    ← Complex.coe_smul (L m * _), ip2_smul_right, ip2_self, norm2_dilate (by positivity), nm,
    one_pow, Complex.ofReal_one, mul_one]

theorem swap_vac (hf : Raw p C ξ L F a) (hg : Raw p C ξ M G b)
    (hs : Scale p C ξ L) (ht : Scale p C ξ M) {z}
    (h : Tendsto (fun m ↦ ip2 (projectCh (G m)) (projectCh (vac p C ξ L m))) atTop (𝓝 z)) :
    Tendsto (fun m ↦ ip2 (projectCh (G m)) (projectCh (F m))) atTop (𝓝 (a*z)) := by
  let E m := F m - a • vac p C ξ L m
  have v := vac_raw (p:=p) (C:=C) (ξ:=ξ) (L:=L)
  have e : Raw p C ξ L E 0 := by
    simpa only [mul_one, sub_self] using hf.sub (v.smul a)
  have err : Tendsto (fun m ↦ ip2 (projectCh (G m)) (projectCh (E m))) atTop (𝓝 0) := by
    obtain ⟨A,ha⟩ := projected hg ht weights
    obtain ⟨B,hb⟩ := projected_zero e hs weights
    refine squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (A*B))
    filter_upwards [hg.rapid, e.rapid, ha, hb, eventually_gt_atTop 0] with m gm em am bm hm
    refine ((rapid_projectCh gm).ip2_le (rapid_projectCh em)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul am ((le_div_iff₀' (by positivity)).mpr bm) (norm2_nonneg _)
      ((norm2_nonneg _).trans am)
  have u := err.add (h.const_mul a)
  rw [zero_add] at u
  refine u.congr' ?_
  filter_upwards [hf.rapid, hg.rapid, v.rapid] with m fm gm vm
  unfold E
  rw [tame_projectCh.toRapOp.sub fm (vm.smul a), tame_projectCh.toCRapOp.csmul a vm,
    (rapid_projectCh gm).rapObs_ip2.sub (rapid_projectCh fm) ((rapid_projectCh vm).smul a),
    ip2_smul_right, sub_add_cancel]

theorem pairing_limit [OscAPI] (hf : Raw p C ξ L F a) (hg : Raw p C ξ M G b)
    (hs : Scale p C ξ L) (ht : Scale p C ξ M) :
    Tendsto (fun m ↦ ip2 (G m) (projectCh (F m))) atTop (𝓝 (conj b * a)) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    (swap_vac hg vac_raw ht hs (vac_lim ht hs))
  simp only [Function.comp_def, ip2_conj, mul_one] at h
  rw [mul_comm]
  refine (swap_vac hf hg hs ht h).congr' ?_
  filter_upwards [hf.rapid, hg.rapid] with m fm gm
  rw [ip2_projectCh gm (rapid_projectCh fm), projectCh_projectCh fm.continuous]

/-! ## Localization

All seminorms have polynomial cost in a raw packet. With a multiplier
vanishing near its center, the profile has uniform bounds and a
growing support gap, which beats any such cost.
-/

omit [SchAPI] in
theorem center_bound (hp : 2 ≤ p) (C : Pr) (ξ : V 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ (m:ℝ) →
      1 + ‖center p C ξ m‖ ≤ A * (m:ℝ)^p := by
  refine ⟨1 + max ‖C‖ ‖ξ‖, by positivity, fun m hm ↦ ?_⟩
  rw [add_mul, one_mul]
  apply add_le_add (one_le_pow₀ hm)
  rw [center, Prod.norm_def]
  simp only [norm_smul, Prod.norm_def, Real.norm_of_nonneg (Nat.cast_nonneg m),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) p), norm_zero]
  rw [mul_comm _ ((m:ℝ)^p)]
  exact max_le
    (mul_le_mul (le_self_pow₀ hm (by omega)) (le_max_left ..) (by positivity) (by positivity))
    (max_le (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)) (by positivity))

theorem carry_cost (hs : Scale p C ξ L) (k : ℕ) :
    ∃ (A : ℝ) (n : ℕ), 0 ≤ A ∧ ∀ᶠ m in atTop, ∀ ⦃f⦄, Rapid f →
      spn k (carry p C ξ L m f) ≤ A * (m:ℝ)^n * spn k f := by
  obtain ⟨A,hA,la⟩ := scale_bound hs
  obtain ⟨B,hB,d⟩ := spn_disp_est Pr k
  obtain ⟨M,hM,g⟩ := center_bound hs.hp C ξ
  refine ⟨A * (B * M ^ (2*k)), p+1+(k+4)+p*(2*k), by positivity, ?_⟩
  filter_upwards [la, eventually_ge_atTop 1] with m lm hm f hf
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ll : ‖L m‖ ≤ A * (m:ℝ)^(p+1) := by
    apply lm.trans (mul_le_mul_of_nonneg_left _ hA)
    unfold probeScale
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (one_le_pow₀ h) (by decide)⟩
  rw [carry, (rapid_dilate _ (hf.disp _)).spn_smul]
  calc
    _ ≤ _ := mul_le_mul ll (spn_dilate h (hf.disp (center p C ξ m)) k)
      (spn_nonneg ..) (by positivity)
    _ ≤ A * (m:ℝ)^(p+1) * ((m:ℝ)^(k+4) * (B * (M * (m:ℝ)^p)^(2*k) * spn k f)) := by
      gcongr
      refine (d _ hf).trans ?_
      have := spn_nonneg k f
      have := g m h
      gcongr
    _ = _ := by rw [mul_pow, pow_add _ (_ + (_ + _)), pow_mul, pow_add _ (p+1)]; ring

public theorem cost (hf : Raw p C ξ L F a) (hs : Scale p C ξ L) (k : ℕ) :
    ∃ (A : ℝ) (n : ℕ), ∀ᶠ m in atTop, spn k (F m) ≤ A * (m:ℝ)^n := by
  obtain ⟨w,hw,_,e⟩ := hf
  obtain ⟨B,b⟩ := (hw.continuous.comp small_tendsto).bounded k
  obtain ⟨A,n,hA,h⟩ := carry_cost hs k
  refine ⟨A*B,n,?_⟩
  filter_upwards [h,e,b,small_tendsto.eventually hw.eventually] with m hm em bm rm
  rw [em, mul_right_comm A B]
  exact (hm rm.rapid).trans (mul_le_mul_of_nonneg_left bm (by positivity))

omit [SchAPI] in
theorem gap {f : PairFn} {r : ℝ} (hf : Rapid f) (hr : 0 < r)
    (h : ∀ x, ‖x‖ < r → f x = 0) (k N : ℕ) :
    r^N * spn k f ≤ spn (N+k) f := by
  rw [← le_div_iff₀' (by positivity), hf.spn_le_iff]
  intro i hi x
  rcases lt_or_ge ‖x‖ r with hx|hx
  · have e : f =ᶠ[𝓝 x] 0 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono h
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact div_nonneg (spn_nonneg ..) (by positivity)
  · rw [le_div_iff₀' (by positivity), ← mul_assoc]
    refine le_trans ?_ (hf.bound (N+k) i (by omega) x)
    rw [pow_add]
    have hx' := hx.trans (le_add_of_nonneg_left zero_le_one)
    gcongr

variable {u : PairFn}

theorem tail (hf : Raw p C ξ L F a) (hs : Scale p C ξ L)
    (hu : u.HasTemperateGrowth) (hz : u =ᶠ[𝓝 C] 0) (k N : ℕ) :
    ∃ D, ∀ᶠ m : ℕ in atTop, (m:ℝ)^N * spn k (u * F m) ≤ D := by
  obtain ⟨w,hw,_,e⟩ := hf
  have h := rap_mult C hw hu
  obtain ⟨δ,hd,d⟩ := Metric.eventually_nhds_iff.mp hz
  obtain ⟨A,n,hA,g⟩ := carry_cost hs k
  obtain ⟨B,b⟩ := (h.continuous.comp small_tendsto).bounded (N+n+k)
  refine ⟨A * (B / δ^(N+n)),?_⟩
  filter_upwards [e,g,b,small_tendsto.eventually h.eventually, eventually_gt_atTop 0]
    with m em gm bm rm hp
  rw [em, ← carry_mult _ _ m hp]
  refine (mul_le_mul_of_nonneg_left (gm rm.rapid) (pow_nonneg (Nat.cast_nonneg _) N)).trans ?_
  rw [mul_assoc, mul_left_comm, ← mul_assoc ((m:ℝ)^N), ← pow_add]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow, mul_comm δ]
  refine (gap rm.rapid (show 0 < m * δ by positivity) ?_ k (N+n)).trans bm
  intro x hx
  rw [mult, d, Pi.zero_apply, zero_mul]
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg (Nat.cast_nonneg _), inv_mul_lt_iff₀ (by positivity)]
  exact hx

variable {D : Pr} {η : V 4}

theorem tail_pair {T : PairFn → PairFn → ℂ} {i j} {R : ℝ} (hR : 0 < R)
    (h : ∀ ⦃f g⦄, Rapid f → Rapid g → ‖T f g‖ ≤ R * (spn i f * spn j g))
    (hf : Raw p C ξ L F a) (hg : Raw p D η M G b)
    (hs : Scale p C ξ L) (ht : Scale p D η M)
    (hu : u.HasTemperateGrowth) (hz : u =ᶠ[𝓝 C] 1) :
    Tendsto (fun m ↦ T (F m - u * F m) (G m)) atTop (𝓝 0) := by
  have hv : Function.HasTemperateGrowth (1 - u) :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).sub hu
  have hvz : 1 - u =ᶠ[𝓝 C] 0 := hz.mono (fun x hx ↦ by rw [Pi.sub_apply, hx, sub_self]; rfl)
  obtain ⟨A,n,g⟩ := cost hg ht j
  obtain ⟨B,f⟩ := tail hf hs hv hvz i (n+1)
  refine squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (R * (B*A)))
  filter_upwards [g,f,hf.rapid,hg.rapid,eventually_gt_atTop 0] with m gm fm rf rg hp
  rw [show F m - u * F m = (1-u) * F m by rw [sub_mul, one_mul]]
  refine (h (rf.temp_mul hv) rg).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hR.le
  rw [← le_div_iff₀' (by positivity)] at fm
  refine (mul_le_mul fm gm (spn_nonneg ..) ((spn_nonneg ..).trans fm)).trans ?_
  apply le_of_eq
  rw [pow_succ]
  have : (m:ℝ) ≠ 0 := by positivity
  have hn : (m:ℝ)^n ≠ 0 := pow_ne_zero _ this
  field_simp (discharger := assumption)

theorem form_cost {K : PairOp} (hK : RapOp K) :
    ∃ i j, ∃ R : ℝ, 0 < R ∧ ∀ ⦃f g⦄, Rapid f → Rapid g →
      ‖form K f g‖ ≤ R * (spn i f * spn j g) := by
  let j := Module.finrank ℝ Pr + 1
  obtain ⟨A,hA,f⟩ := norm2_est (E:=Pr)
  obtain ⟨i,B,hB,g⟩ := hK.bound j
  refine ⟨i,j,A*(A*B),by positivity,fun x y hx hy ↦ ?_⟩
  refine (hy.ip2_le (hK.rapid hx)).trans ((mul_le_mul (f hy)
    ((f (hK.rapid hx)).trans (mul_le_mul_of_nonneg_left (g hx) hA.le))
    (norm2_nonneg _) (mul_nonneg hA.le (spn_nonneg ..))).trans ?_)
  exact le_of_eq (by unfold j; ring)

theorem localize (hf : Raw p C ξ L F a) (hg : Raw p D η M G b)
    (hs : Scale p C ξ L) (ht : Scale p D η M)
    {u v : PairFn} (hu : u.HasTemperateGrowth) (huz : u =ᶠ[𝓝 C] 1)
    (hv : v.HasTemperateGrowth) (hvz : v =ᶠ[𝓝 D] 1)
    {K : PairOp} (hK : RapOp K) :
    Tendsto (fun m ↦ form K (F m) (G m) - form K (u * F m) (v * G m)) atTop (𝓝 0) := by
  obtain ⟨i,j,R,hR,h⟩ := form_cost hK
  have hfu : Raw p C ξ L (fun m ↦ u * F m) (u C * a) := mul hf hu
  have t := (tail_pair hR h hf hg hs ht hu huz).add
    (tail_pair (T:=fun g f ↦ form K f g) (i:=j) (j:=i) hR
      (fun g f rg rf ↦ by rw [mul_comm (spn j g)]; exact h rf rg) hg hfu ht hs hv hvz)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [hf.rapid,hg.rapid,hfu.rapid] with m fm gm um
  have vm : Rapid (v * G m) := gm.temp_mul hv
  unfold form
  rw [hK.sub fm um, gm.rapObs_ip2.sub (hK.rapid fm) (hK.rapid um),
    (rapObs_ip2' (hK.rapid um)).sub gm vm, sub_add_sub_cancel]

/-! ## Shear covariance -/

open scoped Matrix.Norms.Elementwise

variable {H : Mat 2 2}

def act₂ (H : Mat 2 2) : Pr →L[ℝ] Pr :=
  (bil_act.right H).clm.prodMap (bil_act.right H).clm

omit [SchAPI] in
theorem act₂_apply x : act₂ H x = (act H x.1, act H x.2) := rfl

omit [SchAPI] in
theorem chirp (h : H.IsSymm) f :
    pairChirp (-unsymM H) f = dispChirp (-act₂ H) f := by
  funext x
  rw [pairChirp, total, dotProduct_neg, add_dotProduct, ← chirpPhase_symM, ← chirpPhase_symM,
    symM_unsymM h, dispChirp, _root_.neg_apply, pairing_neg_left,
    pairing_comm, act₂_apply]
  simp only [pairing_prod, pairing_pi, cis, chirpPhase]
  congr 2
  push_cast; ring

theorem shear_disp (h : H.IsSymm) (Z) {f} (hf : Rapid f) :
    shear H (disp Z f) = disp (Z.1 + act₂ H Z.2, Z.2) (shear H f) := by
  have sym (x y) : pairing ((-act₂ H) x) y = pairing ((-act₂ H) y) x := by
    rw [_root_.neg_apply, _root_.neg_apply,
      pairing_neg_left, pairing_neg_left, pairing_comm _ y]
    simp only [pairing_prod, act₂_apply, pairing_pi, dot_act]
    rw [h]
  rw [shear, shear, hf.SFT_disp, chirp h, chirp h, dispChirp_disp _ _ sym,
    (hf.sft.dispChirp _).iSFT_disp]
  simp only [_root_.neg_apply, ← neg_add, neg_neg]

def shrink (p : ℕ) (H : Mat 2 2) (t : ℝ) := t^(p-1) • H

theorem rap_shrink {w : ℝ → PairFn} (hw : RapAt w 0) :
    RapAt (fun t ↦ shear (shrink p H t) (w t)) 0 := by
  have h := pairingL.bilinear_hasTemperateGrowth
    (qua_total.temp.comp (ContinuousLinearMap.snd ℝ ℝ Pr).hasTemperateGrowth)
    (lin_unsymM.temp.comp (((ContinuousLinearMap.fst ℝ ℝ Pr).hasTemperateGrowth.pow (p-1)).smul
      (.const H))).neg
  exact rapOp_iSFT.rapAt ((rapOp_SFT.rapAt hw).param_temp_mul (temp_exp_i h))

omit [SchAPI] in
theorem shrink_eq (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    (m:ℝ)^2 • (probeScale p m)⁻¹ • H = shrink p H (m:ℝ)⁻¹ := by
  rw [smul_smul, shrink, probeScale, pow_succ (m:ℝ) p, inv_pow,
    pow_sub₀ _ (by positivity) (by omega), pow_one]
  congr 1
  field_simp

omit [SchAPI] in
theorem move_center (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    let Z := center p C ξ m
    (Z.1 + act₂ (shrink p H (m:ℝ)⁻¹) Z.2, Z.2) = center p (C.1 + act H ξ, C.2) ξ m := by
  simp only [center, shrink, act₂_apply, smul_act, act_smul, (bil_act.right H).map_zero,
    smul_zero, smul_smul]
  have h : (m:ℝ)⁻¹^(p-1)*(m:ℝ)^p = m := by
    rw [inv_pow, pow_sub₀ _ (by positivity) (by omega), pow_one]
    field_simp
  rw [mul_comm, h]
  simp [Prod.smul_mk, smul_add]
  exact Prod.ext rfl (add_zero ((m:ℝ) • C.2))

theorem shear_raw (hf : Raw p C ξ L F a) (hp : 2 ≤ p) (h : H.IsSymm) :
    Raw p (C.1 + act H ξ, C.2) ξ L (fun m ↦ shear ((probeScale p m)⁻¹ • H) (F m)) a := by
  obtain ⟨w,hw,hw₀,e⟩ := hf
  refine ⟨_,rap_shrink (p:=p) (H:=H) hw,?_,?_⟩
  · rw [shrink, zero_pow (by omega : p-1 ≠ 0), zero_smul, shear_zero hw.rapid, hw₀]
  · filter_upwards [e,small_tendsto.eventually hw.eventually,eventually_gt_atTop 0] with m em rm hm
    rw [em, carry, (cRapOp_shear _).toRapOp.smul _
        (rapid_dilate _ (rm.rapid.disp _)), shear_dilate, shrink_eq hp hm,
      shear_disp (show (shrink p H (m:ℝ)⁻¹).IsSymm from h.smul _) _ rm.rapid, move_center hp hm]
    rfl

public theorem provider [OscAPI] : PacketAPI where
  high_energy := Variance.high_energy
  low_weighted hf hi hs _ hb := Low.weighted_limit hf hi hs hb
  probe_raw := probe_raw
  diff hf hp _ hv := diff hf hp hv
  mul hf _ hu := mul hf hu
  flip := flip
  shear hf hp _ h := shear_raw hf hp h
  projected := projected
  projected_zero := projected_zero
  ip_lim := pairing_limit
  localize hf hg hs ht _ _ hu huz hv hvz _ hK := localize hf hg hs ht hu huz hv hvz hK

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Packet.Proof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Packet.Proof
