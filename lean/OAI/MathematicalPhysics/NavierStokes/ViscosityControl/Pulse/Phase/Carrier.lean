module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Phase

/-!
# Verifying the packet assumptions

Carrier and harmonic estimates for V §3 in phase weights. We work with the
two frequency translates in each real modulation.
-/

open OAI.Analysis.VectorCalculus (R3)
open OAI.Analysis
open scoped NormEstimates VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped Real RealInnerProductSpace
open _root_.MeasureTheory
open Analysis.Fourier.WeightedSobolev.HartleySpace
namespace Phase

variable {m : ℕ} (p : Phase)

local notation "A" => Gauge.lift (p.G m)
local notation "ε" => p.eps
local notation "e₀" => p.frame.e

def price (m : ℕ) : ℝ := 3 ^ m
theorem pp (m : ℕ) : 0 < price m := by unfold price; positivity

/-! ## Estimating modulations -/

def offset (j : ℤ) (ξ : R3) := ξ - (j : ℝ) • p.k

/-- L² envelope, after pulling out the indicated frequency weights. -/
def Envelope (v : Vel m) (B : ℝ) (C : R3 → ℝ) : Prop :=
  ∃ g : R3 → ℝ, (∀ ξ, 0 ≤ g ξ) ∧ Product.Bound 2 g B ∧
    ∀ᵐ ξ ∂volume, (p.G m).w ξ * ‖v.hartleyTransform ξ‖ ≤ C ξ * g ξ

/-- Low estimate available when harmonic is differentiated.
`C` is the high-frequency constant. -/
def band (C : ℝ) (ξ : R3) := min C (ε * br ξ * angularFrequency ξ)

section
variable {p} {v : Vel m} {B K : ℝ}

theorem Envelope.high {C : R3 → ℝ} (h : p.Envelope v B C) (hK : 0 ≤ K) (hC : ∀ ξ, C ξ ≤ K) :
    ‖(p.G m).lift v‖ ≤ K * B := by
  obtain ⟨_, hg, hb, h⟩ := h
  refine ((hb.mul hK).mono (Lp.aestronglyMeasurable _) ?_).le
  filter_upwards [h, (p.G m).norm_ae v.hasHart] with ξ h e
  rw [e]
  exact h.trans ((mul_le_mul_of_nonneg_right (hC ξ) (hg ξ)).trans (Real.le_norm_self _))

theorem Envelope.low (h : p.Envelope v B (p.band K)) :
    ‖(p.G m).soft.lift v‖ ≤ B * p.eps := by
  rw [mul_comm]
  have he := p.ep
  obtain ⟨g, hg, hb, h⟩ := h
  refine ((hb.mul (by positivity)).mono (Lp.aestronglyMeasurable _) ?_).le
  filter_upwards [h, (p.G m).soft.norm_ae v.hasHart] with ξ h e
  have hb := br_pos ξ
  refine le_trans ?_ (Real.le_norm_self _)
  rw [e, Gauge.soft_w, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [mul_right_comm _ (g ξ), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((min_le_right ..).trans
    (mul_le_mul_of_nonneg_left (rad_br ξ) (by positivity))) (hg ξ)

end

theorem band_pay (ξ : R3) {l : ℤ} (hl : l ≠ 0) {y C : ℝ} (hr : y ≤ angularFrequency ξ)
    (h : y ≤ C * br (p.offset l ξ) ^ 2) :
    y ≤ p.band C ξ * br (p.offset l ξ) ^ 2 := by
  rw [band, min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min h (hr.trans ?_)
  rw [mul_right_comm _ (angularFrequency ξ)]
  refine le_mul_of_one_le_left (angularFrequency_nn _) ?_
  rw [mul_assoc, eps, ← div_eq_inv_mul, le_div_iff₀ p.pos, one_mul]
  let η := p.offset l ξ
  have ht : angularFrequency ξ + angularFrequency η ≤ br ξ * br η := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (br_pos _).le (br_pos _).le)
    rw [mul_pow, br, br, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linear_combination sq_nonneg (1 - angularFrequency ξ * angularFrequency η)
  exact ((p.split ξ hl).trans ht).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (one_br _) (by decide)) (br_pos _).le)

/-- Estimate on each of two frequency translates, for a modulated amplitude
with branch vectors `u`. The harmonics are `±j`. -/
theorem harmonic_envelope (d : Amp m)
    (j : ℤ) (hj : 0 < j) (hj' : j ≤ 2)
    (u : R3 → ℤ → R3) {v : Vel m}
    (hv : v.HasHartleyTransform (fun ξ => (2 : ℝ)⁻¹ • (
      d.hartleyTransform (p.offset j ξ) • u ξ j + d.hartleyTransform (p.offset (-j) ξ) • u ξ (-j))))
    (C : R3 → ℝ) (hu : ∀ ξ l, |l| = j → ‖u ξ l‖ ≤ C ξ * br (p.offset l ξ) ^ 2) :
    p.Envelope v (price m * ‖d‖) C := by
  let g η := (H (m + 2)).w η * ‖d.hartleyTransform η‖
  have hg := (H (m + 2)).high d
  rw [Gauge.norm_H] at hg
  have hb l : Product.Bound 2 (fun ξ => g (p.offset l ξ)) ‖d‖ :=
    hg.comp (show MeasurePreserving (p.offset l) volume volume from
      measurePreserving_sub_right volume _)
  have hp : 0 ≤ 2⁻¹ * price m := mul_nonneg (by positivity) (pp m).le
  have hs := ((hb j).add (hb (-j)) one_le_two).mul hp
  rw [← two_mul, ← mul_assoc, mul_right_comm _ _ (2 : ℝ), inv_mul_cancel₀ (by norm_num),
    one_mul] at hs
  have g₀ η : 0 ≤ g η := mul_nonneg ((H _).nonneg η) (norm_nonneg _)
  refine ⟨_, fun ξ => mul_nonneg hp (add_nonneg (g₀ _) (g₀ _)), hs, ?_⟩
  filter_upwards [hv.ae] with ξ hx
  let a l := d.hartleyTransform (p.offset l ξ) • u ξ l
  have h (l) (hl : |l| = j) :
      (p.G m).w ξ * ‖a l‖ ≤ C ξ * price m * g (p.offset l ξ) := by
    let η := p.offset l ξ
    have hl' : |(l : ℝ)| ≤ 2 := by exact_mod_cast hl.trans_le hj'
    have hA : (p.G m).w ξ ≤ price m * br η ^ m :=
      p.shifted m ξ hl'
    unfold a; rw [norm_smul]
    refine (mul_le_mul hA
      (mul_le_mul_of_nonneg_left (hu ξ l hl) (norm_nonneg _)) (by positivity)
      (((p.G m).nonneg _).trans hA)).trans_eq ?_
    change _ * (‖d.hartleyTransform η‖ * (C ξ * br η ^ 2)) = _ * ((H (m + 2)).w η * ‖d.hartleyTransform η‖)
    rw [H_w]; ring
  have hw := (p.G m).nonneg ξ
  rw [hx, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsum : (p.G m).w ξ * ‖a j + a (-j)‖ ≤
      C ξ * price m * (g (p.offset j ξ) + g (p.offset (-j) ξ)) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hw).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (h _ (abs_of_pos hj)) (h _ (by rw [abs_neg, abs_of_pos hj]))
  rw [mul_left_comm _ 2⁻¹]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

theorem harmonics (d : Amp m) {C : ℝ} (hC : 0 ≤ C)
    (j : ℤ) (hj : 0 < j) (hj' : j ≤ 2)
    (u : R3 → ℤ → R3) {v : Vel m}
    (hv : v.HasHartleyTransform (fun ξ => (2 : ℝ)⁻¹ • (
      d.hartleyTransform (p.offset j ξ) • u ξ j + d.hartleyTransform (p.offset (-j) ξ) • u ξ (-j))))
    (hu : ∀ ξ l, |l| = j → ‖u ξ l‖ ≤ C * br (p.offset l ξ) ^ 2) :
    ‖A v‖ ≤ C * price m * ‖d‖ := by
  rw [mul_assoc]
  exact (p.harmonic_envelope d j hj hj' u hv (fun _ => C) hu).high hC (fun _ => le_rfl)

theorem distance (ξ : R3) {l : ℤ} (hl : |l| = 1) :
    |ε * angularFrequency ξ - 1| ≤ ε * br (p.offset l ξ) := by
  have he : angularFrequency ((l : ℝ) • p.k) = p.N := by
    rw [p.rad_shear, show |(l : ℝ)| = 1 by exact_mod_cast hl, one_mul]
  have hp : 0 < 2 * π := by positivity
  rw [← p.eN, ← mul_sub, abs_mul, abs_of_pos p.ep, ← he]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (rad_br _)) p.ep.le
  rw [angularFrequency, angularFrequency, ← mul_sub, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) hp.le

/-! ## Leading harmonic and heat defect -/

def Ltop (d : Amp m) := Fourier.WeightedSobolev.HartleySpace.map (line e₀) (modCos p.k d)
def L (d : Amp m) := toWeight (.polynomial m) (p.Ltop d)
def F (d : Amp m) := p.L d + ε ^ 2 • Fourier.WeightedSobolev.HartleySpace.coordLaplacian (.polynomial m) (p.Ltop d)

variable (d : Amp m)

theorem L_hart : (p.L d).HasHartleyTransform (fun ξ => (2 : ℝ)⁻¹ •
    (d.hartleyTransform (p.offset 1 ξ) • e₀ + d.hartleyTransform (p.offset (-1) ξ) • e₀)) := by
  refine (((d.hasHart.modCos p.k).map (line e₀)).toWeight (w0 m)).congr (fun ξ => ?_)
  simp only [offset, Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add,
    line_apply, smul_eq_mul]
  module

theorem F_hart :
    (p.F d).HasHartleyTransform (fun ξ => (1 - (ε * angularFrequency ξ) ^ 2) • (p.L d).hartleyTransform ξ) := by
  rw [L, hartleyTransform_toWeight (w0 m)]
  have h := (p.Ltop d).hasHart
  refine ((h.toWeight (w0 m)).add ((h.coordLaplacian le_rfl).smul _)).congr (fun ξ => ?_)
  rw [angularFrequency]
  module

theorem L_le : ‖A (p.L d)‖ ≤ price m * ‖d‖ := by
  rw [← one_mul (price m)]
  refine p.harmonics d zero_le_one 1 (by decide) (by decide)
    (fun _ _ => e₀) (p.L_hart d) (fun _ _ _ => ?_)
  rw [p.frame.norm_e, one_mul]
  exact one_le_pow₀ (one_br _)

theorem distance_high (ξ : R3) {l : ℤ} (hl : |l| = 1) :
    ε * angularFrequency ξ ≤ 2 * br (p.offset l ξ) := by
  rw [two_mul]
  refine sub_le_iff_le_add.mp (le_trans ?_ (mul_le_of_le_one_left (br_pos _).le p.e1))
  exact (sub_le_sub_left (one_br _) _).trans ((le_abs_self _).trans (p.distance ξ hl))

theorem F_le : ‖A (p.F d)‖ ≤ 3 * price m * ‖d‖ * ε := by
  have he := p.ep
  refine (p.harmonics d (C := 3 * ε) (by positivity) 1 (by decide) (by decide)
    (fun ξ _ => (1 - (ε * angularFrequency ξ) ^ 2) • e₀) ((p.F_hart d).congr_ae ?_) ?_).trans_eq (by ring)
  · filter_upwards [(p.L_hart d).ae] with ξ e
    rw [e]; module
  intro ξ l hl
  rw [norm_smul, p.frame.norm_e, mul_one, Real.norm_eq_abs]
  have hb := one_br (p.offset l ξ)
  have h := p.distance ξ hl
  have hu : |ε * angularFrequency ξ + 1| ≤ 3 * br (p.offset l ξ) := by
    have := angularFrequency_nn ξ
    rw [abs_of_nonneg (by positivity)]
    linear_combination p.distance_high ξ hl + hb
  rw [abs_sub_comm, show ∀ x : ℝ, x ^ 2 - 1 = (x + 1) * (x - 1) from fun x => by ring, abs_mul]
  exact (mul_le_mul hu h (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-! ## Seed accuracy -/

def X (ξ : R3) := (2 * π) • VectorCalculus.cross ξ (VectorCalculus.cross e₀ p.frame.n)

theorem wave_hart : (wave p.frame p.N d).HasHartleyTransform (fun ξ => (2 : ℝ)⁻¹ •
    (d.hartleyTransform (p.offset 1 ξ) • p.X ξ + d.hartleyTransform (p.offset (-1) ξ) • (-p.X ξ))) := by
  refine (((modSin_hart p.k d).map (line (VectorCalculus.cross e₀ p.frame.n))).curl (w1 m)).congr (fun ξ => ?_)
  simp only [offset, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    line_apply, smul_eq_mul, neg_neg, sub_eq_add_neg]
  rw [X, map_smul, Vector.curl_eq, show VectorCalculus.ofRealVec ℝ ξ = ξ from rfl]
  module

theorem X_k : p.X p.k = p.N • e₀ := by
  rw [X, k, Frame.k, VectorCalculus.cross_smul_left, VectorCalculus.cross_cross_right, VectorCalculus.dot_self, VectorCalculus.dot_eq_inner,
    real_inner_comm, p.frame.perp, p.frame.norm_n, zero_smul, one_pow, one_smul, sub_zero,
    smul_smul, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]

theorem X_le (ξ : R3) : ‖p.X ξ‖ ≤ angularFrequency ξ := by
  have h := VectorCalculus.norm_cross_le e₀ p.frame.n
  rw [p.frame.norm_e, p.frame.norm_n, one_mul] at h
  unfold X
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((VectorCalculus.norm_cross_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) h)) (by positivity)

theorem seed_branch (ξ : R3) (l : ℤ) (hl : |l| = 1) :
    ‖ε • (l : ℝ) • p.X ξ - e₀‖ ≤ ε * br (p.offset l ξ) ^ 2 := by
  let η := p.offset l ξ
  have hl' : |(l : ℝ)| = 1 := by exact_mod_cast hl
  have hx : p.X η = p.X ξ - (l : ℝ) • p.X p.k := by
    unfold X η offset
    rw [VectorCalculus.cross_sub_left, VectorCalculus.cross_smul_left, smul_sub, smul_comm (2 * π)]
  have hu : ε • (l : ℝ) • p.X η = ε • (l : ℝ) • p.X ξ - e₀ := by
    rw [hx, p.X_k, smul_sub, smul_sub, smul_smul (l : ℝ) (l : ℝ), ← sq,
      ← sq_abs, hl', one_pow, one_smul, smul_smul ε p.N, p.eN, one_smul]
  rw [← hu, norm_smul, norm_smul,
    Real.norm_of_nonneg p.ep.le, Real.norm_eq_abs, hl', one_mul]
  exact mul_le_mul_of_nonneg_left ((p.X_le η).trans ((rad_br η).trans
    (le_self_pow₀ (one_br η) (by decide)))) p.ep.le

theorem seed_le :
    ‖A (ε • wave p.frame p.N d - p.L d)‖ ≤ price m * ‖d‖ * ε := by
  have he := p.ep
  refine (p.harmonics d (by positivity) 1 (by decide) (by decide)
    _ ?_ p.seed_branch).trans_eq (by ring)
  refine (((p.wave_hart d).smul ε).sub (p.L_hart d)).congr (fun ξ => ?_)
  rw [Int.cast_neg, Int.cast_one]
  module

theorem seed_envelope :
    p.Envelope (wave p.frame p.N d) (price m * ‖d‖) (p.band (2 * p.N)) := by
  refine p.harmonic_envelope d 1 (by decide) (by decide) (fun ξ l => (l : ℝ) • p.X ξ)
    ((p.wave_hart d).congr (fun ξ => by simp)) _ (fun ξ l hl => ?_)
  rw [norm_smul, Real.norm_eq_abs, show |(l : ℝ)| = 1 by exact_mod_cast hl, one_mul]
  refine (p.X_le ξ).trans (p.band_pay ξ (abs_pos.mp (by rw [hl]; decide)) le_rfl ?_)
  rw [mul_comm 2, mul_assoc, ← inv_mul_le_iff₀ p.pos]
  exact (p.distance_high ξ hl).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (one_br _) (by decide)) zero_le_two)

/-! ## Self stress -/

def beat (g : Amp m) := modCos ((2 : ℝ) • p.k) g

theorem flux_eq (hm : 2 ≤ m) (c : ℝ) :
    flux c (p.L d) = (2 : ℝ) • toWeight (.polynomial m)
      (tensor e₀ (deposit c d) + tensor e₀ (p.beat (deposit c d))) := by
  change 2 ≤ (Fourier.WeightedSobolev.Weight.polynomial m).order at hm
  apply Fourier.WeightedSobolev.HartleySpace.ext; intro x
  rw [flux, Fourier.WeightedSobolev.HartleySpace.smul_apply hm, Fourier.WeightedSobolev.HartleySpace.outer_apply hm, L, coe_toWeight (w0 m), Ltop,
    Fourier.WeightedSobolev.HartleySpace.map_apply (ord m), line_apply, modCos_apply (ord m), Fourier.WeightedSobolev.HartleySpace.smul_apply hm,
    coe_toWeight (w0 m), Fourier.WeightedSobolev.HartleySpace.add_apply (ord m), tensor_apply, tensor_apply, beat,
    modCos_apply (ord m), deposit, Fourier.WeightedSobolev.HartleySpace.smul_apply (ord m), times_apply,
    real_inner_smul_left, mul_left_comm (2 * π), Real.cos_two_mul]
  have e (a : ℝ) : VectorCalculus.outer (a • e₀) (a • e₀) = (a * a) • VectorCalculus.outer e₀ e₀ := by
    change VectorCalculus.outerCLM ℝ (a • e₀) (a • e₀) = _
    rw [map_smul, map_smul, _root_.smul_apply, smul_smul]
    rfl
  rw [e]
  simp only [smul_eq_mul]
  module

theorem transverse (ξ : R3) (l : ℤ) :
    ‖Dsym (-ξ) (VectorCalculus.outer e₀ e₀)‖ ≤ angularFrequency (p.offset l ξ) := by
  let η := p.offset l ξ
  have h : ⟪e₀, η⟫ = ⟪e₀, ξ⟫ := by
    simp only [η, offset, k, Frame.k, inner_sub_right, real_inner_smul_right,
      p.frame.perp, mul_zero, sub_zero]
  rw [Dsym, _root_.neg_apply, norm_neg, ContinuousLinearMap.comp_apply]
  refine (Leray.le_apply ..).trans ?_
  rw [Vector.mat_eq, show VectorCalculus.ofRealVec ℝ (-ξ) = -ξ from rfl, VectorCalculus.outer_apply,
    VectorCalculus.dot_eq_inner, inner_neg_right, ← h, norm_smul, norm_smul, norm_neg, norm_neg,
    Real.norm_of_nonneg (by positivity), p.frame.norm_e, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [p.frame.norm_e, one_mul] using norm_inner_le_norm (𝕜 := ℝ) e₀ η

theorem beat_envelope (g : Amp m) :
    p.Envelope (Fourier.WeightedSobolev.HartleySpace.reflect (stress e₀ (p.beat g))) (price m * ‖g‖) (p.band 1) := by
  refine p.harmonic_envelope g 2 (by decide) le_rfl
    (fun ξ _ => Dsym (-ξ) (VectorCalculus.outer e₀ e₀)) ?_ _ (fun ξ l hl => ?_)
  · refine (stress_hart e₀ (p.beat g)).reflect.congr_ae ?_
    filter_upwards [(tensor_hart e₀ (p.beat g) (g.hasHart.modCos _)).ae] with ξ h
    simp only [neg_neg, h, offset, Int.cast_neg, Int.cast_ofNat, neg_smul, sub_neg_eq_add,
      smul_eq_mul]
    rw [map_smul]
    module
  · refine p.band_pay ξ (abs_pos.mp (by rw [hl]; decide))
      (by simpa [offset] using p.transverse ξ 0) ?_
    rw [one_mul]
    exact (p.transverse ξ l).trans ((rad_br _).trans (le_self_pow₀ (one_br _) (by decide)))

def J (g : Amp m) := stress e₀ g + stress e₀ (p.beat g)

theorem J_hart (hm : 2 ≤ m) (c : ℝ) :
    ((2 : ℝ) • p.J (deposit c d)).HasHartleyTransform (fun ξ => Dsym ξ ((flux c (p.L d)).hartleyTransform (-ξ))) := by
  let g := deposit c d
  rw [p.flux_eq d hm]
  refine (((stress_hart e₀ g).add (stress_hart ..)).smul _).congr_ae ?_
  filter_upwards [((((tensor e₀ g).hasHart.add (tensor e₀ (p.beat g)).hasHart).toWeight
    (w0 m)).smul (2 : ℝ)).ae_neg] with ξ h
  rw [h, map_smul, map_add]

theorem J_le (g : Amp m) :
    ‖A (p.J g)‖ ≤ ‖stress e₀ g‖ + price m * ‖g‖ := by
  rw [J, map_add]
  refine (norm_add_le ..).trans (add_le_add (p.G_H _) ?_)
  simpa only [Gauge.reflect, one_mul] using
    (p.beat_envelope g).high zero_le_one (fun ξ => min_le_left ..)

/-! ## Uniform bounds -/

public theorem packets (hm : 2 ≤ m) (f : Frame) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : C(X, ℝ)) (a : C(X, Amp m)) :
    ∀ᶠ B in atTop, ∀ (p : Phase), p.frame = f →
    ∀ (x : X), Nonempty (Packet p (c x) B
      (wave f p.N (a x)) (response f.e (c x) (a x))) := by
  let g := fun x => deposit (c x) (a x)
  have hg : Continuous g := by unfold g deposit; fun_prop
  have hc : Continuous (fun x => max (3 * (price m * ‖a x‖))
      (‖stress f.e (g x)‖ + price m * ‖g x‖)) := by fun_prop
  obtain ⟨K, hK⟩ := (isCompact_range hc).bddAbove
  filter_upwards [eventually_ge_atTop K] with B hB p hp x
  have h := (hK (mem_range_self x)).trans hB
  rw [← hp, max_le_iff] at h
  rw [← hp]
  have he := p.ep
  have ha : 0 ≤ price m * ‖a x‖ := mul_nonneg (pp m).le (norm_nonneg _)
  have hg : 0 ≤ price m * ‖g x‖ := mul_nonneg (pp m).le (norm_nonneg _)
  have ht := norm_nonneg (stress p.frame.e (g x))
  have h' : price m * ‖a x‖ ≤ B := by linear_combination h.1 + 2 * ha
  refine ⟨⟨_, _, _, (p.seed_le _).trans (mul_le_mul_of_nonneg_right h' he.le), (p.L_le _).trans h',
    (p.F_le _).trans ?_, (p.J_le (g x)).trans h.2, ?_, p.F_hart _,
    (p.seed_envelope _).low.trans ?_, ?_, p.J_hart _ hm _⟩⟩
  · linear_combination p.eps * h.1
  · change ‖stress p.frame.e (g x)‖ ≤ B
    exact (le_add_of_nonneg_right hg).trans h.2
  · exact mul_le_mul_of_nonneg_right h' he.le
  · change ‖(p.G m).soft.lift (p.J (g x) - stress _ (g x))‖ ≤ _
    rw [J, add_sub_cancel_left, ← (p.G m).soft.reflect]
    refine (p.beat_envelope (g x)).low.trans ?_
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left ht).trans h.2) he.le

private theorem br_min (ξ : R3) : br ξ * min 1 (angularFrequency ξ) ≤ 2 * angularFrequency ξ := by
  have hr := angularFrequency_nn ξ
  have h : br ξ ≤ 1 + angularFrequency ξ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [add_mul, one_mul, two_mul]
  exact add_le_add (min_le_right ..) (mul_le_of_le_one_right hr (min_le_left ..))

/-- Also extract a frequency envelope for dyadic estimation of the data.
High estimate: cost `N`. Low estimate: cost `r²/N`, `r` the angular
frequency radius; this uses one factor `r` from the curl,
the boost `N/⟨ξ⟩`, and that to get L¹ we can still afford an inverse
power of `r` near zero. -/
public theorem wave_envelope (hm : 3 ≤ m) :
    ∃ K > 0, ∀ (p : Phase) (d : Amp m),
      ∃ M : R3 → ℝ, (∀ ξ, 0 ≤ M ξ) ∧ Integrable M ∧ (∫ ξ, M ξ) ≤ K * ‖d‖ ∧
      ∀ᵐ ξ ∂volume, ‖(wave p.frame p.N d).hartleyTransform ξ‖ ≤
        min p.N (angularFrequency ξ ^ 2 / p.N) * M ξ := by
  obtain ⟨K, hK, hw⟩ := uniform_wiener hm
  obtain ⟨D, hD, h⟩ := wiener_diss K hK
  have := pp m
  refine ⟨2 * D * price m, by positivity, fun p d => ?_⟩
  obtain ⟨g, hg, hb, ha⟩ := p.seed_envelope d
  obtain ⟨M, hm, hi, hl, he⟩ := (h _ (hw p) p.G_one).envelope hb hg
  refine ⟨_, fun ξ => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hm ξ), hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  filter_upwards [ha, he] with ξ ha he
  refine le_of_mul_le_mul_left (ha.trans ?_) (zero_lt_one.trans_le (p.G_one ξ))
  rw [he, Gauge.diss_w _ zero_le_one, one_mul]
  let b := p.band (2 * p.N) ξ
  have h : b * min 1 (angularFrequency ξ) ≤ min p.N (angularFrequency ξ ^ 2 / p.N) * 2 := by
    rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hr := angularFrequency_nn ξ
    have he := p.ep
    have hp := p.pos
    rw [div_eq_inv_mul, ← eps]
    apply le_min
    · unfold b band
      refine (mul_le_mul (min_le_left ..) (min_le_left ..) (by positivity) (by positivity)).trans ?_
      rw [mul_one, mul_comm]
    · unfold b band
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
      linear_combination (p.eps * angularFrequency ξ) * br_min ξ
  have hm := hm ξ
  have hw := (p.G m).nonneg ξ
  unfold b at h
  linear_combination (M ξ * (p.G m).w ξ) * h

end Phase

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
