module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.BoxPacking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel

/-!
# Packing on one mode
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]


open Boxes

namespace ModePacking

open Analysis.Langlands MeasureTheory.Langlands

variable (X : UDual G)

open scoped Matrix

lemma corr_poly (A B : X.Mat) (x : G) :
    mulCorr (haarProb G) (X.poly A) (X.poly B) x = X.poly (B * Aᴴ) x := by
  simp only [mulCorr, UDual.poly_mul_right]
  rw [X.integral_conj_poly_mul A (f := X.poly (X.ρ x * B))
      (integrable_haarProb_continuous (by fun_prop)),
    X.fourier_poly, X.poly_apply, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

lemma corr_one (x : G) : mulCorr (haarProb G) (X.poly 1) (X.poly 1) x = X.poly 1 x := by
  simp [corr_poly]

variable [T2Space G] [SecondCountableTopology G]
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} [∀ p, IsFiniteMeasure (h p)]
variable (hc : ∀ p, p ∉ S → IsCentralMeasure (h p))

include hc in
lemma box_kernel (r u x y : ℝ) :
    rawKernel S h (mulCorr (kappa G) (box r u x (X.poly 1)) (box r u y (X.poly 1))) =
      (X.dim:ℂ)^2 * pulseK S (poleCoeff X) (traceCoeff h X) r u (x-y) := by
  rw [rawKernel_eq_of_mode S h hc ((box_signal ..).mulCorr (box_signal ..)) X]
  · rw [pulseK, ← timeKernel_const_mul]
    congr 1
    funext t
    rw [box_corr, corr_one]
    simp [X.poly_apply, sq, mul_comm]
  · intro t
    exact ⟨(pulseCorr r u (x-y-t.toAdd):ℂ) • 1,
      fun g => by rw [box_corr, corr_one, X.poly_smul]; rfl⟩

def modulator (d ξ x : ℝ) : ℂ := d * Complex.exp (Complex.I * ξ * x)

lemma norm_modulator {d : ℝ} (hd : 0 ≤ d) (ξ x) : ‖modulator d ξ x‖ = d := by
  simp [modulator, Complex.norm_exp, abs_of_nonneg hd]

include hc in
lemma modulated (r u x y d ξ : ℝ) :
    (rawKernel S h (mulCorr (kappa G)
      (box r u x (modulator d ξ x • X.poly 1))
      (box r u y (modulator d ξ y • X.poly 1)))).re / 2 =
      d^2 * (X.dim:ℝ)^2 / 2 * (Complex.exp (-Complex.I * ξ * ((x-y:ℝ):ℂ)) *
        pulseK S (poleCoeff X) (traceCoeff h X) r u (x-y)).re := by
  rw [box_smul, box_smul, mulCorr_smul_left, mulCorr_smul_right, rawKernel_smul,
    rawKernel_smul, box_kernel X hc]
  rw [div_mul_eq_mul_div, ← Complex.re_ofReal_mul]
  congr 2
  rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg (_ * _), Complex.exp_add,
    modulator, modulator, map_mul,
      ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

end ModePacking

open ModePacking
variable [T2Space G] [SecondCountableTopology G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

omit [SecondCountableTopology G] in
lemma IsSpectralEnergy.small_box (he : IsSpectralEnergy E S h)
    (r : ℝ) {u} (hu : 0 < u) (X : UDual G) :
    let f := X.poly 1
    ∃ d > 0, ∃ B : ℝ≥0, ∀ z : ℂ, ‖z‖ ≤ d →
      (∀ g, 0 ≤ ((1 + z • f) g).re) ∧ E (rectangle r u (1 + z • f)) ≤ B := by
  intro f
  let d := 1 / (‖f‖ + 1)
  have hp (z : ℂ) (hz : ‖z‖ ≤ d) (g) : 0 < ((1 + z • f) g).re := by
    change 0 < 1 + (z * f g).re
    have b : ‖z * f g‖ < 1 := by
      rw [norm_mul]
      apply lt_of_le_of_lt (mul_le_mul hz (f.norm_coe_le_norm g) (norm_nonneg _) (by positivity))
      dsimp [d]
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    linarith [(abs_le.mp (Complex.abs_re_le_norm (z * f g))).1]
  let T : (ℂ × X.Mat) →ₗ[ℂ] C(G, ℂ) :=
    { toFun := fun a => a.1 • (1 : C(G, ℂ)) + X.poly a.2
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, X.poly_add, add_smul]; abel
      map_smul' := by intros; simp [X.poly_smul, smul_add, mul_smul] }
  have hw (f : T.range) (z : G) : ∃ g : T.range, ∀ y, g.val y = f.val (y*z) := by
    obtain ⟨_,⟨a,A⟩,rfl⟩ := f
    refine ⟨T.rangeRestrict (a, X.ρ z * A), fun y => ?_⟩
    change a * 1 + X.poly _ _ = a * 1 + X.poly _ _
    rw [X.poly_mul_right]
  let K := (fun z : ℂ => 1 + z • f) '' Metric.closedBall 0 d
  have hK : IsCompact K := (isCompact_closedBall _ _).image (by fun_prop)
  have hk : ∀ v ∈ K, v ∈ T.range := by
    rintro _ ⟨z,-,rfl⟩
    refine ⟨(1,z • 1), ?_⟩
    change (1 : ℂ) • 1 + X.poly (z • 1) = 1 + z • f
    rw [one_smul, X.poly_smul]
  obtain ⟨B,hB⟩ := he.bound_rectangle_space he.cap r hu T.range (by infer_instance) hw hK hk
    (by rintro _ ⟨z,hz,rfl⟩; exact hp z (by simpa using hz))
  exact ⟨d, by positivity, B, fun z hz =>
    ⟨fun g => (hp z hz g).le, hB _ ⟨z, by simpa, rfl⟩⟩⟩

lemma IsSpectralEnergy.mixedPacked (he : IsSpectralEnergy E S h)
    (hc : ∀ p, p ∉ S → IsCentralMeasure (h p))
    (X : UDual G) (r : ℝ) {u} (hu : 0 < u) :
    MixedPacked S (poleCoeff X) (traceCoeff h X) r u := by
  obtain ⟨d,hd,B,hB⟩ := he.small_box r hu X
  let δ := d^2 * (X.dim:ℝ)^2 / 2
  have := X.dim_pos
  refine ⟨δ, by positivity, 2*B - ((pulseK S 1 1 r u 0).re +
    δ * (pulseK S (poleCoeff X) (traceCoeff h X) r u 0).re), ?_⟩
  intro ξ n x c pc hx
  have t := he.tilePacking_avg (B := B) r
    (fun i => modulator d ξ (x i) • X.poly 1) (by
      intro i z hz
      rw [← mul_smul]
      apply hB
      rw [norm_mul, norm_modulator hd.le]
      exact mul_le_of_le_one_left hd.le hz) hx pc
  have := he.prob
  simp only [modulated X hc] at t
  exact t.bound (by simp [δ])

end OAI.NumberTheory.Langlands.ArithmeticIntersections
