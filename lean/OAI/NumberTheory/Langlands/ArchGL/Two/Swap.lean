module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.ArchGL.Two.Profile
public import OAI.NumberTheory.Langlands.AddCharacter
import OAI.NumberTheory.Langlands.ArchGL.Diff.Transform
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Ordinary interchange via Fourier transform

When the first inducing character is at least as large (real exponent) as the second,
we construct a nonzero intertwiner to the swapped principal series.
No analytic continuation or intertwining integral. Instead Fourier-transform
the homogeneous profile via high finite differences.
-/

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.ArchGL.Two

open MeasureTheory.Langlands

open Arch Diff

variable {K : Type} [NontriviallyNormedField K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma det_right (g : MGL 2 K) : (right g).det = MGL.det g := by
  let e : (Fin 2 → K) ≃ₗ[K] K × K :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun x => ![x.1, x.2]
      left_inv := by intro; ext i; fin_cases i <;> rfl
      right_inv := by intro; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : right g = e.toLinearMap ∘ₗ (Matrix.toLin' g.val.transpose) ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext (fun x => ?_)
    simp [right_apply, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [h, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_transpose]
  rfl

variable [LocalFld K] [IsArch K]

section Measure
variable [MeasurableSpace K] [BorelSpace K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

omit [IsArch K] in
private lemma jacobian (μ : Measure (K × K)) [μ.IsAddHaarMeasure]
    (A : K × K →ₗ[K] K × K) {z : Kˣ} (hA : A.det = z) (F : K × K → ℂ) :
    (∫ x, F (A x) ∂μ) = ((modulus K z : ℝ) : ℂ)⁻¹ * ∫ x, F x ∂μ := by
  let T := A.restrictScalars ℝ
  have hd : |T.det| = modulus K z := by
    rw [LinearMap.det_restrictScalars, hA, ← Real.norm_eq_abs, norm_algebra_norm,
      coe_modulus, absDegree_eq_real_finrank]
  have hn : T.det ≠ 0 :=
    abs_pos.mp (by rw [hd, coe_modulus]; exact pow_pos (norm_pos_iff.mpr z.ne_zero) _)
  have he : MeasurableEmbedding T :=
    T.continuous_of_finiteDimensional.measurableEmbedding (T.equivOfDetNeZero hn).injective
  change (∫ x, F (T x) ∂μ) = _
  rw [← he.integral_map, μ.map_linearMap_addHaar_eq_smul_addHaar hn,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hd,
    Complex.real_smul, Complex.ofReal_inv]

end Measure

private def freq (ψ : AddCharacter K) : AddCharacter (K × K) :=
  .mk (fun y => ψ y.2) (by simp) (by fun_prop)

omit [LocalFld K] [IsArch K] in
private lemma freq_orbit (ψ : AddCharacter K) (hs : Function.Surjective ψ.scale)
    (φ : AddCharacter (K × K)) (hφ : φ ≠ 1) :
    ∃ g : MGL 2 K, ∀ x, freq ψ (right g x) = φ x := by
  let χ1 : AddCharacter K := .mk (fun x => φ (x, 0))
    (by intros; rw [← φ.map_add]; simp) (by fun_prop)
  let χ2 : AddCharacter K := .mk (fun x => φ (0, x))
    (by intros; rw [← φ.map_add]; simp) (by fun_prop)
  obtain ⟨a, ha⟩ := hs χ1
  obtain ⟨b, hb⟩ := hs χ2
  have he (x y) : φ (x, y) = ψ (x*a + y*b) := by
    rw [mul_comm x, mul_comm y, ψ.map_add, ← AddCharacter.scale_apply,
      ← AddCharacter.scale_apply, ha, hb]
    change _ = φ _ * φ _
    rw [← φ.map_add]; simp
  have : ∃ g : MGL 2 K, g 0 1 = a ∧ g 1 1 = b := by
    by_cases h : a = 0
    · have : b ≠ 0 := by
        intro h'
        apply hφ
        ext ⟨x, y⟩
        simp [he, h, h']
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a;0, b]
        (by simpa [Matrix.det_fin_two]), rfl, rfl⟩
    · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, a;1, b]
        (by simpa [Matrix.det_fin_two]), rfl, rfl⟩
  obtain ⟨g, h1, h2⟩ := this
  exact ⟨g, fun ⟨x, y⟩ => by simp [he, freq, right_apply, h1, h2]⟩

variable (χ : Fin 2 → LocalChar K)

omit [IsArch K] in
private lemma mult_swap (a d : Kˣ) :
    mult ![χ 1,χ 0] a d =
      (bottom χ (a*d) : ℂ) * ratio χ d * ((modulus K (a/d : Kˣ) : ℝ) : ℂ)⁻¹ := by
  let β := LocalChar.normPow K (1/2)
  have he (x : Kˣ) : ((modulus K x : ℝ) : ℂ) = (β x : ℂ)^2 := by
    rw [normPow_half, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [mult_eq, he, map_div, map_mul]
  simp only [β, ratio, top, bottom, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousMonoidHom.div_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
    Units.val_div_eq_div_val]
  field_simp

variable [HasArchCell]
section
variable [MeasurableSpace K] [BorelSpace K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K] (μ : Measure (K × K)) [μ.IsAddHaarMeasure]

private abbrev P (u : (principal χ).Smooth) (x) := prof χ x u

private lemma swap_cov (ψ : AddCharacter K) (v) (hv : freq ψ v ≠ 1) (n : ℕ)
    (hi : ∀ u w, Integrable (δ w (P χ u) n) μ)
    (p) (a d : Kˣ) (hp : Tri p a d) (u) :
    FT μ (freq ψ) (δ v (P χ ((principal χ).sρ p u)) n) =
      mult ![χ 1,χ 0] a d * FT μ (freq ψ) (δ v (P χ u) n) := by
  let A := (d : K)⁻¹ • right p
  have hA : A.det = (a/d : Kˣ) := by
    rw [LinearMap.det_smul, det_right, hp.det]
    simp [Module.finrank_prod]
    field_simp
  have hc (x) : freq ψ (A x) = freq ψ x := by
    change ψ _ = ψ _
    congr 1
    simp [A, right_apply, hp.zero, hp.bot]
    field_simp
  have he (x) : P χ ((principal χ).sρ p u) x =
      ((bottom χ (a*d) : ℂ) * ratio χ d) * P χ u (A x) := by
    unfold P
    rw [prof_sρ, hp.det, mul_assoc, ← prof_smul]
    simp [A]
  have heq := exchange (freq ψ) (hi u) v (A v)
  rw [hc] at heq
  rw [covariance A (map_add A) (jacobian μ A hA) he hc,
    mul_left_cancel₀ _ heq, ← mul_assoc, ← mult_swap]
  exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hv (Subtype.ext h))

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_special : ∃ u : (principal χ).Smooth,
    ∀ r : ℕ, P χ u (1, r) = if r = 0 then 1 else 0 := by
  let b : ContDiffBump (0 : K) := ⟨1/2, 1, by norm_num, by norm_num⟩
  obtain ⟨u, hu⟩ := exists_upper χ (fun x => (b x : ℂ))
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))
  refine ⟨u, fun r => ?_⟩
  rw [P, prof_upper, hu]
  split
  next e =>
    have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [e, hb]
  next e =>
    have hr : ‖(r : K)‖ = r := by simpa using (norm_algebraMap' K (r : ℝ))
    have : b r = 0 := by
      rw [← Function.notMem_support, b.support_eq]
      simpa [b, hr]
    simp [this]

omit [BorelSpace K] [μ.IsAddHaarMeasure] in
private lemma δ_not_all_zero [hμ : IsAddHaarMeasureForMapOrZero μ] (n : ℕ)
    (h : ∀ u v, δ v (P χ u) n =ᵐ[μ] 0) : False := by
  let := hμ.haar
  have hc (u) (v : K) (m : ℕ) (x : K) : ContinuousAt (δ (0, v) (P χ u) m) (1, x) := by
    induction m generalizing x with
    | zero => exact (contDiffAt_prof χ (x := (1, x)) (by simp [Prod.ext_iff]) u).continuousAt
    | succ m ih =>
      have : ContinuousAt (δ (0, v) (P χ u) m) ((1, x)+(0, v)) := by
        simpa using ih (x+v)
      exact (this.comp (f := (· + (0, v))) (by fun_prop)).sub (ih _)
  obtain ⟨u, hu⟩ := exists_special χ
  have hd (m r : ℕ) : δ (0, 1) (P χ u) m (1,(r : K)) = if r = 0 then (-1)^m else 0 := by
    induction m generalizing r with
    | zero => simp [δ, hu]
    | succ m ih =>
      simp only [δ]
      rw [show (1,(r : K)) + (0, 1) = ((1 : K), ((r+1:ℕ):K)) by simp, ih, ih]
      by_cases he : r = 0 <;> simp [he, pow_succ]
  have hz : δ (0, 1) (P χ u) n (1,(0:K)) ≠ 0 := by
    have h0 := hd n 0
    simp only [Nat.cast_zero, ↓reduceIte] at h0
    rw [h0]; simp
  have hp : 0 < μ {x | δ (0, 1) (P χ u) n x ≠ 0} :=
    μ.measure_pos_of_mem_nhds ((hc u 1 n 0).eventually_ne hz)
  exact hp.ne' (ae_iff.mp (h u (0, 1)))

private lemma exists_nonzero (ψ : AddCharacter K) (hs : Function.Surjective ψ.scale)
    (v) (hv : freq ψ v ≠ 1) (n : ℕ)
    (hi : ∀ u w, Integrable (δ w (P χ u) n) μ) :
    ∃ u, FT μ (freq ψ) (δ v (P χ u) n) ≠ 0 := by
  by_contra! h
  have he (u w) : FT μ (freq ψ) (δ w (P χ u) n) = 0 := by
    have heq := exchange (freq ψ) (hi u) v w
    rw [h, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr fun h => hv (Subtype.ext h)))
  refine δ_not_all_zero χ μ (n+1) (fun u w => δ_zero (hi u w) (fun φ hφ => ?_))
  obtain ⟨g, hg⟩ := freq_orbit ψ hs φ hφ
  obtain ⟨u, rfl⟩ : ∃ y, (principal χ).sρ g y = u :=
    ⟨(principal χ).sρ g⁻¹ u, by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl⟩
  have e (x) : P χ ((principal χ).sρ g u) x =
      (bottom χ (MGL.det g) : ℂ) * P χ u (right g x) := prof_sρ ..
  rw [covariance _ (map_add _) (jacobian μ _ (det_right g)) e hg, he, mul_zero, mul_zero]

end

public lemma swap_map (ψ : AddCharacter K) (hψ : ψ ≠ 1) (hs : Function.Surjective ψ.scale)
    (hd : (χ 1).exponent ≤ (χ 0).exponent) :
    let σ := principal ![χ 1, χ 0]
    ∃ T : (principal χ).Smooth →L[ℂ] σ.Smooth,
      (∀ g u, T ((principal χ).sρ g u) = σ.sρ g (T u)) ∧ T ≠ 0 := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure (K × K) := Measure.addHaar
  obtain ⟨n, hn⟩ := exists_nat_gt (degree χ + Module.finrank ℝ (K × K))
  have hi (u w) : Integrable (δ w (P χ u) n) μ := by
    refine (homogeneous χ u).integrable_δ ?_ hn w
    rw [Module.finrank_prod, degree, absDegree_eq_real_finrank]
    have hp : (0:ℝ) < Module.finrank ℝ K := by exact_mod_cast Module.finrank_pos
    push_cast
    nlinarith
  obtain ⟨v, hv⟩ : ∃ v, freq ψ v ≠ 1 := by
    by_contra! h
    exact hψ (AddCharacter.ext (fun x => h (0, x)))
  obtain ⟨L, hL⟩ := exists_FT_clm (prof χ) (fun u => hi u v) (freq ψ)
  obtain ⟨T, hT, he⟩ := frobenius ![χ 1, χ 0] (principal χ) L (by
    simp only [hL]
    exact swap_cov χ μ ψ v hv n hi)
  refine ⟨T, hT,?_⟩
  obtain ⟨u, hu⟩ := exists_nonzero χ μ ψ hs v hv n hi
  rintro rfl
  apply hu
  simpa using ((he u).trans (hL u)).symm

end OAI.NumberTheory.Langlands.ArchGL.Two
