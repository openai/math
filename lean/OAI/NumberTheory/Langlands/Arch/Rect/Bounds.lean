module

public import OAI.NumberTheory.Langlands.Arch.Rect.Quant
public import OAI.NumberTheory.Langlands.Arch.TestAPI
import OAI.NumberTheory.Langlands.Arch.Rect.Kernel
import OAI.NumberTheory.Langlands.MGL.Weights
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.Arch.Rect.RectBasic
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas

/-!
# Rectangular kernel estimates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

section

/-!
## Diagonal transformation of the kernel

If h=b and g=a diagonal, the scaling of positions is a_j/b_i.
Halfizing, compensating the upper coordinates by a change of variables,
leaves evaluation of a Schwartz function at lower diagonal ratios a_i/b_i and
upper simple dual variables b_i/a_{i+1}.
-/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

abbrev Torus (n : ℕ) (K : Type) [Monoid K] := Fin n → Kˣ

variable (b : Torus m K) (a : Torus (m+1) K)

/-- Lower multiplier after reversal. -/
def down (p : Pos m) : Kˣ := a p.j.rev / b p.i.rev

/-- Upper multiplier. -/
def up (p : Pos m) : Kˣ := a p.j / b p.i

def dilate (v : Pos m → Kˣ) (x : Half m K) : Half m K :=
  fun p => v p * x p

def sample : HalfProd m K :=
  (dilate (down b a) tip, dilate (up b a)⁻¹ tip)

section

omit [LocalFld K] [IsArch K]

lemma sample_fst (l : Fin m) :
    (sample b a).1 (Pos.step l.rev) = ((a l.castSucc / b l : Kˣ) : K) := by
  simp only [sample, dilate, down, Pos.step_i, Pos.step_j, Fin.rev_succ, Fin.rev_rev,
    tip_step, mul_one]

lemma sample_snd (l : Fin m) :
    (sample b a).2 (Pos.step l) = ((b l / a l.succ : Kˣ) : K) := by
  simp only [sample, dilate, Pi.inv_apply, up, Pos.step_i, Pos.step_j,
    tip_step, mul_one, inv_div]

lemma dot_dilate_inv (v : Pos m → Kˣ) (x y) :
    dilate v x ⬝ᵥ dilate v⁻¹ y = x ⬝ᵥ y :=
  Finset.sum_congr rfl (fun p _ => by
    simp only [dilate, mul_mul_mul_comm _ (x p), Pi.inv_apply, Units.mul_inv, one_mul])

end

lemma halves_shift_diag (X : Mat m K) :
    halves (shift (diag b) (diag a) X) =
      (dilate (down b a) (halves X).1, dilate (up b a) (halves X).2) := by
  have he (i j) : (shift (diag b) (diag a) X) i j = ((a j / b i : Kˣ) : K) * X i j := by
    change (((diag b)⁻¹).val * X * (diag a).val) i j = _
    rw [← map_inv, val_diag, val_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Pi.inv_apply, div_eq_mul_inv, Units.val_mul]
    ring
  ext <;> exact he _ _

def jac (v : Pos m → Kˣ) : ℝ :=
  ∏ p, uvol ((v p)⁻¹)

section

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
lemma integral_dilate (ψ : AddCharacter K) (f : Half m K → ℂ)
    (v : Pos m → Kˣ) :
    ∫ y, f (dilate v y) ∂(halfMeasure m ψ) =
      jac v * ∫ y, f y ∂(halfMeasure m ψ) := by
  have j : HasJacobian (halfMeasure m ψ) (halfMeasure m ψ) (dilate v) (∏ p, uvol (v p)) :=
    HasJacobian.pi (fun p => jacobian_local ψ.haar (v p))
  rw [j.integral, Complex.real_smul, jac]
  simp

variable [VecFourier] {ψ : AddCharacter K}

lemma halfFT_pull_diag (hψ : ψ ≠ 1) (Φ : Test m K) :
    halfFT ψ (pull (diag b) (diag a) Φ) (tip,tip) =
      jac (up b a) * halfFT ψ Φ (sample b a) := by
  rw [halfFT_apply hψ, sample, halfFT_apply hψ, ← integral_dilate]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he :
      shift (diag b) (diag a) (halves.symm (tip,y)) =
        halves.symm (dilate (down b a) tip, dilate (up b a) y) := by
    apply halves.injective
    simp [halves_shift_diag]
  dsimp only
  rw [dot_dilate_inv, ← he]
  rfl

lemma A_diag (hψ : ψ ≠ 1) (Φ : Test m K) (ℓ : MGL m K) (k : MGL (m+1) K) :
    A ψ Φ (diag b * ℓ) (diag a * k) =
      ratio m ψ * jac (up b a) * halfFT ψ⁻¹ (pull ℓ k Φ) (sample b a) := by
  rw [A_eq hψ, pull_mul, halfFT_pull_diag _ _ (inv_ne_one.mpr hψ), ← mul_assoc]

end

def sampleSize : ℝ :=
  (1 + ‖sample b a‖) ^ absDegree K

omit [IsArch K]

omit [LocalFld K] in
lemma one_le_sampleSize : 1 ≤ sampleSize b a :=
  one_le_pow₀ (by simp)

lemma sample_fst_bound (l : Fin m) : uvol (a l.castSucc / b l) ≤ sampleSize b a := by
  rw [uvol_eq_modulus, coe_modulus, ← sample_fst]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm _ _).trans ((le_max_left _ _).trans (show ‖sample b a‖ ≤ _ by simp))) _

lemma sample_snd_bound (l : Fin m) : uvol (b l / a l.succ) ≤ sampleSize b a := by
  rw [uvol_eq_modulus, coe_modulus, ← sample_snd]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm _ _).trans ((le_max_right _ _).trans (show ‖sample b a‖ ≤ _ by simp))) _

lemma ratios_le_sample : ratios a ≤ sampleSize b a ^ 2 := by
  refine (ratios_le_iff ..).mpr ⟨one_le_pow₀ (one_le_sampleSize ..), ?_⟩
  suffices h : ∀ l : Fin m, uvol (a l.castSucc / a l.succ) ≤ sampleSize b a ^ 2 by
    intro i j hij
    let l : Fin m := ⟨i, by omega⟩
    rw [show j = l.succ from Fin.ext hij.symm]
    exact h l
  intro l
  rw [← div_mul_div_cancel _ (b l), map_mul, sq]
  exact mul_le_mul (sample_fst_bound ..) (sample_snd_bound ..)
    (uvol_pos _).le (zero_le_one.trans (one_le_sampleSize ..))

lemma inv_uvol_le (i) : uvol (a i)⁻¹ ≤ diagWeight a := by
  simpa [diagWeight_inv] using uvol_le_diagWeight a⁻¹ i

lemma weight_le_sample :
    diagWeight b ≤ (sampleSize b a * diagWeight a) ^ m := by
  have h (i) : max (uvol (b i)) (uvol (b i))⁻¹ ≤ sampleSize b a * diagWeight a := by
    refine max_le ?_ ?_
    · rw [← div_mul_cancel (b i) (a i.succ), map_mul]
      exact mul_le_mul (sample_snd_bound ..) (uvol_le_diagWeight ..)
        (uvol_pos _).le (zero_le_one.trans (one_le_sampleSize ..))
    · rw [← map_inv, show (b i)⁻¹ = a i.castSucc / b i * (a i.castSucc)⁻¹ by
        rw [div_eq_mul_inv, mul_right_comm (a i.castSucc), mul_inv_cancel, one_mul],
        map_mul]
      exact mul_le_mul (sample_fst_bound ..) (inv_uvol_le ..)
        (uvol_pos _).le (zero_le_one.trans (one_le_sampleSize ..))
  rw [diagWeight]
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => (uvol_pos _).le.trans (le_max_left ..)) (fun i _ => h i))

lemma jac_pos (v : Pos m → Kˣ) : 0 < jac v :=
  Finset.prod_pos (fun _ _ => uvol_pos _)

lemma jac_le :
    jac (up b a) ≤ (diagWeight b * diagWeight a) ^ Fintype.card (Pos m) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (uvol_pos _).le) (fun p _ => ?_)
  rw [up, inv_div, div_eq_mul_inv, map_mul]
  exact mul_le_mul (uvol_le_diagWeight ..) (inv_uvol_le ..) (uvol_pos _).le (diagWeight_pos _).le

/-- Key bookkeeping: the a growth exponent is uniform in the ratio decay order. -/
lemma sample_decay (K : Type) [NontriviallyNormedField K] [LocalFld K] (m M : ℕ) :
    ∃ d : ℕ, ∀ J : ℕ, ∃ N : ℕ, ∀ (b : Torus m K) (a : Torus (m+1) K),
      jac (up b a) * diagWeight b ^ M * ratios a ^ J ≤
        diagWeight a ^ d * (1 + ‖sample b a‖) ^ N := by
  let r := Fintype.card (Pos m)
  refine ⟨r + m * (r + M), fun J => ⟨absDegree K * (m * (r + M) + 2 * J), fun b a => ?_⟩⟩
  have hb := diagWeight_pos b
  have ha := diagWeight_pos a
  have hr := ratios_pos a
  calc
    _ ≤ (diagWeight b * diagWeight a) ^ r * diagWeight b ^ M * (sampleSize b a ^ 2)^J := by
        gcongr
        · exact jac_le ..
        · exact ratios_le_sample ..

    _ = diagWeight a ^ r * diagWeight b ^ (r+M) * (sampleSize b a ^ 2)^J := by ring
    _ ≤ diagWeight a ^ r * ((sampleSize b a * diagWeight a)^m)^(r+M) *
        (sampleSize b a ^ 2)^J := by
        gcongr
        exact weight_le_sample ..
    _ = _ := by unfold sampleSize; ring

end

section

/-!
## Rapid decay estimate for the rectangular kernel
-/

open Set

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public lemma compact_seminorm_bound {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (p : S → Seminorm ℝ 𝓢(E, F))
    (hc : Continuous (fun z : 𝓢(E, F) × S => p z.2 z.1)) :
    ∃ N, ∃ C : ℝ, 0 < C ∧ ∀ s f, p s f ≤ C * schwartzBound N f := by
  have hb : BddAbove (range p) :=
    Seminorm.bddAbove_range_iff.mpr fun f =>
      (isCompact_range (show Continuous (fun s => p s f) from
        hc.comp (continuous_const.prodMk continuous_id))).bddAbove
  have h : Continuous (fun f => (⨆ s, p s) f) := by
    simp_rw [Seminorm.iSup_apply hb]
    simpa [iSup] using (isCompact_univ.continuous_sSup (f := fun f s => p s f) hc)
  obtain ⟨N,C,hC,h⟩ := continuous_seminorm_le_schwartzBound _ h
  exact ⟨N,C,hC,fun s f => (le_ciSup hb s f).trans (h f)⟩

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ}

lemma compact_bound (m : ℕ) (ψ : AddCharacter K) (L : ℕ) :
    ∃ N, ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : maxK m K) (k : maxK (m+1) K) (Φ : Test m K) z,
      (1 + ‖z‖)^L * ‖halfFT ψ (pull ℓ.1 k.1 Φ) z‖ ≤ C * schwartzBound N Φ := by
  let p (s : maxK m K × maxK (m+1) K) : Seminorm ℝ (Test m K) :=
    (schwartzBound L).comp
      (((halfFT ψ).comp (pull s.1.1 s.2.1)).restrictScalars ℝ).toLinearMap
  obtain ⟨N,C,hC,h⟩ := compact_seminorm_bound p (by
    change Continuous (fun z : Test m K × maxK m K × maxK (m+1) K =>
      schwartzBound L (halfFT ψ (pull z.2.1.1 z.2.2.1 z.1)))
    fun_prop)
  refine ⟨N,2^L*C,by positivity,fun ℓ k Φ z => ?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h (ℓ,k) Φ) (by positivity))
  have he := one_add_le_schwartzBound (le_refl L) (Nat.zero_le _) (halfFT ψ (pull ℓ.1 k.1 Φ)) z
  simp only [norm_iteratedFDeriv_zero] at he
  exact he

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
lemma weight_cost (h : MGL m K) :
    1 ≤ H h ^ (m+m+1) * iwasawaWeight 1 h := by
  obtain ⟨v,b,ℓ,rfl⟩ := iwasawa h
  rw [H_eq, iwasawaWeight_apply, Real.rpow_neg_one, pow_succ, mul_mul_mul_comm,
    mul_inv_cancel₀ (diagWeight_pos _).ne', mul_one]
  apply (inv_le_iff_one_le_mul₀ (borelDelta_pos b)).mp
  simpa [diagWeight_inv] using borelDelta_le b⁻¹

variable [VecFourier]

/-- The kernel decays rapidly in the smaller-rank argument and in simple ratios,
with losses in the larger-rank height independent of the ratio order. -/
lemma rapid (m : ℕ) {ψ : AddCharacter K} (hψ : ψ ≠ 1) (M : ℕ) :
    ∃ d : ℕ, ∀ J : ℕ, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (Φ : Test m K) h (u : unip (m+1) K) a (k : maxK (m+1) K),
      ‖A ψ Φ h (u.val * diag a * k.val)‖ * H h ^ M * ratios a ^ J ≤
        C * schwartzBound N Φ * diagWeight a ^ d * iwasawaWeight 1 h := by
  obtain ⟨d,hd⟩ := sample_decay K m (M+(m+m+1))
  refine ⟨d, fun J => ?_⟩
  obtain ⟨L,hL⟩ := hd J
  obtain ⟨N,C,hC,hF⟩ := compact_bound m ψ⁻¹ L
  let r : ℝ := ratio m ψ
  have hr : 0 ≤ r := (ratio m ψ).coe_nonneg

  refine ⟨N,r*C,mul_nonneg hr hC.le, fun Φ h u a k => ?_⟩
  have hh := H_pos h
  have ha := diagWeight_pos a
  have hrat := ratios_pos a
  apply le_trans (le_mul_of_one_le_right (by positivity) (weight_cost h))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (iwasawaWeight_pos _ h).le
  rw [mul_assoc u.val, (whit_A ψ Φ h).norm, mul_right_comm _ (ratios a ^ J),
    mul_assoc _ (H h ^ M), ← pow_add]
  obtain ⟨v,b,ℓ,rfl⟩ := iwasawa h
  rw [H_eq, mul_assoc v.val, A_unip, norm_mul, AddCharacter.norm_whit, one_mul,
    A_diag b a hψ, norm_mul, norm_mul, Complex.norm_real (jac _), Real.norm_of_nonneg (jac_pos _).le]
  let t := ‖halfFT ψ⁻¹ (pull ℓ.val k.val Φ) (sample b a)‖
  rw [show ‖(ratio m ψ : ℂ)‖ = r by simp [r]]
  calc
    _ = r * t * (jac (up b a) * diagWeight b ^ (M+(m+m+1)) * ratios a ^ J) := by
      change (r * _ * t) * _ * _ = _
      ring
    _ ≤ r * t * (diagWeight a ^ d * (1 + ‖sample b a‖)^L) :=
      mul_le_mul_of_nonneg_left (hL b a) (mul_nonneg hr (norm_nonneg _))
    _ = r * ((1 + ‖sample b a‖)^L * t) * diagWeight a ^ d := by ring
    _ ≤ _ := by
      rw [mul_assoc r C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF ℓ k Φ _) hr)
        (pow_nonneg ha.le _)

end

section

/-!
## Convergence and bounds for the rectangular lift
-/

variable [VecFourier] [IwasawaWeightIntegrable]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] (m : ℕ)
  {ψ : AddCharacter K} (hψ : ψ ≠ 1)

include hψ

lemma d_estimate (b : ℝ) (χ : LocalChar K) :
    ∃ d : ℕ, ∀ J : ℕ, ∃ N : ℕ, ∀ W, Input m ψ b W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : Test m K) (u : unip (m+1) K) a (k : maxK (m+1) K),
        Integrable (dFn ψ Φ W χ (u.val * diag a * k.val)) (unipLocalQ m K) ∧
        ‖dAbs ψ Φ W χ (u.val * diag a * k.val)‖ * ratios a ^ J ≤
          C * schwartzBound N Φ * diagWeight a ^ d := by
  obtain ⟨M,hM⟩ := twist_decay_bound m χ b
  obtain ⟨d,hd⟩ := rapid m hψ M
  obtain ⟨e,he⟩ := twist_le (m+1) χ (m/2)
  let μ := unipLocalQ m K
  let w := iwasawaWeight (K := K) (n := m) 1
  have iw : Integrable w μ := integrable_iwasawaWeight zero_lt_one
  have sw : 0 ≤ ∫ h, w h ∂μ := integral_nonneg fun h => (iwasawaWeight_pos _ h).le
  refine ⟨d+e, fun J => ?_⟩
  obtain ⟨N,B,hB,hB'⟩ := hd J
  refine ⟨N, fun W hW => ?_⟩
  obtain ⟨C,hC,hC'⟩ := hM W hW.decay
  refine ⟨B*C*(∫ h, w h ∂μ), by positivity, fun Φ u a k => ?_⟩
  let g := u.val * diag a * k.val
  let D := B*C*schwartzBound N Φ*diagWeight a^(d+e)
  have ha := diagWeight_pos a
  have hr := ratios_pos a
  have hz : ‖zeta m χ g‖ ≤ diagWeight a ^ e := (he g).trans_eq (by unfold g; rw [H_eq])
  have hh (h) : ‖dFn ψ Φ W χ g h‖ * ratios a ^ J ≤ D * w h := by
    rw [dFn_eq, norm_mul, norm_mul]
    calc
      _ ≤ diagWeight a ^ e * (C * H h ^ M * ‖A ψ Φ h g‖) * ratios a ^ J := by
        gcongr; exact hC' h
      _ = diagWeight a ^ e * C * (‖A ψ Φ h g‖ * H h ^ M * ratios a ^ J) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hB' Φ h u a k) (by positivity)).trans_eq (by
        unfold D w; ring)

  have hi : Integrable (dFn ψ Φ W χ g) μ := by
    apply (iw.const_mul D).mono'
    · exact ((measurable_dFn ψ Φ χ hW.continuous.measurable).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact .of_forall fun h => (le_mul_of_one_le_right (norm_nonneg _)
        (one_le_pow₀ (one_le_ratios a))).trans (hh h)
  refine ⟨hi, ?_⟩
  rw [dAbs, Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    ← integral_mul_const]
  apply (integral_mono (hi.norm.mul_const _) (iw.const_mul _) hh).trans_eq
  rw [integral_const_mul]
  unfold D
  ring

lemma estimates_proof : Estimates m ψ where
  integrable_aFn := integrable_aFn ψ
  continuous_A Φ := continuous_A hψ continuous_const continuous_fst continuous_snd
  integrable_dFn {b W} hW Φ χ g := by
    obtain ⟨u,a,k,rfl⟩ := iwasawa g
    obtain ⟨d,h⟩ := d_estimate m hψ b χ
    obtain ⟨N,h⟩ := h 0
    obtain ⟨C,-,h⟩ := h W hW
    exact (h Φ u a k).1
  decay_dAbs b χ := by
    obtain ⟨d,h⟩ := d_estimate m hψ b χ
    refine ⟨(d : ℝ) + (Nat.cast (m+1) : ℝ), by positivity,
      fun W hW Φ => Decay.of_crude_nat le_rfl fun J => ?_⟩
    obtain ⟨N,h⟩ := h J
    obtain ⟨C,hC,h⟩ := h W hW
    exact ⟨_, mul_nonneg hC (apply_nonneg _ _), fun u a k => (h Φ u a k).2⟩

lemma quant_proof : Quant m ψ where
  rapid_A M := by
    obtain ⟨d,h⟩ := rapid m hψ M
    obtain ⟨N,C,hC,h⟩ := h 0
    exact ⟨N,C,hC,fun Φ t => by simpa [diagWeight] using h Φ t 1 1 1⟩
  bound_dAbs b χ := by
    obtain ⟨d,h⟩ := d_estimate m hψ b χ
    obtain ⟨N,h⟩ := h 0
    refine ⟨N, fun W hW g => ?_⟩
    obtain ⟨u,a,k,rfl⟩ := iwasawa g
    obtain ⟨C,hC,h⟩ := h W hW
    refine ⟨C * diagWeight a ^ d, mul_nonneg hC (pow_nonneg (diagWeight_pos _).le _),
      fun Φ => (le_abs_self _).trans ?_⟩
    rw [mul_right_comm]
    simpa using (h Φ u a k).2

end

public theorem bounds_proof : Bounds where
  estimates := estimates_proof
  quant := quant_proof

end

end OAI.NumberTheory.Langlands.Arch.Rect
