module

public import OAI.Analysis.Fourier.WeightedSobolev.Affine
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Spectrum
import Mathlib.Analysis.PSeries
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Gauge

/-!
# Dyadic size estimates (Paper V)

* The sequence Lorentz sizes are finite on H² and controlled by a
  continuous subadditive cost `cost`.
* `Dyadic.envelope` controls bands using an L¹ envelope of spectral coefficients;
  we'll apply this also for the dyadic cost of waves.
* Reconstruction by absolute spectral synthesis.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter _root_.MeasureTheory

namespace ViscosityControl

open scoped FastVector FastLp FastSob FastNormed

namespace Dyadic

open Analysis.SequenceSpaces.Lorentz Spectrum
open scoped ENNReal FourierTransform

variable (χ : Dyadic) {w : Weight} {B : ℝ} {h : ℝ≥0∞}

theorem band_nonneg (f : R3 → R3) (j : ℤ) : 0 ≤ χ.band f j :=
  mul_nonneg (dyadicScale_pos _).le (Real.iSup_nonneg fun _ => norm_nonneg _)

theorem band_le (f : R3 → R3) (j : ℤ) (h : ∀ x, ‖χ.block j f x‖ ≤ dyadicScale j * B) :
    χ.band f j ≤ B := by
  change dyadicScale (-j) * _ ≤ _
  rw [dyadicScale_neg, inv_mul_le_iff₀ (dyadicScale_pos j)]
  exact ciSup_le h

section
variable (hw : 2 ≤ w.order)
include hw

theorem integrable_block (j : ℤ) (f : HartleySpace w R3) (x : R3) :
    Integrable (fun y => 𝓕⁻ χ.symbol y • ofRealVec ℂ (f (x - dyadicScale (-j) • y))) := by
  have h : Integrable (𝓕⁻ χ.symbol) := by
    have h : Integrable (⇑(𝓕⁻ χ.schwartz : SchwartzMap R3 ℂ)) :=
      (𝓕⁻ χ.schwartz).integrable
    rw [SchwartzMap.fourierInv_coe] at h
    exact h
  refine (h.norm.mul_const ‖f.toBoundedContinuous‖).mono' ?_ ?_
  · refine h.1.smul (Continuous.aestronglyMeasurable ?_)
    exact (ofRealVec ℂ).continuous.comp ((HartleySpace.continuous hw f).comp (by fun_prop))
  · filter_upwards with y
    rw [norm_smul, norm_ofRealVec]
    exact mul_le_mul_of_nonneg_left (HartleySpace.norm_apply_le hw _ _) (norm_nonneg _)

theorem block_add (j : ℤ) (f g : HartleySpace w R3) (x : R3) :
    χ.block j (f + g : HartleySpace w R3) x = χ.block j f x + χ.block j g x := by
  simp_rw [block, HartleySpace.add_apply hw, map_add, smul_add]
  exact integral_add (χ.integrable_block hw j f x) (χ.integrable_block hw j g x)

theorem block_smul (j : ℤ) (c : ℝ) (f : HartleySpace w R3) (x : R3) :
    χ.block j (c • f : HartleySpace w R3) x = c • χ.block j f x := by
  simp_rw [block, HartleySpace.smul_apply hw, map_smul, smul_comm _ c, integral_smul]

theorem block_le_sup (j : ℤ) {f : HartleySpace w R3} (h : ∀ x, ‖f x‖ ≤ B) (x : R3) :
    ‖χ.block j f x‖ ≤ kernelMass χ.schwartz * B := by
  rw [block_eq χ hw]
  exact norm_synth_cut _ _ (integrable_freq hw f) (fun y => (norm_synth_freq hw f y).trans_le (h y)) x

theorem block_le_band (j : ℤ) (f : HartleySpace w R3) (x : R3) :
    ‖χ.block j f x‖ ≤ dyadicScale j * χ.band f j := by
  change _ ≤ _ * (dyadicScale (-j) * _)
  rw [dyadicScale_neg, mul_inv_cancel_left₀ (dyadicScale_pos j).ne']
  refine le_ciSup (f := fun y => ‖χ.block j f y‖) ?_ x
  refine ⟨kernelMass χ.schwartz * ‖f.toBoundedContinuous‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact χ.block_le_sup hw j (HartleySpace.norm_apply_le hw f) y

theorem band_add (f g : HartleySpace w R3) (j : ℤ) :
    χ.band (f + g : HartleySpace w R3) j ≤ χ.band f j + χ.band g j := by
  apply χ.band_le
  intro x
  rw [χ.block_add hw, mul_add]
  exact (norm_add_le ..).trans (add_le_add (χ.block_le_band hw ..) (χ.block_le_band hw ..))

theorem band_smul (c : ℝ) (f : HartleySpace w R3) (j : ℤ) :
    χ.band (c • f : HartleySpace w R3) j = |c| * χ.band f j := by
  simp_rw [band, χ.block_smul hw, norm_smul, Real.norm_eq_abs,
    ← Real.mul_iSup_of_nonneg (abs_nonneg c)]
  exact mul_left_comm ..

theorem band_zero (j : ℤ) : χ.band (0 : HartleySpace w R3) j = 0 := by
  simpa using χ.band_smul hw 0 (0 : HartleySpace w R3) j

theorem band_sum {ι : Type*} (s : Finset ι) (f : ι → HartleySpace w R3) (j : ℤ) :
    χ.band (∑ i ∈ s, f i : HartleySpace w R3) j ≤ ∑ i ∈ s, χ.band (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ.band_zero hw]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (χ.band_add hw ..).trans (add_le_add le_rfl ih)

/-- Reconstruction. -/
theorem hasSum_block (f : HartleySpace w R3) (x : R3) :
    HasSum (fun j => χ.block j f x) (ofRealVec ℂ (f x)) := by
  simp only [block_eq χ hw, ← synth_freq hw]
  exact hasSum_synth_cut χ (integrable_freq hw f) x

theorem exists_band_pos {f : HartleySpace w R3} {x : R3} (hx : f x ≠ 0) :
    ∃ j, 0 < χ.band f j := by
  by_contra! hz
  have h j : χ.block j f x = 0 := norm_le_zero_iff.mp ((χ.block_le_band hw ..).trans
    (mul_nonpos_of_nonneg_of_nonpos (dyadicScale_pos j).le (hz j)))
  exact (norm_ne_zero_iff.mpr hx) (by rw [← norm_ofRealVec (𝕜 := ℂ),
    ← (χ.hasSum_block hw f x).tsum_eq]; simp [h])

omit hw in
open Analysis.Fourier.WeightedSobolev.HartleySpace.ComplexTheory (a b) in
private theorem freq_le (f : HartleySpace w R3) (ξ : R3) :
    ‖freq f ξ‖ ≤ ‖f.hartleyTransform ξ‖ + ‖f.hartleyTransform (-ξ)‖ := by
  rw [freq, fromHart]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, norm_ofRealVec, norm_ofRealVec]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) ?_)
    (mul_le_of_le_one_left (norm_nonneg _) ?_)
  · rw [HartleySpace.ComplexTheory.b, norm_div, Complex.norm_ofNat, div_le_one two_pos]
    exact (norm_sub_le ..).trans (by norm_num)
  · rw [HartleySpace.ComplexTheory.a, norm_div, Complex.norm_ofNat, div_le_one two_pos]
    exact (norm_add_le ..).trans (by norm_num)

end

open scoped Real

/-- Dyadic estimate in terms of an L¹ frequency envelope. -/
theorem envelope :
    ∃ K ≥ 1, ∃ C > 0, ∀ {w : Weight}, 2 ≤ w.order →
      ∀ (f : HartleySpace w R3) (s : Finset ℤ) (M : R3 → ℝ), (∀ ξ, 0 ≤ M ξ) → Integrable M →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ᵐ ξ ∂volume, ∀ j ∈ s, HartleySpace.angularFrequency ξ ≤ K * dyadicScale j →
        ‖f.hartleyTransform ξ‖ ≤ dyadicScale j * (D * M ξ)) →
      ∑ j ∈ s, χ.band f j ≤ C * (D * ∫ ξ, M ξ) := by
  obtain ⟨_, _, b, _, h⟩ := χ.annulus
  obtain ⟨C, hc, hs⟩ := χ.sum_bound
  let K := max 1 (2 * π * b)
  refine ⟨K, le_max_left .., 2 * C, by positivity, ?_⟩
  intro w hw f s M hm hi D hd he
  let p j ξ := (dyadicScale j)⁻¹ * ‖cut χ.schwartz (dyadicScale (-j)) (freq f) ξ‖
  have hp j (_ : j ∈ s) : Integrable (p j) :=
    (integrable_cut _ _ (integrable_freq hw f)).norm.const_mul _
  calc
    _ ≤ ∫ ξ, ∑ j ∈ s, p j ξ := by
      rw [integral_finsetSum _ hp]
      refine Finset.sum_le_sum fun j _ => χ.band_le _ _ (fun x => ?_)
      unfold p
      rw [block_eq χ hw, integral_const_mul, mul_inv_cancel_left₀ (dyadicScale_pos j).ne']
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_smul, norm_phase, one_mul, le_rfl]
    _ ≤ ∫ ξ, C * (D * (M ξ + M (-ξ))) := by
      refine integral_mono_ae (integrable_finsetSum _ hp)
        (((hi.add hi.comp_neg).const_mul _).const_mul _) ?_
      filter_upwards [he, volume.measurePreserving_neg.quasiMeasurePreserving.ae he] with ξ h₁ h₂
      rw [HartleySpace.angularFrequency_neg] at h₂
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs ξ s)
        (mul_nonneg hd (add_nonneg (hm _) (hm _))))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      change _ * ‖χ.sym j ξ • freq f ξ‖ ≤ _
      rw [norm_smul, mul_left_comm]
      by_cases hz : χ.sym j ξ = 0
      · simp [hz]
      have hr : HartleySpace.angularFrequency ξ ≤ K * dyadicScale j := by
        refine (mul_le_mul_of_nonneg_left (h j ξ hz).2 (by positivity)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (dyadicScale_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [inv_mul_le_iff₀ (dyadicScale_pos j), mul_add, mul_add]
      exact (freq_le ..).trans (add_le_add (h₁ j hj hr) (h₂ j hj hr))
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_add hi hi.comp_neg,
        integral_neg_eq_self]
      ring

theorem l1_bound :
    ∃ C > 0, ∀ {w : Weight}, 2 ≤ w.order → ∀ (f : HartleySpace w R3) (s : Finset ℤ),
      ∑ j ∈ s, χ.band f j ≤ C * ‖f‖ := by
  obtain ⟨K, hk, C, hc, h⟩ := χ.envelope
  obtain ⟨B, hb, he⟩ := Pulse.H_envelope
  refine ⟨C * K * B, by positivity, fun {w} hw f s => ?_⟩
  obtain ⟨M, hm, hi, hl, he⟩ := he hw f
  refine (h hw f s M hm hi (zero_le_one.trans hk) ?_).trans ?_
  · filter_upwards [he] with ξ he j _ hr
    exact he.trans ((mul_le_mul_of_nonneg_right hr (hm _)).trans_eq (by ring))
  · rw [mul_assoc, mul_assoc]
    gcongr

def bound := χ.l1_bound.choose

theorem bound_pos : 0 < χ.bound := χ.l1_bound.choose_spec.1

section
variable (hw : 2 ≤ w.order)
include hw

/-- Paper V `eq:betaH`: ℓ¹ estimate for the bands. -/
theorem band_sum_le (f : HartleySpace w R3) (s : Finset ℤ) :
    ∑ j ∈ s, χ.band f j ≤ χ.bound * ‖f‖ := χ.l1_bound.choose_spec.2 hw f s

theorem strong (f : HartleySpace w R3) :
    HasStrongBound (χ.band f) (χ.bound * ‖f‖) := by
  have hb := mul_nonneg χ.bound_pos.le (norm_nonneg f)
  refine ⟨χ.band_nonneg f, hb, fun s => ?_⟩
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (χ.band_sum_le hw f s) hb)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by simpa using χ.band_sum_le hw f {j}) (χ.band_nonneg ..)

omit hw in
private theorem continuous_cost_like {E : Type*} [NormedAddCommGroup E] (p : E → ℝ)
    (ha : ∀ x y, p (x + y) ≤ p x + p y) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, p x ≤ C * ‖x‖) : Continuous p := by
  have h x y : p x - p y ≤ C * dist x y := by
    rw [dist_eq_norm]
    refine le_trans ?_ (hb _)
    rw [sub_le_iff_le_add]
    simpa using ha (x - y) y
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h x y, dist_comm y x ▸ h y x⟩

theorem continuous_band (j : ℤ) : Continuous (fun f : HartleySpace w R3 => χ.band f j) :=
  continuous_cost_like _ (fun f g => χ.band_add hw f g j) χ.bound_pos.le
    (fun f => (χ.strong hw f).bound j)

theorem cost_bound (hh : 2 ≤ h) (f : HartleySpace w R3) :
    χ.cost h f ≤ 2 * χ.bound * ‖f‖ := by
  rw [mul_assoc]
  exact (χ.strong hw f).cesaroMean_size_le hh

theorem cost_subadd (hh : 2 ≤ h) (f g : HartleySpace w R3) :
    χ.cost h (f + g : HartleySpace w R3) ≤ χ.cost h f + χ.cost h g :=
  (χ.strong hw (f + g)).cesaroMean_size_add (χ.strong hw f) (χ.strong hw g) hh (χ.band_add hw f g)

/-- Agreement with Paper V's rank-weighted sum, including summability. -/
theorem hasSum_besovLorentzQuasinorm (hh : 2 ≤ h) (ht : h ≠ ∞) (f : HartleySpace w R3) :
    HasSum (fun n : ℕ =>
      (√((n : ℝ) + 1) * decreasingRearrangement (χ.band f) n) ^ h.toReal / ((n : ℝ) + 1))
      (χ.besovLorentzQuasinorm h f ^ h.toReal) := by
  have hs := χ.strong hw f
  have hp := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (by norm_num) hh)) ht
  rw [besovLorentzQuasinorm, size, ite_eq_right ht,
    Real.rpow_inv_rpow (tsum_nonneg fun _ => by positivity) hp.ne']
  have e n := norm_weighted_rpow hp.ne' (hs.good.rank_nonneg n)
  simp_rw [← e]
  exact ((hs.mem_rank hh).summable hp).hasSum

theorem isLUB_besovLorentzQuasinorm (f : HartleySpace w R3) :
    IsLUB (Set.range (fun n : ℕ => √((n : ℝ) + 1) * decreasingRearrangement (χ.band f) n))
      (χ.besovLorentzQuasinorm ∞ f) := by
  have hs := χ.strong hw f
  have e n : ‖weighted ∞ (decreasingRearrangement (χ.band f)) n‖ =
    √((n : ℝ) + 1) * decreasingRearrangement (χ.band f) n := by
    rw [norm_weighted (hs.good.rank_nonneg n), weight_top]
  rw [besovLorentzQuasinorm, size, ite_eq_left rfl]
  simp_rw [← e]
  exact isLUB_ciSup (hs.mem_rank le_top).bddAbove

/-- At infinite Lorentz parameter we can read off smallness in
`Ḃ^{-1}_{∞,q}` for any fixed `q > 2`, here for finite q. -/
theorem besov {q : ℝ} (hq : 2 < q) (f : HartleySpace w R3) (s : Finset ℤ) :
    ∑ j ∈ s, χ.band f j ^ q ≤
      χ.besovLorentzQuasinorm ∞ f ^ q * ∑' n : ℕ, ((n + 1 : ℝ) ^ (q / 2))⁻¹ := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr
    (show 1 < q / 2 by linarith))
  push_cast at hs
  have hp := two_pos.trans hq
  have hb : 0 ≤ χ.besovLorentzQuasinorm ∞ f := size_nonneg ..
  have hg := (χ.strong hw f).good
  refine (hg.sum_le_rank (φ := (· ^ q)) (Real.zero_rpow hp.ne')
    (fun _ hx _ _ h => Real.rpow_le_rpow hx h hp.le) s le_rfl).trans ?_
  rw [← tsum_mul_left]
  refine le_trans ?_ ((hs.mul_left _).sum_le_tsum (Finset.range s.card)
    (fun _ _ => by positivity))
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), div_eq_inv_mul, ← one_div,
    Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.mul_rpow (Real.sqrt_nonneg _) (hg.rank_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) (hg.rank_nonneg _))
    ((χ.isLUB_besovLorentzQuasinorm hw f).1 (Set.mem_range_self n)) hp.le

/-- Also for `q = ∞`. -/
theorem besov_top (f : HartleySpace w R3) (j : ℤ) : χ.band f j ≤ χ.besovLorentzQuasinorm ∞ f := by
  refine le_trans ?_ ((χ.isLUB_besovLorentzQuasinorm hw f).1 (Set.mem_range_self 0))
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, one_mul]
  exact (χ.strong hw f).good.le_rank (.inr ⟨χ.band_nonneg .., {j}, by simp, by simp⟩)

theorem besovLorentzQuasinorm_two (f : HartleySpace w R3) :
    χ.besovLorentzQuasinorm 2 f = √(∑' j, χ.band f j ^ 2) :=
  (χ.strong hw f).size_two

theorem hasStrongBound_besovLorentzQuasinorm (f : HartleySpace w R3) :
    HasStrongBound (χ.band f) (χ.besovLorentzQuasinorm 2 f) :=
  (χ.strong hw f).at_size_two

theorem besovLorentzQuasinorm_le_cost (hh : 2 ≤ h) (f : HartleySpace w R3) :
    χ.besovLorentzQuasinorm h f ≤ χ.cost h f :=
  (χ.strong hw f).rank_size_le hh

theorem besovLorentzQuasinorm_bound (hh : 2 ≤ h) (f : HartleySpace w R3) :
    χ.besovLorentzQuasinorm h f ≤ 2 * χ.bound * ‖f‖ :=
  (χ.besovLorentzQuasinorm_le_cost hw hh f).trans (χ.cost_bound hw hh f)

theorem besovLorentzQuasinorm_two_smul (c : ℝ) (f : HartleySpace w R3) :
    χ.besovLorentzQuasinorm 2 (c • f : HartleySpace w R3) = |c| * χ.besovLorentzQuasinorm 2 f := by
  simp_rw [χ.besovLorentzQuasinorm_two hw, χ.band_smul hw, mul_pow, tsum_mul_left,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

theorem cost_zero (hh : 2 ≤ h) : χ.cost h (0 : HartleySpace w R3) = 0 := by
  refine le_antisymm ?_ (size_nonneg ..)
  simpa using χ.cost_bound hw hh 0

theorem continuous_cost (hh : 2 ≤ h) : Continuous (fun f : HartleySpace w R3 => χ.cost h f) :=
  continuous_cost_like _ (χ.cost_subadd hw hh)
    (mul_nonneg (by norm_num) χ.bound_pos.le) (χ.cost_bound hw hh)

end
end Dyadic

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
