module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Fold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import OAI.NumberTheory.Langlands.Digit.Catalyst
public import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Witt.FrameZPow
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Diagonal screen membership via theta
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands
open LatticeModifications Period Digit Fr Sheet Matrix Real

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "φ" => algebraMap A R

local notation "Θ" => Ainf.theta p (Cp p)
local notation "K" => Tilt p (Cp p)
open _root_.OAI.NumberTheory.Langlands.Witt

private lemma generator : Ainf.Generator (beta p 0) := by
  rw [beta, show bead p 0 = Tilt.pFlat p by ext; simp [bead, Tilt.scale_one]]
  apply Ainf.generator_of_norm
  · rw [map_sub, map_natCast, Ainf.theta_teichmuller, sub_eq_zero]
    exact Subtype.ext (by rw [Subring.coe_natCast]; exact (Tilt.sharp_pFlat _).symm)
  · change ‖WittVector.constantCoeff ((p:A) - _)‖ = _
    rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, norm_neg]
    change ‖(WittVector.teichmuller p (Tilt.pFlat p)).coeff 0‖ = _
    rw [WittVector.teichmuller_coeff_zero, Tilt.norm_pFlat]

private lemma theta_bound {d : ℝ} {x : A} (hx : x ∈ bracket p K d) :
    ‖Θ x‖ ≤ pRad p d := by
  by_contra! lt
  obtain ⟨t, ht⟩ := exists_pRad_eq p ((pRad_pos p d).trans lt)
  have h0 : 0 ≤ t := by
    rw [← pRad_le_pRad (p := p), ht, pRad_zero]
    exact (Θ x).property
  obtain ⟨q, tq, qd⟩ := exists_rat_btwn (pRad_lt_pRad.mp (lt.trans_eq ht.symm))
  let z := boxTilt p q
  have e : Depth p z q := by
    change ‖z.val‖ = _
    rw [boxTilt_val p (by exact_mod_cast (h0.trans tq.le)), Tilt.norm_scale]
  obtain ⟨a, rfl⟩ := (mem_bracket_iff_dvd_of_scaled z e (by
    have hn : z.val ≠ 0 := norm_pos_iff.mp ((pRad_pos ..).trans_le e.ge)
    refine ⟨_, mul_inv_cancel₀ hn, ?_⟩
    rw [Depth, norm_inv, pRad_neg]; exact congrArg Inv.inv e
    ) x).mp (bracket_anti qd.le hx)
  refine ((pRad_lt_pRad (p := p)).mpr tq).not_ge ?_
  rw [ht, map_mul, Ainf.theta_teichmuller]

  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (show ‖Θ a‖ ≤ 1 from
    (Θ a).property)).trans (le_of_eq ((Tilt.norm_sharp z.val).trans e)))

private lemma zero_depth (d : ℝ) (x : A) :
    algebraMap A (DepthRing p d) x = 0 ↔
      ∃ y, x - beta p 0 * y ∈ bracket p K (d / logP p) := by
  rw [depthRing_algebraMap, depthMk_eq_zero,
      show exp (-d) = pRad p (d / logP p) by
        rw [← exp_log (pRad_pos ..), log_pRad, neg_mul, div_mul_cancel₀ _ (logP_pos p).ne']]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Tilt.surjective_sharp (p := p) (Θ x).val
    let w : unitBall K := ⟨z, by rw [mem_unitBall, ← Tilt.norm_sharp, hz]; exact (Θ x).property⟩
    obtain ⟨y, hy⟩ := (generator.theta_eq_zero (x - WittVector.teichmuller p w)).mp (by
      rw [map_sub, Ainf.theta_teichmuller, sub_eq_zero]
      exact Subtype.ext hz.symm)
    refine ⟨y, ?_⟩
    rw [← hy, sub_sub_cancel, teichmuller_mem_bracket]
    change ‖z‖ ≤ _
    rw [← Tilt.norm_sharp, hz]; exact h
  · rintro ⟨y,hy⟩
    simpa [generator.1] using theta_bound hy

-- See also Pulse.Separate (beta_eq, phi_beta).
private lemma bead_step (n : ℤ) : boxPhi p n (beta p 0) = beta p n := by
  have e (i : ℤ) : beta p i = p - boxBracket p ((p : ℚ)^i) := by
    rw [beta, boxBracket_eq,
      show boxTilt p ((p : ℚ)^i) = bead p i from Subtype.ext (boxTilt_val p (by positivity))]
  rw [e, e, map_sub, map_natCast, boxPhi_boxBracket, zpow_zero, mul_one]

public lemma bite_test (d : ℝ) (n : ℤ) (x : A) :
    IsInt ((p : ℝ)^n * d) ((betaU p n)⁻¹.val * φ x) ↔
      algebraMap A (DepthRing p d) (boxPhi p (-n) x) = 0 := by
  rw [zero_depth, IsInt,
    (boxPhi p n).surjective.exists]
  apply exists_congr
  intro y
  rw [← frob_zpow_mem_bracket n, ← boxPhi_eq, map_sub, map_mul,
      bead_step, boxPhi_neg, RingEquiv.apply_symm_apply,
      ← mul_div_assoc, ← Frame.algebraMap_mem_ideal,
      map_sub, map_mul]
  rw [← Ideal.unit_mul_mem_iff_mem _ (betaU p n).isUnit, mul_sub, Units.mul_inv_cancel_left]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "up" => GeneralLinearGroup.map φ

private lemma rotate (D : ℝ) (H : GL ι A) (x : ι → R) :
    (∀ i, IsInt D (((up H).val *ᵥ x) i)) ↔ ∀ i, IsInt D (x i) := by
  have f (M : GL ι A) (y : ι → R) (hy : ∀ i, IsInt D (y i)) (i) :
      IsInt D (((up M).val *ᵥ y) i) :=
    isInt_sum _ fun j _ => (isInt_algebraMap (M.val i j)).mul (hy j)
  refine ⟨fun h i => ?_, f H x⟩
  simpa only [map_inv, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mulVec] using f H⁻¹ _ h i

public lemma weft_wheel {U : Fr p ι} {g : GL ι ℚ_[p]} (H : GL ι A)
    (split : ∃ c, U * rat g = gdiag c * up H) (δ : ι → Rˣ) (D : ℝ) (x : ι → A) :
    cols (rat g).val x ∈ Fr.span D (twist U g δ) ↔
    ∀ i, IsInt D ((δ i)⁻¹.val * φ ((H.val *ᵥ x) i)) := by
  rw [mem_span, cols_apply, ← rotate D H]
  have e : up H * ((twist U g δ)⁻¹ * rat g) = gdiag δ⁻¹ * up H := by
    obtain ⟨c,h⟩ := split
    rw [twist, _root_.mul_inv_rev, _root_.mul_inv_rev U⁻¹, inv_inv, mul_assoc _ _ (rat g),
      mul_assoc _ U, h, _root_.mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_left, ← map_inv, ← map_inv, ← mul_assoc _ _ (up H),
      ← mul_assoc, ← map_mul, ← map_mul]
    rw [mul_comm δ⁻¹ c, inv_mul_cancel_left]
  apply forall_congr'
  intro i
  rw [mulVec_mulVec _ _ (rat g).val, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e,
      Units.val_mul, ← mulVec_mulVec, RingHom.map_mulVec]
  simp only [val_gdiag, mulVec_diagonal]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
