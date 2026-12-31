module

public import OAI.NumberTheory.Langlands.Fr.Present
public import OAI.NumberTheory.Langlands.Digit.Shift
import OAI.NumberTheory.Langlands.NormCp
import OAI.NumberTheory.Langlands.WittFrobenius

/-!
Real-depth compatibility. A closed bracket acts on a finite-exponent
standard lattice within the real shift, since the action reads only
finitely many digits and each nonzero digit has a rational depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

local notation "K" => Tilt p (Cp p)

lemma mem_bracket_box {q : ℚ} (hq : 0 ≤ q) :
    boxBracket p q ∈ Witt.bracket p K q := by
  rw [boxBracket_eq, Witt.teichmuller_mem_bracket]
  change ‖(boxTilt p q).val‖ ≤ _
  rw [boxTilt_val p hq, Tilt.norm_scale]

variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {d : ℝ}

private lemma teich_smul {x : unitBall K} (hx : Deep p x (d / logP p))
    (m : M) : WittVector.teichmuller p x • inc p M m ∈ shift d (std p M) := by
  by_cases h : x.val = 0
  · rw [show x = 0 by exact Subtype.ext h, WittVector.teichmuller_zero, zero_smul]
    exact zero_mem _
  obtain ⟨q, hq⟩ := Tilt.exists_depth_rat h
  have hn : 0 ≤ q := by
    suffices 0 ≤ (q : ℝ) by exact_mod_cast this
    apply (pRad_strictAnti p).le_iff_ge.mp
    rw [← hq, pRad_zero]
    exact x.prop
  have hd : d ≤ q * logP p := by
    rw [← div_le_iff₀ (logP_pos p), ← (pRad_strictAnti p).le_iff_ge, ← hq]
    exact hx
  obtain ⟨y, hy⟩ : boxTilt p q ∣ x := by
    have e : ‖(boxTilt p q).val‖ = ‖x.val‖ := by
      rw [boxTilt_val p hn, Tilt.norm_scale, hq]
    have nb : (boxTilt p q).val ≠ 0 :=
      norm_pos_iff.mp (e.symm ▸ norm_pos_iff.mpr h)
    have hu : x.val / (boxTilt p q).val ∈ unitBall K := by
      rw [mem_unitBall, norm_div, e, div_self (norm_ne_zero_iff.mpr h)]
    exact ⟨⟨_, hu⟩, Subtype.ext (mul_div_cancel₀ _ nb).symm⟩
  rw [hy, map_mul, ← boxBracket_eq, mul_smul, ← map_smul (inc p M),
      ← qmul_of_nonneg hn]
  exact qshift_le_shift hd (qmul_mem_qshift.mpr ⟨_, rfl⟩)

lemma bracket_shift [PPower p M] {x : A} (hx : x ∈ Witt.bracket p K (d / logP p))
    (m : M) : x • inc p M m ∈ shift d (std p M) := by
  obtain ⟨n, hn⟩ := PPower.exists_kill (p := p) (D := M)
  obtain ⟨y, hy⟩ := WittVector.dvd_sub_sum x n
  rw [sub_eq_iff_eq_add.mp hy, add_smul, mul_smul, ← map_smul (inc p M),
      ← map_smul (inc p M), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, map_zero,
      zero_add, Finset.sum_smul]
  apply sum_mem
  intro i _
  rw [mul_smul, ← map_smul (inc p M)]
  exact teich_smul (Witt.mem_bracket.mp hx i) _

variable [Fintype ι] [DecidableEq ι]

lemma cols_deep (x : Fr p ι) (a : ι → A) :
    cols x.val a ∈ deep p ι d ↔ ∀ i, a i ∈ Witt.bracket p K (d / logP p) := by
  have e : (algebraMap A R ∘ a) ∈ deep p ι d ↔ _ :=
    mem_deep.trans (forall_congr' (fun i => Witt.Frame.algebraMap_mem_ideal (a := a i)))
  rw [cols_apply, ← e]
  refine ⟨fun h => ?_, deep_mulVec _⟩
  have := deep_mulVec (x⁻¹).val h
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this

lemma shape_of_deep (g b : GL ι ℚ_[p]) [PPower p (Rel g b)] (hd : 0 ≤ d) :
    shape g b (deep p ι d) = shift d (std p _) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    have h := (cols_deep (rat g) a).mp ha
    have e : ∑ i, a i • Pi.single i (1 : A) = a := by
      simpa using (Pi.basisFun A ι).sum_repr a
    rw [← e, map_sum]
    apply sum_mem
    intro i _
    rw [map_smul, dp, LinearMap.comp_apply]
    exact bracket_shift (h i) _
  · apply shift_le_iff.mpr
    intro q hq
    have hs := (div_le_iff₀ (logP_pos p)).mpr hq
    have hpos := Rat.cast_nonneg.mp
      ((div_nonneg hd (logP_pos p).le).trans hs)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := present_surjective g b m
    rw [qmul_of_nonneg hpos, ← map_smul, ← map_smul]
    refine ⟨_, ?_, rfl⟩
    apply (cols_deep _ _).mpr
    intro i
    exact Ideal.mul_mem_right (a i) _ (Witt.bracket_anti hs (mem_bracket_box hpos))

end OAI.NumberTheory.Langlands.Fr
