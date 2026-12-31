module

public import OAI.NumberTheory.Langlands.Arch.Decay
public import OAI.NumberTheory.Langlands.RS.Integral
import OAI.NumberTheory.Langlands.MGL.Diagram
import OAI.NumberTheory.Langlands.MaxKBlocks

/-!
# Basic decay lemmas

Elementary stability properties. Comparison with crude bounds where we
omit the square-root modulus, paying n in the exponent.
-/

public section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] {b : ℝ}

namespace Decay

section Norm

variable {E F : Type*} [Norm E] [Norm F] {f : MGL n K → E}

lemma of_le (hf : Decay b f) {g : MGL n K → F} (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    Decay b g := by
  intro c hc J
  obtain ⟨C,hC,hf⟩ := hf c hc J
  exact ⟨C,hC,fun u a k => (mul_le_mul_of_nonneg_right (h _) (pow_nonneg
    (ratios_pos a).le J)).trans (hf u a k)⟩

lemma mono (hf : Decay b f) {b' : ℝ} (h : b ≤ b') : Decay b' f :=
  fun c hc => hf c (h.trans_lt hc)


lemma right (hf : Decay b f) (k : maxK n K) : Decay b (fun x => f (x * k.val)) := by
  intro c hc J
  obtain ⟨C,hC,hf⟩ := hf c hc J
  refine ⟨C,hC,fun u a k' => ?_⟩
  dsimp only
  rw [mul_assoc]
  exact hf u a (k' * k)

private lemma diagram' (hf : Decay b f) : Decay b (fun x => f (diagram x)) := by
  intro c hc J
  obtain ⟨C,hC,hf⟩ := hf c hc J
  refine ⟨C,hC,fun u a k => ?_⟩
  let v : unip n K := ⟨diagram u.val, (diagram_mem_unip _).mpr u.2⟩
  let ℓ : maxK n K := ⟨diagram k.val, (maxK n K).mul_mem
    ((maxK n K).mul_mem long_mem_maxK (contragredient_mem_maxK k.2)) long_mem_maxK⟩
  have h := hf v (fun i => (a i.rev)⁻¹) ℓ
  rw [ratios_rev_inv, show (fun i : Fin n => (a i.rev)⁻¹) = (fun i => a i.rev)⁻¹ by rfl,
    map_inv borelDelta, borelDelta_rev, inv_inv, diagWeight_inv, diagWeight_rev] at h
  dsimp only
  rw [map_mul, map_mul, diagram_diag]
  exact h

lemma crude (hf : Decay b f) {d : ℝ} (hd : b+n < d) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K),
      ‖f (u.val * diag a * k.val)‖ * ratios a ^ J ≤ C * diagWeight a ^ d := by
  obtain ⟨C,hC,hf⟩ := hf (d-n) (by linarith) J
  refine ⟨C,hC,fun u a k => (hf u a k).trans ?_⟩
  have he : diagWeight a ^ n * diagWeight a ^ (d-n) = diagWeight a ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (diagWeight_pos a)]
    congr 1
    ring
  conv_rhs => rw [← he, ← mul_assoc]
  have := diagWeight_pos a
  gcongr
  exact sqrt_borelDelta_le a

lemma crude_nat (hf : Decay b f) {d : ℕ} (hd : b+n < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin n → Kˣ) (k : maxK n K),
      ‖f (diag a * k.val)‖ ≤ C * diagWeight a ^ d := by
  obtain ⟨C,hC,h⟩ := hf.crude hd 0
  exact ⟨C,hC,fun a k => by simpa using h 1 a k⟩

lemma of_crude (h : ∀ d : ℝ, b < d+n → ∀ J : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K),
      ‖f (u.val * diag a * k.val)‖ * ratios a ^ J ≤ C * diagWeight a ^ d) :
    Decay b f := by
  intro c hc J
  obtain ⟨C,hC,h⟩ := h (c-n) (by linarith) J
  refine ⟨C,hC,fun u a k => (h u a k).trans ?_⟩
  have := diagWeight_pos a
  rw [Real.rpow_sub this, Real.rpow_natCast, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc
    _ ≤ C * diagWeight a ^ c * (Real.sqrt (borelDelta a) * diagWeight a ^ n) :=
      le_mul_of_one_le_right (by positivity) (one_le_sqrt_mul _)
    _ = _ := by ring

lemma of_crude_nat {d : ℕ} (hd : (d : ℝ)+n ≤ b)
    (h : ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K)
      (a : Fin n → Kˣ) (k : maxK n K),
      ‖f (u.val * diag a * k.val)‖ * ratios a ^ J ≤ C * diagWeight a ^ d) :
    Decay b f := by
  refine of_crude fun r hr J => ?_
  obtain ⟨C,hC,h⟩ := h J
  refine ⟨C,hC,fun u a k => (h u a k).trans ?_⟩
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_diagWeight _) (by linarith)) hC

end Norm

lemma tilde {W : MGL n K → ℂ} (h : Decay b W) : Decay b (RS.tilde W) := by
  unfold RS.tilde
  simp only [long_mul_contragredient]
  exact (h.right ⟨_,long_mem_maxK⟩).diagram'

variable {E : Type*} [SeminormedAddCommGroup E] {f g : MGL n K → E}

lemma zero : Decay b (0 : MGL n K → E) := by
  intro _ _ _
  exact ⟨0, le_rfl, fun _ _ _ => by simp⟩

lemma add (hf : Decay b f) (hg : Decay b g) : Decay b (f + g) := by
  intro c hc J
  obtain ⟨C,hC,hf⟩ := hf c hc J
  obtain ⟨D,hD,hg⟩ := hg c hc J
  refine ⟨C+D, add_nonneg hC hD, fun u a k => ?_⟩
  rw [Pi.add_apply, add_mul, add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le ..)
    (pow_nonneg (ratios_pos _).le _)) ?_
  rw [add_mul]
  exact add_le_add (hf u a k) (hg u a k)

lemma smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (hf : Decay b f) (z : 𝕜) : Decay b (z • f) := by
  intro c hc J
  obtain ⟨C,hC,hf⟩ := hf c hc J
  refine ⟨‖z‖*C, mul_nonneg (norm_nonneg _) hC, fun u a k => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  simp only [mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (hf u a k) (norm_nonneg _)

end Decay
end OAI.NumberTheory.Langlands.Arch
