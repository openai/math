module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps

/-!
# Tiny-height markers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED

variable {K d : Type} [Group K] [Fintype d] {χ : Chime K d}

theorem weight_null : χ.weight 0 = 0 := by
  simpa using χ.weight_nsmul 0 0

theorem whisper_cancel {V : Type} [AddCommGroup V] [Module ℚ V] {M : ℕ}
    (h : 0 < M) (p : V) : M • whisper M p = p := by
  rw [whisper,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem whispered {M : ℕ} (many : 2 ≤ M) (p) (hp : χ.weight p = 1) :
    Paint χ.weight M (whisper M p) := by
  have pos : 0 < M := by omega
  refine ⟨many,(eq_div_iff (by positivity)).mpr ?_⟩
  rw [mul_comm,← χ.weight_nsmul,whisper_cancel pos,hp]

theorem paint_exists (spare : χ.Spare) (M : ℕ) (many : 2 ≤ M) :
    ∃ p, Paint χ.weight M p := by
  classical
  obtain ⟨i,hi⟩ := spare
  refine ⟨_,whispered many (fun j => if i = j then 1 else 0) ?_⟩
  simp [Chime.weight, Chime.wt, Chime.cross, apply_ite, ite_mul, hi]

def chord (χ : Chime K d) (p q : d → GaussRat) :=
  χ.pair (GaussRat.toComplex ∘ p) (GaussRat.toComplex ∘ q)

theorem chord_scale (n : ℕ) (p q : d → GaussRat) (z : TimeGroup K) :
    chord χ (n • p) (n • q) z = (n:ℝ)^2 * chord χ p q z := by
  have e : χ.cross (GaussRat.toComplex ∘ (n • p)) (GaussRat.toComplex ∘ (n • q)) z.2 =
      ↑((n:ℝ)^2) * χ.cross (GaussRat.toComplex ∘ p) (GaussRat.toComplex ∘ q) z.2 := by
    simp only [Chime.cross, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  unfold chord Chime.pair
  rw [e,Complex.re_ofReal_mul,← Chime.weight,← Chime.weight,
    χ.weight_nsmul,χ.weight_nsmul]
  unfold Chime.weight
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
