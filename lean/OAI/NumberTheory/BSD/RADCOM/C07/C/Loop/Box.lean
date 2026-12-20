module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs

/-!
# Box parameters for the two-crossing loop

Given box B (at low position), move backwards a minimal thickness gap and
up in band to box mid, then backwards and down to box early.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Box

variable (B : Box) (p : Nat.Primes) (d : ℝ)

def gap : ℝ := max d 0 / (logPrime p * B.nuLo)

theorem gap_nonneg : 0 ≤ B.gap p d :=
  div_nonneg (le_max_right ..) (mul_nonneg (logPrime_pos p).le B.nuLo_pos.le)

def mid : Box :=
  ⟨B.band.translate (logPrime p), B.h + B.gap p d,
    add_nonneg B.h_nonneg (B.gap_nonneg ..)⟩

def early : Box :=
  ⟨B.band, B.h + B.gap p d + B.gap p d,
    add_nonneg (add_nonneg B.h_nonneg (B.gap_nonneg ..)) (B.gap_nonneg ..)⟩

@[simp] theorem band_mid : (B.mid p d).band = B.band.translate (logPrime p) := rfl
@[simp] theorem h_mid : (B.mid p d).h = B.h + B.gap p d := rfl
@[simp] theorem band_early : (B.early p d).band = B.band := rfl
@[simp] theorem h_early : (B.early p d).h = B.h + B.gap p d + B.gap p d := rfl

theorem le_early : B ≤ B.early p d :=
  ⟨le_rfl, (le_add_of_nonneg_right (B.gap_nonneg ..)).trans
    (le_add_of_nonneg_right (B.gap_nonneg ..))⟩

theorem le_mid : B.translate (logPrime p) ≤ B.mid p d :=
  ⟨le_rfl, le_add_of_nonneg_right (B.gap_nonneg ..)⟩

theorem mid_le_early : (B.mid p d).translate (-logPrime p) ≤ B.early p d := by
  constructor
  · simp [Band.translate_translate]
  · exact le_add_of_nonneg_right (B.gap_nonneg ..)

private theorem nu_mid : B.nuLo ≤ (B.mid p d).nuLo :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (logPrime_pos p).le)

private theorem depth_gap : d ≤ logPrime p * B.nuLo * B.gap p d := by
  have h : logPrime p * B.nuLo ≠ 0 := (mul_pos (logPrime_pos p) B.nuLo_pos).ne'
  rw [gap, mul_div_cancel₀ _ h]
  exact le_max_left ..

theorem aligned_mid : Aligned p d (B.mid p d) B where
  band := ⟨1, by simp⟩
  thick := le_add_of_nonneg_right (B.gap_nonneg ..)
  depth := by
    rw [min_eq_left (nu_mid ..), h_mid, add_sub_cancel_left]
    exact depth_gap ..

theorem aligned_early : Aligned p d (B.early p d) (B.mid p d) where
  band := ⟨-1, by simp [Band.translate_translate]⟩
  thick := le_add_of_nonneg_right (B.gap_nonneg ..)
  depth := by
    rw [band_early, min_eq_right (nu_mid ..), h_early, h_mid, add_sub_cancel_left]
    exact depth_gap ..

theorem cross_mid : Cross p d (B.mid p d) B := (B.aligned_mid p d).cross
theorem cross_early : Cross p d (B.early p d) (B.mid p d) := (B.aligned_early p d).cross

variable {B p d}

theorem gap_mono {A : Box} (h : A ≤ B) {d' : ℝ} (hd : d ≤ d') : A.gap p d ≤ B.gap p d' :=
  div_le_div₀ (le_max_right ..) (max_le_max_right _ hd)
    (mul_pos (logPrime_pos _) B.nuLo_pos)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.1.1) (logPrime_pos _).le)

theorem mid_mono {A : Box} (h : A ≤ B) {d' : ℝ} (hd : d ≤ d') :
    A.mid p d ≤ B.mid p d' :=
  ⟨⟨add_le_add_left h.1.1 _, add_le_add_left h.1.2 _⟩, add_le_add h.2 (gap_mono h hd)⟩

theorem early_mono {A : Box} (h : A ≤ B) {d' : ℝ} (hd : d ≤ d') :
    A.early p d ≤ B.early p d' :=
  ⟨h.1, add_le_add (add_le_add h.2 (gap_mono h hd)) (gap_mono h hd)⟩

end OAI.NumberTheory.BSD.RADCOM.Box
