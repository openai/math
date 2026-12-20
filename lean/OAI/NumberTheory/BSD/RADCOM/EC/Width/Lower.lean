module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-! # Lower width at deck level -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

open Filter

variable {ι κ : Type} (W V : HMat ι) (n k : ℕ)

def lower : HMat ι := ((n : ℝ)^2)⁻¹ • W

theorem lower_add : (W+V).lower n = W.lower n + V.lower n :=
  smul_add ..

theorem lower_nsmul : (k • W).lower n = k • W.lower n :=
  smul_comm ..

theorem lower_pull (B : QMat ι κ) :
    (W.pull B).lower n = (W.lower n).pull B :=
  by apply HMat.ext; simp [lower]

theorem lower_mul : W.lower (n*k) = (W.lower n).lower k := by
  simp only [lower, Nat.cast_mul, mul_pow, mul_inv_rev, mul_smul]

variable {n}

theorem sq_lower (hn : 0 < n) : n^2 • W.lower n = W := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
  exact smul_inv_smul₀ (by positivity) _

theorem lower_sq (hn : 0 < n) : (n^2 • W).lower n = W :=
  (W.lower_nsmul ..).trans (W.sq_lower hn)

variable {W} {g : Prop} {c : ι → Color}

theorem Standard.raise (h : (W.lower n).Standard g c) (hn : 0 < n) :
    W.Standard g c := by
  rw [← W.sq_lower hn]
  exact h.nsmul _

theorem Doubled.raise (h : (W.lower n).Doubled g c) (hn : 0 < n) :
    W.Doubled g c := by
  rw [← W.sq_lower hn]
  exact h.nsmul _

theorem eventually_lower_doubled (h : ∀ᶠ D in divFilter, (D^2 • W).Doubled g c)
    (hn : 0 < n) :
    ∀ᶠ D in divFilter, ((D^2 • W).lower n).Doubled g c := by
  obtain ⟨m, hm, h⟩ := eventually_divFilter.mp h
  refine eventually_divFilter.mpr ⟨n*m, Nat.mul_pos hn hm, ?_⟩
  rintro _ hp ⟨k, rfl⟩
  rw [mul_assoc] at hp ⊢
  rw [mul_pow, mul_smul, lower_sq _ hn]
  exact h _ (Nat.pos_of_mul_pos_left hp) (dvd_mul_right ..)

theorem Graded.eventually_lower (h : W.Graded Color.coeff c) (hn : 0 < n) :
    ∀ᶠ D in divFilter, ((D^2 • W).lower n).Doubled True c :=
  eventually_lower_doubled h.eventually_doubled_sq hn

end OAI.NumberTheory.BSD.RADCOM.HMat
