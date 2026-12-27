module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteCalculation

/-!
# Finite field calculation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {k : Type} [Field k] [Finite k]
variable (G : GS k) [G.GeomConnected] [G.IsSmooth] [G.FiniteType]

theorem exists_finiteFactor :
    ∃ P d, G.FiniteFactor P d ∧ (d = G.dim → G.IsSemiAV) := by
  exact finiteCalculation G

theorem isSemiAV_of_det (p : Nat.Primes) [NeZero (p.val : k)]
    (h : LinearMap.det (G.frob.onVp p) ^ 2 =
      (Nat.card k : ℚ_[p]) ^ (2 * G.dim)) : G.IsSemiAV := by
  obtain ⟨P,d,w,test⟩ := G.exists_finiteFactor
  rw [w.det, ← pow_mul, mul_comm d 2] at h
  have eq : Nat.card k ^ (2*d) = Nat.card k ^ (2*G.dim) := by exact_mod_cast h
  exact test (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (pow_right_strictMono₀ Finite.one_lt_card |>.injective eq))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
