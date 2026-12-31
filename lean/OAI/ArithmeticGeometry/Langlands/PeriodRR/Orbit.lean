module

public import OAI.NumberTheory.Langlands.RingFacts
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Periodic orbits of crystalline Frobenius from roots of unity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open NumberTheory.Langlands

variable [PeriodRings] [PeriodRingFacts] (p : ℕ) [Fact p.Prime]

theorem orbit {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ → periodUnram p,
      (∀ i, BCris.phi p (BCris.unram p (a i)) = BCris.unram p (a (i+1))) ∧
      a n = a 0 ∧ Function.Injective (fun i : Fin n => a i.val) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hs : StrictMono (fun i : ℕ => p ^ i) := pow_right_strictMono₀ hp
  have hpos (i : ℕ) : 0 < p ^ i := pow_pos (by omega) _
  let m := p ^ n - 1
  have hm : 0 < m := Nat.sub_pos_of_lt (by simpa using hs hn)
  have hc : p.Coprime m :=
    Nat.Coprime.of_dvd_left (dvd_pow_self _ hn.ne')
      ((Nat.coprime_self_sub_right (hpos n)).mpr (Nat.coprime_one_right _))
  have : NeZero (m : QpBar p) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (QpBar p) m
  let x : periodUnram p := ⟨ζ, periodUnram.mem p hc hζ.pow_eq_one⟩
  have hx : x ^ m = 1 := Subtype.ext hζ.pow_eq_one
  refine ⟨fun i => x ^ (p ^ i), fun i => ?_, ?_, ?_⟩
  · have : (x ^ (p ^ i)) ^ m = 1 := by rw [pow_right_comm, hx, one_pow]
    dsimp only
    rw [BCris.phi_root _ hc this, pow_succ, pow_mul]
  · dsimp only
    rw [show p ^ n = m + 1 from (Nat.sub_add_cancel (hpos n)).symm, pow_succ,
      hx, one_mul, pow_zero, pow_one]
  · intro i j he
    have hb (i : Fin n) : p ^ i.val - 1 < m := by
      have : p ^ i.val < p ^ n := hs i.isLt
      have := hpos i.val
      omega
    have hu : p ^ i.val - 1 = p ^ j.val - 1 := by
      apply hζ.pow_inj (hb i) (hb j)
      apply mul_right_cancel₀ (hζ.ne_zero hm.ne')
      rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (hpos _), Nat.sub_add_cancel (hpos _)]
      exact congrArg Subtype.val he
    refine Fin.ext (hs.injective ?_)
    have := hpos i.val
    have := hpos j.val
    omega

end OAI.ArithmeticGeometry.Langlands.PeriodRR
