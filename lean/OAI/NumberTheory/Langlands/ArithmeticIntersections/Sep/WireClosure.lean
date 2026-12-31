module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Swap.Transpose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Subsequence
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-!
# Closure for the two-wire bound
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Wire Tensor Real Filter

public theorem wireAPI : WireAPI where
  lower := by
    have c := gain_pos
    refine ⟨gain/2/4, by positivity, ?_⟩
    intro F _ pr h D _ hn
    let p : Fare F := ⟨pr,h,scoreAPI,placementAPI⟩
    have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
    let L := log (Fintype.card D)
    have hL : 0 < L := log_pos (by exact_mod_cast hn)
    let W := fun k : ℕ => Fin (2^k) → D
    have e k : logN (W k) = 2^k * L := by
      simp [W, logN, Nat.card_eq_fintype_card, L, log_pow]
    apply frequently_lower (v := fun k => p.v (W k)) (C := 3) (d := log 2)
      (by positivity) hL
    · have hl : Tendsto (fun k : ℕ => 2^k*L) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hL
      filter_upwards [hl.eventually p.v_lower_eventually,
        hl.eventually (eventually_ge_atTop 1)] with k hk hk'
      refine ⟨hk (W k) (e k), ?_⟩
      rw [← e]
      exact p.v_upper _ (by rw [e]; exact hk')
    · filter_upwards with k
      have eW : Fintype.card (W (k+1)) = Fintype.card (W k × W k) := by
        simp [W, pow_succ, mul_two, pow_add]
      rw [p.v_equiv _ (Fintype.equivOfCardEq eW)]
      exact Swap.vol_lower p (W k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
