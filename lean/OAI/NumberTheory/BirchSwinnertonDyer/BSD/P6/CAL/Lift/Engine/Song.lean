module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Bolt

/-!
# Diagonal kernel as theta products
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

namespace Braid

variable (z : ℍ)

theorem theta_odd_sum :
    HasSum (fun x => if Odd (wt x) then beat (wt x * (z : ℂ)) else 0)
      (thetaOdd z) := by
  refine (((theta_sum z).sub (theta_sum ((1/2:ℝ)+ᵥz))).div_const 2).congr_fun (fun x => ?_)
  have e (k : ℕ) :
      beat (k * (((1/2:ℝ)+ᵥz : ℍ) : ℂ)) =
      beat (k * (z : ℂ)) * (if Odd k then -1 else 1) := by
    have j : k * (((1/2:ℝ)+ᵥz : ℍ) : ℂ) =
        k * (z : ℂ) + 7/2 * ↑(k : ℤ) + ↑(-3*(k : ℤ)) := by
      simp; ring
    rw [j,beat_add_int,beat_add,beat_seven_half]
    simp
  rw [e]
  split_ifs <;> ring

theorem conj_beat (u : ℂ) : conj (beat u) = beat (-conj u) := by
  simp [beat,← Complex.exp_conj,map_ofNat]

theorem weave_sum : HasSum (string z) (weave z) := by
  have h := theta_odd_sum z
  have k := (theta_sum (nbr (p := 32) none z)).star
  refine (h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm).congr_fun (fun c => ?_)
  rw [string]
  split_ifs
  · rw [← starRingEnd_apply,conj_beat,nbr_none,← beat_add]
    congr 1
    simp [braidPhase,map_ofNat]
    ring
  · rw [zero_mul]

attribute [local instance] seven_prime

theorem hop_string (c : Cord) (j : ZMod 7) :
    string (nbr (some j) z) c =
      string ((z : ℂ)/7) c * ZMod.stdAddChar ((note c : ZMod 7) * j) := by
  let k : ℤ := note c * j.val
  have e : braidPhase c (nbr (some j) z) =
      braidPhase c ((z : ℂ)/7) + k/7 := by
    rw [nbr_some, braidPhase, braidPhase]
    simp only [k,note,map_div₀,map_add,map_natCast,map_ofNat,Nat.cast_ofNat,
      Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]
    ring
  rw [string,string,e,beat_add]
  have jk : (k : ZMod 7) = (note c : ZMod 7) * j := by simp [k]
  rw [← jk,ZMod.stdAddChar_coe (N := 7),Nat.cast_ofNat]
  split_ifs
  · congr 1
    rw [beat, ← mul_div_assoc]
  · rw [zero_mul]

theorem on_either :
    HasSum ((bolt ∪ boltBack).indicator (string ((z : ℂ)/7)))
      ((∑ j : ZMod 7, weave (nbr (some j) z))/7) := by
  refine ((hasSum_sum (fun j _ => weave_sum (nbr (some j) z))).div_const 7).congr_fun ?_
  intro c
  simp only [hop_string, ← Finset.mul_sum,mul_comm (note c : ZMod 7)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  classical
  simp only [Set.indicator,either_iff]
  split_ifs
  · norm_num
  · simp

theorem on_both :
    HasSum ((bolt ∩ boltBack).indicator (string ((z : ℂ)/7))) (weave z) := by
  apply string_restrict hitch_bij
  exact (weave_sum z).congr_fun (fun _ => hitch_string ..)

theorem diagonal : diag z = choir .tone cm z := by
  have h := ((on_both z).add (on_either z)).unique <|
    ((on_bolt z).add (on_back z)).congr_fun (by
      intro c
      by_cases a : c ∈ bolt <;> by_cases b : c ∈ boltBack <;> simp [a,b])
  rw [diag,h]
  have := im_c_ne z
  field_simp
  ring

end Braid

theorem lift_diagonal {c : ℂ} {f h : ℍ → ℂ}
    (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    {G : ℍ → ℝ} (hg : Peals G) :
    Tendsto (fun T => trunc T (fun z => h z * diag z)) atTop
      (𝓝 (4 * (G cm : ℂ))) := by
  rw [funext Braid.diagonal]
  exact lift_value auburn hs hf hg clear_cm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
