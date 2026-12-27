module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Wheel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Pin.Response
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

/-!
# The Euler equation

At the level of a job. The packets are indexed by the same tiles;
we can just add the individual edge results at all of them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Common.EC Patch Esis Esis.Garden Esis.Polar Esis.Param
open Nat (Primes)

variable {E : EC ℚ} {p : Primes} {t : Style} {B M D c d : ℕ}
  {R : Type} [CommRing R]
  [NeZero B] [NeZero M] [NeZero D] [TopologicalSpace R] [Algebra ℤ_[p] R]
  {j : Job E p t B M D c d} {P : Pin E}
  {χ : Γ →* R} {z : Γ → E.cofShape → R}
  [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsLinearTopology R R]

theorem Job.Fellow.euler (hz : j.Fellow P χ z)
    {M' D' : ℕ} [NeZero D'] {j' : Job E p t B M' D' c d}
    {z' : Γ → E.cofShape → R} (hz' : j'.Fellow P χ z')
    (ht : Turns p M χ) (ℓ : Primes) (hl : ¬ ℓ.val ∣ D) (hm : M' = M * ℓ.val) :
    ∃ a : ℕ, 0 < a ∧ Coin (E.gear p χ) ((a:R) • z') ((a:R) • E.token p χ ℓ • z) := by
  have up n : rise p M' n = rise p M n * ℓ.val := by
    rw [hm,rises,rises,mul_right_comm]
  have v n : rise p D' n = rise p D n * ℓ.val := by
    rw [(j'.rising n).yard.level,(j.rising n).yard.level,up,mul_assoc]
  have d n : rise p D n ∣ rise p D' n := ⟨_,v n⟩
  have e n : ℓ.val ∣ rise p D' n := by rw [v]; exact dvd_mul_left ..
  have hg := (E.degree_two ℓ).mpr (fun h => hl (h.trans j.yard.base))
  have : Tall D := ⟨j.stair.large 0⟩
  have : Tall D' := ⟨j'.stair.large 0⟩
  have : NeZero ℓ.val := ⟨ℓ.prop.ne_zero⟩
  obtain ⟨w,hw,rfl⟩ := hz.tower
  obtain ⟨w',hw',rfl⟩ := hz'.tower
  refine ⟨Nat.card (Label ℓ.val), Nat.card_pos, ?_⟩
  simp only [Finset.smul_sum]
  refine sums _ (Coin.refl _) Coin.add (fun i => ?_)
  refine (hw i).wheel (hw' i) ht j.yard.right ℓ hl hg
    (P.eigen t j.yard.band ℓ hl) v d e
    (P.falls t j.yard.band j'.yard.band (d 0)) (fun n => ?_) (fun n => ?_) rfl rfl
  · exact (j.rising n).yard.seed_red (j'.rising n).yard.toSplit (d n) ⟨_,up n⟩ i
  · have h : ℓ.val ∣ rise p M' n := by rw [up]; exact dvd_mul_left ..
    change redTile (e n) ((j'.rising n).yard.seed i) = _
    rw [← redTile_redTile h (j'.rising n).yard.right, Split.seed_right,
        redTile_pair, map_one, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
