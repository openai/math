module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Integers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

/-! # Sharp mod p -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common.Hodge

variable {p : Nat.Primes}


namespace Tilt

lemma valp_sharp (x : Tilt p) : Cp.v (sharp x) = Tilt.v x := by
  change negLogNorm _ _ = negLogNorm _ _
  unfold negLogNorm
  rw [norm_sharp]

lemma sharp_surjective : Function.Surjective (sharp (p := p)) := by
  intro x
  choose f hf using fun y : Cp p => IsAlgClosed.exists_pow_nat_eq y p.prop.pos
  obtain ⟨a,ha⟩ := exists_coord (fun i => f^[i] x) (by simp [Function.iterate_succ_apply', hf])
  exact ⟨a,ha 0⟩

lemma coord_add_pow (x : Tilt p) (n k : ℕ) :
    coord (n+k) x ^ (p.val ^ k) = coord n x := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, coord_succ_pow, ih]

lemma coord_pow (x : Tilt p) (k : ℕ) : coord k x ^ (p.val ^ k) = sharp x := by
  simpa only [zero_add] using coord_add_pow x 0 k

lemma coord_int_iff (x : Tilt p) (k : ℕ) : ‖coord k x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have := pow_ne_zero k p.prop.ne_zero
  rw [← norm_sharp x]
  rw [← coord_pow x k, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) this]

end Tilt

namespace TiltInt

lemma sharp_surjective : Function.Surjective (sharp (p := p)) := by
  intro x
  obtain ⟨a,ha⟩ := Tilt.sharp_surjective x.val
  exact ⟨⟨a, (Tilt.norm_sharp a).symm.trans_le (ha.symm ▸ x.2)⟩,Subtype.ext ha⟩

private lemma dvd_iff {a b : CpInt p} : a ∣ b ↔ ‖b.val‖ ≤ ‖a.val‖ := by
  rw [← valp_le_iff_dvd p, valp_le_valp_iff]


lemma sharp_add_mod (x y : TiltInt p) : (p : CpInt p) ∣ sharp (x+y) - (sharp x + sharp y) := by
  rw [dvd_iff]
  have h := Tilt.tendsto_coord_add x.val y.val 0
  simp only [zero_add] at h
  refine le_of_tendsto ((h.sub_const ((sharp x).val + (sharp y).val)).norm) ?_
  filter_upwards with k
  let root (x : TiltInt p) : CpInt p :=
    ⟨Tilt.coord k x.val, (Tilt.coord_int_iff _ _).mpr x.property⟩
  have hr a : root a ^ (p.val ^ k) = sharp a := Subtype.ext (Tilt.coord_pow a.val k)
  refine dvd_iff.mp (show (p : CpInt p) ∣ (root x + root y) ^ (p.val ^ k) - (sharp x + sharp y) from ?_)
  rw [add_pow_prime_pow_eq p.prop, hr, hr, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _

lemma sharp_dvd_sub_iff (x y : TiltInt p) :
    (p : CpInt p) ∣ sharp x - sharp y ↔ 1 ≤ Tilt.v (x.val - y.val) := by
  have h := sharp_add_mod (x-y) y
  rw [sub_add_cancel, add_comm, ← sub_sub] at h
  rw [dvd_iff_dvd_of_dvd_sub h, ← valp_le_iff_dvd p]
  rw [coe_sharp, Tilt.valp_sharp]
  simp


lemma sharp_v_sub_iff (x y : TiltInt p) :
    1 ≤ Cp.v ((sharp x).val - (sharp y).val) ↔ 1 ≤ Tilt.v (x.val - y.val) := by
  simpa [← valp_le_iff_dvd p] using sharp_dvd_sub_iff x y


lemma sharp_norm_sub_iff (x y : TiltInt p) :
    ‖(sharp x).val - (sharp y).val‖ ≤ ‖(p : Cp p)‖ ↔ ‖x.val - y.val‖ ≤ ‖(p : Cp p)‖ := by
  rw [← valp_le_valp_iff p, valp_p, sharp_v_sub_iff,
    ← Tilt.valp_sharp, ← valp_p (K := Cp p) p, valp_le_valp_iff, Tilt.norm_sharp]


end TiltInt
end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
