module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate

/-!
# Smoothing parameters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {d D : ℕ}

/-- A smoothing parameter usable on levels with primes only over
the conductor and p. -/
structure Cleans (p : Primes) (u : Gauss ℤ) : Prop where
  mild : Mild u
  main : IsMain u
  coprime : (gNorm u).Coprime p.val

abbrev Depth (p : Primes) (d : ℤ) := d < -1 ∧ Cleans p d

variable {p : Primes} {u : Gauss ℤ}

theorem Cleans.star (h : Cleans p u) : Cleans p (star u) :=
  ⟨by simpa [Mild] using h.mild,h.main.star,(gNorm_star _).symm ▸ h.coprime⟩

theorem Cleans.coprime_level (h : Cleans p u)
    (hd : ∀ q : Primes, q.val ∣ d → q.val ∣ gConductor * p.val) :
    (gNorm u).Coprime d := by
  refine Nat.coprime_of_dvd fun q hq ha hb => ?_
  exact (hq.coprime_iff_not_dvd.mp ((h.main.coprime.mul_right h.coprime).of_dvd_left ha))
    (hd ⟨q,hq⟩ hb)

private theorem cleans_of_one (he : MainAt (gConductor * 6 * p.val) u) :
    Cleans p u := by
  obtain ⟨⟨_,h6⟩,hp⟩ := he.coprime |> Nat.coprime_mul_iff_right.mp |>.imp
    Nat.coprime_mul_iff_right.mp id
  exact ⟨h6,he.of_dvd (by rw [mul_assoc]; exact dvd_mul_right ..),hp⟩

theorem exists_cleans (p : Primes) : ∃ u, Cleans p u ∧ star u ≠ u := by
  let d := gConductor * 6 * p.val
  refine ⟨1 + (d : Gauss ℤ)^2 * gI, cleans_of_one ⟨1, ?_⟩, fun h => ?_⟩
  · change gCast (ZMod d) _ = 1; simp
  · have z := congrArg QuadraticAlgebra.im h
    simp [sq] at z
    have : 0 < (d : ℤ) := by exact_mod_cast NeZero.pos (gConductor*6*p.val)
    nlinarith

theorem exists_depth (p : Primes) : ∃ d, Depth p d := by
  let d := gConductor * 6 * p.val
  refine ⟨1 - 3 * d, ?_, cleans_of_one ⟨1, ?_⟩⟩
  · have : 0 < (d : ℤ) := by exact_mod_cast NeZero.pos (gConductor*6*p.val)
    linarith
  · change gCast (ZMod d) _ = 1; push_cast; simp

/-- If p is good the residue class -1 is possible. -/
theorem depth_neg (hp : Sound p) : ∃ d, Depth p d ∧ (d : ZMod p) = -1 := by
  obtain ⟨k, kn, hk, hk6⟩ : ∃ k : ℕ, k ≠ 0 ∧ k.Coprime p.val ∧ 6 ∣ k * p.val := by
    by_cases h2 : p.val = 2
    · exact ⟨3, by decide, h2 ▸ (by decide), h2 ▸ (by decide)⟩
    by_cases h3 : p.val = 3
    · exact ⟨2, by decide, h3 ▸ (by decide), h3 ▸ (by decide)⟩
    refine ⟨6, by decide, ?_, dvd_mul_right ..⟩
    rw [show 6 = 2 * 3 from rfl,Nat.coprime_comm,Nat.coprime_mul_iff_right,
      p.prop.coprime_iff_not_dvd,p.prop.coprime_iff_not_dvd,
      Nat.prime_dvd_prime_iff_eq p.prop (by decide),
      Nat.prime_dvd_prime_iff_eq p.prop (by decide)]
    exact ⟨h2,h3⟩
  let m := gConductor * k
  have hm : 1 < m :=
    gConductor_gt_one.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero kn))
  have hu : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime ..).mpr
    ((p.prop.coprime_iff_not_dvd.mpr (sound_iff.mp hp)).symm.mul_left hk)
  let n := orderOf hu.unit
  have hn : 0 < n := orderOf_pos _
  let d : ℤ := 1 - 2 * (m ^ n : ℕ)
  have he : (d : ZMod p) = -1 := by
    have e : (m : ZMod p) ^ n = 1 :=
      congrArg Units.val (pow_orderOf_eq_one hu.unit)
    simp [d,e]; ring
  have ht : MainAt m d := by
    refine ⟨1, ?_⟩
    change gCast (ZMod m) _ = 1
    simp [d,zero_pow hn.ne']
  have hc : (gNorm d).Coprime p.val := by
    rw [← isUnit_gCast_mod_norm,map_intCast, ← map_intCast (algebraMap (ZMod p) (Gd p)), he]
    simp
  have : NeZero m := ⟨by omega⟩
  refine ⟨d, ⟨?_, ?_, ht.of_dvd (dvd_mul_right ..), hc⟩, he⟩
  · have : 1 < m^n := one_lt_pow₀ hm hn.ne'
    omega
  · exact ((ht.coprime.of_dvd_right (dvd_mul_left ..)).mul_right hc).of_dvd_right hk6

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
