module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.Fogbank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ray

/-!
# The two-station calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin

open Common
open Nat (Primes)

open RayProof
open scoped West

variable {p : Primes} {v w : FPlace gField} {n : ℕ} {a : Gauss ℤ}

lemma even (hw : w.p = evenPrime) : gOrder a ∈ w.asIdeal ↔ 2 ∣ gNorm a := by
  rw [show 2 = w.p.val by rw [hw];rfl, ← w.natCast_mem,← map_natCast gOrder,gNorm_in,map_mul]
  refine ⟨fun h => Ideal.mul_mem_right _ _ h,fun h => ?_⟩
  rcases w.toPrime.isPrime.mem_or_mem h with h|h
  · exact h
  rw [show a = star a + (w.p.val : Gauss ℤ) * ((a.im : Gauss ℤ) * gI) by rw [hw]; ext <;> simp [evenPrime]; ring]
  rw [map_add,map_mul,map_natCast]
  exact w.asIdeal.add_mem h (Ideal.mul_mem_right _ _ w.p_mem)

lemma same (hv : v.p = evenPrime) (hw : w.p = evenPrime) : v = w := by
  apply FPlace.asIdeal_injective
  ext x
  obtain ⟨a,rfl⟩ := gOrder_surjective x
  rw [even hv,even hw]

abbrev buoy (p : Primes) := 4*p.val

abbrev High (p : Primes) := Cloud p.val (buoy p)

lemma dvd_four {q : Primes} : q.val ∣ 4 ↔ q = evenPrime := by
  rw [show 4=2*2 from rfl,q.prop.dvd_mul,or_self,
    Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
  change q.val = evenPrime.val ↔ _
  exact Subtype.val_inj

lemma dvd_buoy {q : Primes} : q.val ∣ buoy p ↔ q = evenPrime ∨ q = p := by
  rw [buoy,q.prop.dvd_mul,dvd_four,Nat.prime_dvd_prime_iff_eq q.prop p.prop,Subtype.val_inj]

lemma high (p : Primes) : ∃ n, High p n :=
  cloud (dvd_mul_left ..) (fun q h => sound_ref q
    (fun e => h (dvd_buoy.mpr (.inl (Subtype.ext e)))))

variable (hp : p.val ≠ 2)
include hp

lemma four_coprime : Nat.Coprime 4 p.val :=
  (p.prop.coprime_iff_not_dvd.mpr (dvd_four.not.mpr (by rintro rfl; exact hp rfl))).symm

lemma depth_even (hw : w.p = evenPrime) (n : ℕ) :
    ‖(↑(buoy p^n) : w.Completion)‖ = ‖(↑((4:ℕ)^n) : w.Completion)‖ := by
  have : ¬ w.p.val ∣ p.val := by
    rw [Nat.prime_dvd_prime_iff_eq w.p.prop p.prop,hw]; exact Ne.symm hp
  rw [buoy,Nat.cast_pow,Nat.cast_mul,norm_pow,norm_mul,cast_eq w this,
    mul_one,Nat.cast_pow,norm_pow]

lemma depth_here (hw : w.p = p) (n : ℕ) :
    ‖(↑(buoy p^n) : w.Completion)‖ = ‖(↑(p.val^n) : w.Completion)‖ := by
  have : ¬ w.p.val ∣ 4 := by rw [dvd_four,hw]; rintro rfl;exact hp rfl
  rw [buoy,Nat.cast_pow,Nat.cast_mul,norm_pow,norm_mul,cast_eq w this,
    one_mul,Nat.cast_pow,norm_pow]

lemma lift_pair (n : ℕ) (x : Gd (4^n)) (y : Gd (p.val^n)) :
    ∃ a, gCast _ a = x ∧ gCast _ a = y := by
  have u : IsUnit (↑((4:ℕ)^n) : Gd (p.val^n)) := by
    rw [← map_natCast (gCast _), isUnit_gCast_mod_norm,gNorm_natCast]
    exact ((four_coprime hp).pow ..).pow_left _
  obtain ⟨b,rfl⟩ := gCast_mod_surjective _ x
  obtain ⟨z,h⟩ : (↑((4:ℕ)^n) : Gd (p.val^n)) ∣ y - gCast _ b := u.dvd
  obtain ⟨c,rfl⟩ := gCast_mod_surjective _ z
  refine ⟨↑((4:ℕ)^n) * c + b,?_,?_⟩
  · rw [map_add,map_mul,map_natCast,d_in_Gd,zero_mul,zero_add]
  rw [map_add,map_mul,map_natCast, ← h, sub_add_cancel]

variable (C : High p n)
include C

lemma clear_even (hw : w.p = evenPrime) (e : gCast (ZMod (4^n)) a = 1)
    (χ : GLabel p →* μ) (A : Lift χ) :
    beam A w (land w a) = 1 := by
  rw [← map_one (gCast _)] at e
  refine Eq.trans (C.tight w (dvd_buoy.mpr (.inl hw)) A (x:=land w 1)
    (by simp) ?_) (by rw [map_one,beam_one])
  rw [depth_even hp hw]
  exact land_diff w e

lemma clear_here (hw : w.p = p) (e : gCast (ZMod (p.val^n)) a = 1)
    (χ : GLabel p →* μ) (A : Lift χ) :
    beam A w (land w a) = 1 := by
  rw [← map_one (gCast _)] at e
  refine Eq.trans (C.tight w (dvd_buoy.mpr (.inr hw)) A (x:=land w 1)
    (by simp) ?_) (by rw [map_one,beam_one])
  rw [depth_here hp hw]
  exact land_diff w e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Artin
