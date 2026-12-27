module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Projector

/-!
# Arithmetic recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover

open Common
open Nat (Primes)

variable [Palette] {p q : Primes}

private abbrev b (p q : Primes) := beta p (ratPlace q).arithFrob

private theorem sheet_beta (hq : Sound q) (hf : (ratPlace q).arithFrob ∈ gSub) (hp : p ≠ q) :
    beta p (gaussGal (sheet q 1).arithFrob) = b p q := by
  have hr : ¬ IsInert q := fun h => h.frob hf
  obtain ⟨t,h⟩ := exists_shadow q _ (p_sheet q 1)
  have ht := (gChar_eq_one t).mp ((h.char_split q hq hr rfl).trans (map_one gChar))
  have hw := h.frob
  rw [degree_split q hq hr _ (p_sheet ..),pow_one] at hw
  rw [← mul_one (b p q)]
  conv_rhs => rw [mul_comm, ← beta_inertia hq hp hw,
    ← skewU_pos (inertia_mem hq hw) (b p q),
    ← beta_mul, inv_mul_cancel_right,
    beta_conjugate _ _ (gaussGal_mem _), skewU_pos ht]

private theorem rotation (hq : Sound q) (hf : (ratPlace q).arithFrob ∈ gSub) (hp : p ≠ q) :
    let x := (b p q).val
    let y := (beta p (gaussGal (sheet q 1).arithFrob⁻¹)).val
    q.val * gTrace (gDelta * y) = gNorm gDelta * x.im := by
  intro x y
  have h : x * y = 1 := by
    unfold x y
    rw [← sheet_beta hq hf hp, ← Units.val_mul]
    rw [← skewU_pos (gaussGal_mem (sheet q 1).arithFrob) (beta p (gaussGal _⁻¹)),
      ← beta_mul, ← map_mul, mul_inv_cancel,map_one,beta_one,Units.val_one]
  have h' : (q.val : ℤ_[p]) • y = star x := by
    rw [← show x.norm = q.val from (coeff_split hq hf hp).2,
      Algebra.smul_def, gN_in, mul_comm x, mul_assoc,h,mul_one]
  rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, h',
    ← norm_gCast_eq, gCast_gDelta]
  simp [gTrace_apply,gN_formula]
  ring

private theorem shared (hq : Sound q) (hf : (ratPlace q).arithFrob ∈ gSub) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ z : Gauss ℤ,
      ∀ p : Primes, p ≠ q → (d : ℤ_[p]) • (b p q).val = gCast _ z := by
  obtain ⟨r,hr⟩ := mixed gDelta hq (p_sheet q 1)
  let d := r.den * gNorm gDelta
  refine ⟨2 * d, mul_ne_zero two_ne_zero (mul_ne_zero r.den_ne_zero gNorm_gDelta_ne),
    ⟨d * refE.ap q - gB * (q.val * r.num), 2 * (q.val * r.num)⟩,
    fun p hp => ?_⟩
  have hd : d * (b p q).val.im = q.val * (r.num : ℤ_[p]) := by
    dsimp [d]
    rw [Nat.cast_mul, mul_assoc, ← rotation hq hf hp]
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul,map_mul,map_mul (algebraMap ℤ_[p] ℚ_[p]),map_natCast,map_natCast,map_intCast,
      ← gCast_gDelta, hr p hp]
    rw [mul_left_comm]
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using
      congrArg (fun x : ℚ => (q.val : ℚ_[p]) * x) (Rat.den_mul_eq_num r)
  ext <;> simp [← hd, ← (coeff_split hq hf hp).1, gTrace_apply] <;> unfold b <;> ring

theorem split_pi (hq : Sound q) (hg : (ratPlace q).arithFrob ∈ gSub) :
    ∃ π, SplitFrob q π := by
  obtain ⟨d,hd,x,hx⟩ := shared hq hg
  have dvd : (d : Gauss ℤ) ∣ x := by
    obtain ⟨p,hp⟩ := exists_ne q
    apply dvd_of_integral hd
    · refine ⟨refE.ap q, Int.cast_injective (α := ℤ_[p]) ?_⟩
      rw [Int.cast_mul,Int.cast_natCast,← (coeff_split hq hg hp).1,
        ← smul_eq_mul, ← map_smul, hx p hp]
      exact (gTrace_gMap (Int.castRingHom ℤ_[p]) x).symm
    · refine ⟨q.val, Int.cast_injective (α := ℤ_[p]) ?_⟩
      rw [← norm_gCast, ← hx p hp, Algebra.smul_def,map_mul]
      rw [QuadraticAlgebra.norm_algebraMap,(coeff_split hq hg hp).2]
      simp
  obtain ⟨π,rfl⟩ := dvd
  refine ⟨π,hq,hg,fun {p} hp => smul_right_injective _ (Nat.cast_ne_zero (R := ℤ_[p]) |>.mpr hd) ?_⟩
  dsimp only
  rw [hx p hp, map_mul,map_natCast,Algebra.smul_def,map_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover
