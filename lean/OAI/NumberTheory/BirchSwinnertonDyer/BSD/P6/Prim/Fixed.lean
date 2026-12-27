module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Inertial fixed points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

theorem gNorm_gDelta_ne [Plate] : gNorm gDelta ≠ 0 :=
  gNorm_eq_zero.not.mpr gDelta_ne_zero

theorem norm_sub_one_ne [Plate] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {z : Gauss R} (hz : z.norm = 1) (he : z ≠ 1) : (z - 1).norm ≠ 0 := by
  intro e
  have a := gN_formula z
  have b := gN_formula (z - 1)
  rw [hz] at a
  rw [e] at b
  simp at b
  have h : 2 * z.re + gB * z.im = 2 := by linear_combination b - a
  have e : z.im ^ 2 * (gNorm gDelta : R) = 0 := by
    rw [← norm_gCast_eq, gCast_gDelta, gN_formula, re_gDelta, im_gDelta]
    linear_combination -4 * a - (2 * z.re + (gB : R)*z.im + 2) * h
  have im : z.im = 0 := by simpa [gNorm_gDelta_ne] using e
  apply he
  ext
  · apply mul_left_cancel₀ (two_ne_zero' R)
    simpa [im] using h
  · exact im

open _root_.Matrix Matrix

variable [Palette] {p q : Primes} {g : GalAbs ℚ}

private theorem acts_one (hg : g ∈ gSub) (hb : beta p g = 1) : refE.ρV p g = 1 := by
  have ht : refE.ρT p g = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (refE.tateCofEquiv p).surjective x
    rw [← GS.tateCofEquiv_act]
    exact congrArg _ ((alpha ℤ_[p]).injective (by rw [alpha_act, skew_pos hg, hb]; simp))
  apply LinearMap.ext
  intro x
  change _ = x
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a x => rw [GS.ρV_tmul, ht]; rfl
  | add x y h k => rw [map_add, h, k]

theorem fixed_T (hg : g ∈ gSub) (hc : cyc ℚ p g = 1) (hb : beta p g ≠ 1)
    (x : refE.Tp p) (hx : refE.ρT p g x = x) : x = 0 := by
  obtain ⟨y,rfl⟩ := (refE.tateCofEquiv p).surjective x
  rw [← GS.tateCofEquiv_act, EmbeddingLike.apply_eq_iff_eq,
    ← (alpha ℤ_[p]).injective.eq_iff, alpha_act, skew_pos hg] at hx
  rw [map_eq_zero_iff _ (refE.tateCofEquiv p).injective, ← map_eq_zero_iff (alpha ℤ_[p]) (alpha ℤ_[p]).injective]
  have ne := norm_sub_one_ne (z := (beta p g).val)
    (by rw [← val_gN, gN_beta _ hg, hc]; rfl) (fun e => hb (Units.ext e))
  refine (smul_eq_zero.mp ?_).resolve_left ne
  rw [Algebra.smul_def, gN_in, mul_comm _ (star _), mul_assoc, sub_mul, one_mul, hx, sub_self,
    mul_zero]

theorem sub_one_inj (hg : g ∈ gSub) (hc : cyc ℚ p g = 1) (hb : beta p g ≠ 1) :
    Function.Injective (refE.ρV p g - 1 : Module.End _ _) := by
  have it : Function.Injective (refE.ρT p g - 1 : Module.End _ _) :=
    (injective_iff_map_eq_zero _).mpr fun x hx => fixed_T hg hc hb x (sub_eq_zero.mp hx)
  change Function.Injective ((refE.ρT p g).baseChange ℚ_[p] - 1 : Module.End _ _)
  rw [← LinearMap.baseChange_one, ← LinearMap.baseChange_sub]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ it

theorem inertia_mem (hq : Sound q) (hg : g ∈ (ratPlace q).inertia) : g ∈ gSub := by
  obtain ⟨p,hp⟩ := exists_ne q
  by_contra ne
  have h := beta_sq p ne
  rw [beta_inertia hq hp ((ratPlace q).inertia.pow_mem hg 2),
    cyc_inertia _ hp.symm hg] at h
  norm_num at h

theorem exists_ramified (hq : ¬ Sound q) (hp : p ≠ q) :
    ∃ g ∈ (ratPlace q).inertia, g ∈ gSub ∧ beta p g ≠ 1 := by
  by_contra! hn
  apply hq
  refine (refE.goodAt_iff_inertia _ p hp).mpr fun g hg => ?_
  rw [MonoidHom.mem_ker]
  by_cases hm : g ∈ gSub
  · exact acts_one hm (hn _ hg hm)
  · have h2 : g^2 ∈ gSub := by
      rw [← gChar_eq_one, map_pow, (gChar_eq_neg _).mpr hm]
      norm_num
    have h := beta_sq p hm
    rw [hn _ ((ratPlace q).inertia.pow_mem hg 2) h2, cyc_inertia _ hp.symm hg] at h
    norm_num at h

theorem degree_zero (hq : ¬ Sound q) : refE.degree q = 0 := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨g,hg,hm,hb⟩ := exists_ramified hq hp
  have : inertiaSpace (refE.ρV p) (ratPlace q).inertia = ⊥ := by
    refine bot_unique fun x hx => ?_
    exact (injective_iff_map_eq_zero _).mp (sub_one_inj hm (cyc_inertia _ hp.symm hg) hb)
      x (sub_eq_zero.mpr ((mem_inertiaSpace ..).mp hx _ hg))
  rw [refE.degree_eq_finrank hp, this, finrank_bot]

theorem acts_one_of_unipotent (hg : g ∈ gSub) (hc : cyc ℚ p g = 1)
    (hn : IsNilpotent (refE.ρV p g - 1)) : refE.ρV p g = 1 := by
  by_cases hb : beta p g = 1
  · exact acts_one hg hb
  let A := refE.ρV p g - 1
  have hi (n : ℕ) : Function.Injective (A^n : Module.End _ _) := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ n ih =>
        rw [pow_succ]
        exact ih.comp (sub_one_inj hg hc hb)
  obtain ⟨n,h : A^n = 0⟩ := hn
  exact LinearMap.ext fun x => hi n (by rw [h]; rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
