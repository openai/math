module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Coefficient

/-!
# A parabola through (0,−1)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Parabola

open BSDSpec.P8.VII Common

section
open Polynomial

variable {F K : Type} [Field F] [Field K]

lemma cut_map (i : F →+* K) (t : F) : (cut t).map i = cut (i t) := by simp [cut]

lemma parabola_map (i : F →+* K) : (parabola F).map i = parabola K := by simp [parabola, map_ofNat]

variable [CharZero F]

lemma parabola_identity {t : F} (h : t ^ 2 = 41) :
    C (-33856) * (quintic F - parabola F ^ 2) =
      X * (cut t * cut (-t)) := by
  let A : F[X] := 25 * X ^ 2 - 652 * X + 51
  let B : F[X] := 29 * X ^ 2 - 118 * X - 15
  have key : cut t * cut (-t) = A ^ 2 - 41 * B ^ 2 := by
    rw [cut, cut, map_neg, neg_mul, ← sub_eq_add_neg, ← sq_sub_sq, mul_pow,
      ← map_pow, h, map_ofNat]
  rw [key]
  unfold A B parabola quintic
  have q : C ((92 : F)⁻¹) * 92 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg C (inv_mul_cancel₀ (by norm_num : (92 : F) ≠ 0))
  rw [map_neg, map_ofNat]
  linear_combination
    4 * ((249 * X ^ 2 - 37 * X) ^ 2 * (C ((92 : F)⁻¹) * 92 + 1) -
         184 * (249 * X ^ 2 - 37 * X)) * q

lemma cut_dvd {t : F} (h : t ^ 2 = 41) : cut t ∣ quintic F - parabola F ^ 2 := by
  have e : IsUnit (C (-33856 : F)) := (isUnit_iff_ne_zero.mpr (by norm_num)).map C
  rw [← e.dvd_mul_left, parabola_identity h]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]

def P : J.pts F :=
  J.α.app _ (Cpt.seed F)

def R (t : F) : J.pts F :=
  J.α.rep _ (cut t) (parabola F)

lemma R_cutPoint {F : Type} [Field F] [NumberField F] (t : F) :
    CutPoint J.spec J.α t (R t) := by
  simpa only [cut_map, parabola_map] using!
    J.α.map_rep (f := algebraMap ℚ F) (algebraMap F (AlgebraicClosure F)) rfl (cut t) (parabola F)

lemma R_add {t : F} (h : t ^ 2 = 41) : R t + R (-t) = P := by
  have nz : Polynomial.C (-33856) * (quintic F - parabola F ^ 2) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (quintic_sub_ne _)
  have a := J.α.rep_mul (algebraMap ℚ F) nz (parabola F)
  rw [parabola_identity h] at a nz
  rw [J.α.rep_C, J.isJac.rep_graph, zero_add,
    J.α.rep_mul _ nz, J.α.rep_mul _ (right_ne_zero_of_mul nz)] at a
  have b := J.α.rep_linear (algebraMap ℚ F) (Cpt.seed F).flip
    (v := parabola F) (by simp [parabola])
  simp only [Cpt.flip_x, Cpt.seed_x, map_zero, sub_zero, J.isJac.app_flip] at b
  rw [b] at a
  exact neg_add_eq_zero.mp a |>.symm

lemma P_map (i : F →ₐ[ℚ] K) :
    J.toGS.map i.toRingHom i.comp_algebraMap P = P := by
  simpa using! J.α.map_app i.toRingHom i.comp_algebraMap (Cpt.seed F)

lemma R_map (t : F) (i : F →ₐ[ℚ] K) :
    J.toGS.map i.toRingHom i.comp_algebraMap (R t) = R (i t) := by
  simpa only [cut_map, parabola_map] using!
    (J.α.rep_map i.toRingHom i.comp_algebraMap (cut t) (parabola F)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Parabola
