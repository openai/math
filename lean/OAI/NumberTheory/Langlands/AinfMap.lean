module

public import OAI.NumberTheory.Langlands.Ainf

import OAI.ArithmeticGeometry.Langlands.PadicAlg

/-!
# Functoriality of Ainf
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ_[p] B]
  [IsUltrametricDist B] [NormOneClass B] [NormPowClass B] [CompleteSpace B]

namespace Ainf

open ArithmeticGeometry.Langlands

omit [NormPowClass B] [CompleteSpace B] in
lemma hom_ext (f g : Ainf p A →+* unitBall B)
    (h : ∀ x, f (WittVector.teichmuller p x) = g (WittVector.teichmuller p x)) :
    f = g := by
  refine RingHom.ext fun x => sub_eq_zero.mp (PadicAlg.sep (p := p) fun n => ?_)
  have hf := map_dvd f (WittVector.dvd_sub_sum x n)
  have hg := map_dvd g (WittVector.dvd_sub_sum x n)
  simp only [map_pow, map_natCast, map_sub, map_sum, map_mul, h] at hf hg
  simpa using dvd_sub hf hg

lemma coe_theta_algebraMap (x : ℤ_[p]) :
    (theta p A (algebraMap _ _ x) : A) = algebraMap ℚ_[p] A x :=
  PadicAlg.coe_hom ((theta p A).comp (algebraMap _ _)) x

@[simp] lemma thetaQ_algebraMap (x : ℚ_[p]) :
    thetaQ p A (algebraMap _ _ x) = algebraMap _ _ x := by
  suffices (thetaQ p A).comp (algebraMap ℚ_[p] _) = algebraMap _ _ from
    DFunLike.congr_fun this x
  have := padicIsLocalization p
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  ext z : 1

  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] (Ainf p A),
    thetaQ_of, coe_theta_algebraMap]
  rfl

end Ainf

namespace Tilt

variable (p)

/-- Restrict to integral tilt. -/
def mapInt (f : A →+* B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    unitBall (Tilt p A) →+* unitBall (Tilt p B) :=
  unitBall.map (map p f (LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hf _))) (fun x => by rw [← norm_sharp, sharp_map, ← norm_sharp x]; exact hf _)

@[simp] lemma val_mapInt (f : A →+* B) (hf) (x) (n : ℕ) :
    (mapInt p f hf x).val.val n = f (x.val.val n) := rfl

@[simp] lemma sharpInt_mapInt (f : A →+* B) (hf) (x) :
    sharpInt (mapInt p f hf x) = unitBall.map f hf (sharpInt x) := rfl

end Tilt


namespace Ainf

variable (p)

/-- Functoriality on Ainf. -/
def map (f : A →+* B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Ainf p A →+* Ainf p B :=
  WittVector.map (Tilt.mapInt p f hf)

variable {p}

@[simp] lemma map_teichmuller (f : A →+* B) (hf) (x) :
    map p f hf (WittVector.teichmuller p x) =
      WittVector.teichmuller p (Tilt.mapInt p f hf x) :=
  WittVector.map_teichmuller _ _ _

@[simp] lemma coeff_map (f : A →+* B) (hf) (x : Ainf p A) (i : ℕ) :
    (map p f hf x).coeff i = Tilt.mapInt p f hf (x.coeff i) := rfl

@[simp] lemma theta_map (f : A →+* B) (hf) (x : Ainf p A) :
    theta p B (map p f hf x) = unitBall.map f hf (theta p A x) :=
  DFunLike.congr_fun (hom_ext ((theta p B).comp (map p f hf))
    ((unitBall.map f hf).comp (theta p A)) (by simp)) x

@[simp] lemma thetaQ_map (f : A →+* B) (hf) (x : AinfQ p A) :
    thetaQ p B (Witt.Laurent.map (Tilt.mapInt p f hf) x) =
      f (thetaQ p A x) :=
  DFunLike.congr_fun (show
      (thetaQ p B).comp (Witt.Laurent.map (Tilt.mapInt p f hf)) = f.comp (thetaQ p A) from
    Witt.Laurent.hom_ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Witt.Laurent.map_of, thetaQ_of, thetaQ_of]
      exact congrArg Subtype.val (theta_map f hf a)) x

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
variable [NormedAlgebra K A]

@[simp] lemma theta_algebraMap (x : Ainf p K) :
    theta p A (algebraMap _ _ x) =
      algebraMap (unitBall K) (unitBall A) (theta p K x) :=
  theta_map (algebraMap K A)
    (fun y => by rw [norm_algebraMap, norm_one, mul_one]) x

end Ainf

end OAI.NumberTheory.Langlands
