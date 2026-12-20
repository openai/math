module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic

/-!
# Linearization in the zero residue disc

We read the leading addition law directly off the Kummer column formula.
In particular the arc of integer multiplication starts with nT.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open PowerSeries

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]

section

variable {P Q : E.Proj A} (f : A →+* B) [IsLocalHom f]

theorem map_origin_x (h : P.map f = 0) : f P.x = 1 := by
  simp [Proj.map_x, h, Proj.factor_eq_one_of_local]

theorem map_origin_y (h : P.map f = 0) : f P.y = 1 := by
  simp [Proj.map_y, h, Proj.factor_eq_one_of_local]

omit [IsLocalHom f] in
theorem map_origin_z (h : P.map f = 0) : f P.z = 0 := by
  simp [Proj.map_z, h]

private def wt (P Q : E.Proj A) := P.y * Kum.w₁ (E.a : A) E.b P.kum Q.kum

private theorem wt_one (hP : P.map f = 0) (hQ : Q.map f = 0) :
    f (wt P Q) = 1 := by
  simp [wt, Kum.w₁, map_origin_x f hP, map_origin_y f hP, map_origin_z f hP,
    map_origin_x f hQ, map_origin_z f hQ]

variable [IsLocalRing A]

theorem z_add_linear [E.Smooth A] (hP : P.map f = 0) (hQ : Q.map f = 0) :
    ∃ u v : A, f u = 1 ∧ f v = 1 ∧ (P+Q).z = P.z * u + Q.z * v := by
  have := E.smooth_map f
  have hsum : (P+Q).map f = 0 := by simp [hP,hQ]
  obtain ⟨a, e⟩ := P.addRel Q false
  have ex : f a = 1 := by
    have h := congrArg Kum.x (P.map_col Q f false)
    simpa [e, map_origin_x f hsum, hP, hQ, Proj.factor_eq_one_of_local,
      Proj.col_zero, Proj.kum_zero, Kum.pair] using h
  let d := (P+Q).y * a^2
  have hd : f d = 1 := by simp [d, ex, map_origin_y f hsum]
  have eq : (P+Q).z * d = P.z * wt P Q + Q.z * wt Q P := by
    have h := congrArg Kum.v e.symm
    simp only [Kum.scale_v, Proj.kum_v, Proj.col, colK, Kum.col] at h
    unfold wt d
    rw [← mul_assoc, mul_comm _ (P+Q).y, h,
      mul_comm P.y, mul_comm Q.y, mul_assoc, mul_assoc]
  have hdu : IsUnit d := isUnit_of_map_unit f _ (hd.symm ▸ isUnit_one)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hdu
  have hb' : f b = 1 := by simpa [hd] using congrArg f hb
  refine ⟨wt P Q * b, wt Q P * b, by simp [wt_one f hP hQ, hb'],
    by simp [wt_one f hQ hP, hb'], ?_⟩
  rw [← mul_assoc, ← mul_assoc Q.z, ← add_mul, ← eq, mul_assoc, hb, mul_one]

omit [IsLocalHom f] [IsLocalRing A] in
theorem z_neg_of_map_eq_zero (hP : P.map f = 0) : (-P).z = -P.z := by
  rw [Proj.toRaw_neg_of_nonunit]
  intro hu
  exact not_isUnit_zero ((map_origin_z f hP) ▸ hu.map f)

variable [E.Smooth A]

theorem z_nsmul_linear (hP : P.map f = 0) (n : ℕ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  have := E.smooth_map f
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨v,w,hv,hw,e⟩ := z_add_linear f (show (n • P).map f = 0 by simp [hP]) hP
    exact ⟨u*v+w, by simp [hu,hv,hw], by rw [succ_nsmul,e,h,mul_assoc,mul_add]⟩

theorem z_zsmul_linear (hP : P.map f = 0) (n : ℤ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  cases n with
  | ofNat n => simpa using z_nsmul_linear f hP n
  | negSucc n =>
    have := E.smooth_map f
    obtain ⟨u,hu,h⟩ := z_nsmul_linear f hP (n+1)
    refine ⟨-u, by simp [hu], ?_⟩
    rw [negSucc_zsmul, z_neg_of_map_eq_zero f (by simp [hP]), h, mul_neg]

end

variable [IsLocalRing A] [E.Smooth A]

theorem associated_z_zsmul (P : E.Proj A) (hP : ¬ IsUnit P.z)
    {n : ℤ} (hn : IsUnit (n : A)) : Associated (n • P).z P.z := by
  have h : P.map (IsLocalRing.residue A) = 0 := by
    have := P.map_z (IsLocalRing.residue A)
    have hz : IsLocalRing.residue A P.z = 0 := by
      rwa [← not_ne_iff, IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [hz, Proj.factor_eq_one_of_local] at this
    simpa using this.symm
  obtain ⟨u,hu,he⟩ := z_zsmul_linear _ h n
  have hunit : IsUnit u := isUnit_of_map_unit (IsLocalRing.residue A) u (by
    simpa [hu] using hn.map (IsLocalRing.residue A))
  exact Associated.symm ⟨hunit.unit, he.symm⟩

variable (E A)

@[simp] theorem coeff_one_arc_zsmul (n : ℤ) :
    coeff 1 (n • E.arc A).z = n := by
  obtain ⟨u,hu,he⟩ := z_zsmul_linear _ (E.map_constantCoeff_arc A) n
  rw [he, arc_z]
  simpa using hu

@[simp] theorem coeff_one_arc_nsmul (n : ℕ) :
    coeff 1 (n • E.arc A).z = n := by simpa using E.coeff_one_arc_zsmul A n

end OAI.NumberTheory.BSD.RADCOM.Curve
