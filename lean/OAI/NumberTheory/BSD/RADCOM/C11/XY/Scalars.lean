module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.High
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.FiniteXY
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Coeff

/-! Scalar input for XY paths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

abbrev sx := Curve.aux.sx KB
abbrev sy := Curve.aux.sy KB
abbrev sz := Curve.aux.sz KB

abbrev tx := evalT sx
abbrev ty := evalT sy
abbrev tz := evalT sz

lemma sz_mem : sz ∈ theta.sects := Curve.aux.sz_mem KB
lemma sx_mem : sx ∈ (2 • theta).sects := Curve.aux.sx_mem KB
lemma sy_mem : sy ∈ (3 • theta).sects := Curve.aux.sy_mem KB

@[simp] lemma tx_zero : tx 0 = 1 := by simp [tx, evalT_apply, sx]
@[simp] lemma ty_zero : ty 0 = 1 := by simp [ty, evalT_apply, sy]
@[simp] lemma tz_zero : tz 0 = 0 := by simp [tz, evalT_apply, sz]

lemma tor_unit {t : Γ} (ht : t ≠ 0) : IsUnit (torpt t).z := by
  rw [isUnit_iff_ne_zero, Ne, Curve.Proj.z_eq_zero, ← torpt_zero, torpt_injective.eq_iff]
  exact ht

lemma tz_one {t : Γ} (ht : t ≠ 0) : tz t = 1 := (torpt t).z_eq_one (tor_unit ht)

lemma cubic {t : Γ} (ht : t ≠ 0) : ty t ^ 2 = tx t ^ 3 - tx t := by
  have h : Curve.aux.On (tx t) (ty t) := (torpt t).on (tor_unit ht)
  simpa [Curve.On, Curve.aux, sub_eq_add_neg] using h

lemma tx_neg (t : Γ) : tx (-t) = tx t := by
  change (torpt (-t)).x = _
  rw [torpt_neg, Curve.Proj.x_neg]
  rfl

lemma ty_neg {t : Γ} (ht : t ≠ 0) : ty (-t) = -ty t := by
  change (torpt (-t)).y = -(torpt t).y
  have h := (torpt t).yz_neg
  rwa [← torpt_neg, Curve.Proj.z_eq_one _ (tor_unit ht),
    Curve.Proj.z_eq_one _ (tor_unit (neg_ne_zero.mpr ht)), mul_one, mul_one] at h

lemma site_ext {t u : Γ} (ht : t ≠ 0) (hu : u ≠ 0)
    (hx : tx t = tx u) (hy : ty t = ty u) : t = u := by
  apply torpt_injective
  ext
  · exact hx
  · exact hy
  · exact (tz_one ht).trans (tz_one hu).symm

lemma rich :
    ∃ t u v, t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
      tx t = tx u ∧ ty t ≠ ty u ∧ tx t ≠ tx v := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ)
  obtain ⟨t, rfl⟩ := Γ.nsmul_surjective (n := 2) (by decide) a
  rw [two_smul] at ha
  have ht : t ≠ 0 := by rintro rfl; simp at ha
  have hu := neg_ne_zero.mpr ht
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({0,t,-t} : Finset Γ)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  refine ⟨t,-t,v,ht,hu,hv.1,(tx_neg t).symm,fun h => ?_,fun h => ?_⟩
  · exact ha (eq_neg_iff_add_eq_zero.mp (site_ext ht hu (tx_neg t).symm h))
  · have hs : ty v ^ 2 = ty t ^ 2 := by rw [cubic hv.1, cubic ht, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy|hy
    · exact hv.2.1 (site_ext hv.1 ht h.symm hy)
    · exact hv.2.2 (site_ext hv.1 hu (by rw [tx_neg,h]) (by rw [ty_neg ht,hy]))

lemma twist_theta (n : ℕ) : IsTwist (n • theta) n := by
  simpa using isTwist_theta.nsmul n

def ecBase [CodeFacts] : Base Γ KB where
  s := tz
  x := tx
  y := ty
  s0 := tz_zero
  x0 := tx_zero
  y0 := ty_zero
  s1 _ := tz_one
  cubic _ := cubic
  branches t ht := by
    by_cases h : ty t = 0
    · left
      refine ⟨h, ?_⟩
      have := cubic ht
      grind
    · right
      exact ⟨-t, neg_ne_zero.mpr ht, (tx_neg t).symm, by rw [ty_neg ht]; grind⟩
  rich := rich
  H d := code (d • theta)
  one_mem := by rw [zero_smul]; exact code_one
  s_mem := by rw [one_smul]; exact evalT_mem sz_mem
  x_mem := evalT_mem sx_mem
  y_mem := evalT_mem sy_mem
  mul_mem hg hh := by rw [add_smul]; exact code_mul hg hh
  boost n hn S := by
    obtain ⟨D,h,e,u,hu,hz⟩ := CodeFacts.code_boost (twist_theta n) (by omega) S
    exact ⟨D,by omega,e,u,hu,hz⟩

variable {A : Type} [CommRing A] [Algebra KB A]
local notation "Y" => Spec KB A
variable {z : Spec KB A ⟶ M}

lemma finite_neg (h : FiniteXY z) : FiniteXY (-z) := by
  intro _ p
  have hu : IsUnit ((-(z p)).z ^ 2) := by rw [Curve.Proj.z_neg_sq]; exact (h p).pow _
  exact (isUnit_pow_iff (by decide)).mp hu

lemma xcoord_neg : xcoord (-z) = xcoord z := by
  suffices (-z).comap sx = z.comap sx from congrArg Spec.coeff this
  exact Fn.ext _ _ fun p => Curve.Proj.x_neg _

lemma ycoord_neg (h : FiniteXY z) : ycoord (-z) = -ycoord z := by
  apply Spec.coord_injective KB A
  rw [map_neg, h.coord_y, (finite_neg h).coord_y]
  apply Fn.ext
  intro R p
  change (-(z p)).y = -(z p).y
  have e := (z p).yz_neg
  have hz : IsUnit (-(z p)).z := finite_neg h p
  rwa [Curve.Proj.z_eq_one _ (h p), Curve.Proj.z_eq_one _ hz,
    mul_one, mul_one] at e

def Avoids (z : Y ⟶ M) : Prop := ∀ r : Γ, FiniteXY (tor r + z)

lemma Avoids.finite (h : Avoids z) : FiniteXY z := by simpa using h 0

lemma Avoids.step (h : Avoids z) (t : Γ) : Avoids (tor t + z) := by
  intro r; rw [← add_assoc, ← tor_add]; apply h

open IsLocalRing in
lemma finite_field
    (h : ∀ (F : Type) [Field F] [Algebra KB F] (p : Y (LR.of KB F)), z p ≠ 0) :
    FiniteXY z := by
  intro R p
  let f := residue R
  let := (f.comp (algebraMap KB R)).toAlgebra
  let S := LR.of KB (ResidueField R)
  let g : R →ₐ[KB] S := ⟨f,fun _ => rfl⟩
  have hn := h _ ((Y).mapOne (R := R) (S := S) g p)
  rw [Hom.natural_one] at hn
  have hu : (Curve.Proj.map f (z p)).z ≠ 0 := (Curve.Proj.z_eq_zero _).not.mpr hn
  rw [← residue_ne_zero_iff_isUnit, Curve.Proj.map_z]
  exact mul_ne_zero hu (Units.ne_zero _)

lemma avoids_of_diff (h : FiniteXY z)
    (d : ∀ r, r ≠ 0 → IsUnit (algebraMap KB A (tx r) - xcoord z)) :
    Avoids z := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · simpa
  apply finite_field
  intro F _ _ p hz
  have he : tor r p = -(z p) := by
    let : Curve.aux.Smooth F := Curve.aux.smooth_map (algebraMap KB F)
    rw [eq_neg_iff_add_eq_zero]; exact hz
  have hu := (d r hr).map p
  rw [map_sub, AlgHom.commutes, h.eval_x] at hu
  have hx := (twist_theta 2).comap_tor (X := Y) sx_mem r
  have he' : (tor r p).x = algebraMap KB F (tx r) := congrArg (Fn.eval p) hx
  rw [← he', he, Curve.Proj.x_neg, sub_self] at hu
  exact hu.ne_zero rfl

end OAI.NumberTheory.BSD.RADCOM.C11.XY
