module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.V
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Group
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GeoBound

/-!
# Integral point lifts; model metrics at good places
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open IsLocalRing

variable {p : Nat.Primes}

theorem Good.smooth_V {E : Curve} (hp : E.Good p)
    {K : Type} [Field K] (v : AV K (some p)) : E.Smooth v.V := by
  have h (m : ℕ) (hm : 0 < m) (hm' : m < 5) : IsUnit (m : v.V) :=
    (v.V_nat_unit _).mpr (Nat.not_dvd_of_pos_of_lt hm (hm'.trans_le hp.1))
  exact ⟨by simpa using h 2 (by decide) (by decide),
    by simpa using h 3 (by decide) (by decide),
    (v.V_int_unit _).mpr hp.2⟩

variable (E : Curve) (v : Abs (some p))

/-- Lift a point to the standard model over the valuation ring. -/
def liftV : E.Point KB ≃ E.Proj v.V :=
  (E.project KB).toEquiv.trans
    (Equiv.ofBijective _ (Proj.map_val_bijective _)).symm

theorem map_liftV (P : E.Point KB) :
    (E.liftV v P).map v.V.subtype = P.toProj :=
  (Equiv.ofBijective _ (Proj.map_val_bijective _)).apply_symm_apply _

@[simp] theorem liftV_zero : E.liftV v 0 = 0 :=
  (Proj.map_val_bijective _).injective (by rw [map_liftV]; simp)

section
variable [E.Smooth v.V]

theorem liftV_add (P Q) : E.liftV v (P+Q) = E.liftV v P + E.liftV v Q :=
  (Proj.map_val_bijective _).injective (by simp [map_liftV])

theorem liftV_sub (P Q) : E.liftV v (P-Q) = E.liftV v P - E.liftV v Q :=
  (Proj.map_val_bijective _).injective (by simp [map_liftV])

end

theorem liftV_z_ne {P} (hne : P ≠ 0) : (E.liftV v P).z ≠ 0 := by
  rwa [Ne, Proj.z_eq_zero, ← E.liftV_zero v, Equiv.apply_eq_iff_eq]

theorem int_xz (Q : E.Proj v.V) :
    max (v.abs Q.x) (v.abs Q.z ^ 2) = 1 := by
  apply le_antisymm
  · exact max_le (v.V_le _) (pow_le_one₀ (v.abs.nonneg _) (v.V_le _))
  · rcases Q.x_or_z with hx|hz
    · rw [(v.V_unit _).mp hx]; exact le_max_left ..
    · rw [(v.V_unit _).mp hz, one_pow]; exact le_max_right ..

section
variable (hp : E.Good p)
include hp

theorem abs_factor_liftV (P) :
    v.abs ((E.liftV v P).factor v.V.subtype) = E.greenV v P := by
  let Q := E.liftV v P
  have hu := E.int_xz v Q
  have hx := Q.map_x v.V.subtype
  have hz := Q.map_z v.V.subtype

  change max (v.abs (v.V.subtype Q.x)) (v.abs (v.V.subtype Q.z)^2) = 1 at hu
  rw [hx, hz, show Q.map v.V.subtype = _ from E.map_liftV v P, map_mul, map_mul,
    map_pow, mul_pow, ← max_mul_of_nonneg _ _ (sq_nonneg _), mul_comm] at hu
  have he := E.greenV_xz_good hp v P
  exact (sq_eq_sq₀ (v.abs.nonneg _) (E.greenV_pos v P).le).mp
    (mul_right_cancel₀ (right_ne_zero_of_mul (by rw [he]; exact one_ne_zero))
      (hu.trans he.symm))

theorem abs_z_liftV {P} (hne : P ≠ 0) :
    v.abs (E.liftV v P).z = Real.exp (-E.contact v P) := by
  rw [E.contact_good hp, neg_neg, Real.exp_log (E.greenV_pos ..)]
  have hz : P.toProj.z = 1 := by rw [← Point.affine_xy hne]; rfl
  change v.abs (v.V.subtype _) = _
  rw [Proj.map_z, map_liftV, hz, one_mul, E.abs_factor_liftV v hp]

theorem reduce_liftV_zero {P} (hne : P ≠ 0) :
    (E.liftV v P).map (residue v.V) = 0 ↔ 0 < E.contact v P := by
  have hz := (E.liftV v P).map_z (residue v.V)
  rw [Proj.factor_eq_one_of_local, Units.val_one, mul_one] at hz
  rw [← Proj.z_eq_zero, ← hz, v.V_residue_zero, E.abs_z_liftV v hp hne,
    Real.exp_lt_one_iff, neg_lt_zero]

theorem reduce_liftV_eq {P Q} (hne : P ≠ Q) :
    (E.liftV v P).map (residue v.V) = (E.liftV v Q).map (residue v.V) ↔
      0 < E.contact v (P-Q) := by
  have := hp.smooth_V v
  have := E.smooth_map (residue v.V)
  rw [← E.reduce_liftV_zero v hp (sub_ne_zero.mpr hne), E.liftV_sub, Proj.map_sub, sub_eq_zero]

end
end OAI.NumberTheory.BSD.RADCOM.Curve
