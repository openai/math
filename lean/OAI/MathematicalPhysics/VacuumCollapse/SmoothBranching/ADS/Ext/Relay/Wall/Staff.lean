module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Tangent quantities

Derivatives of radius and vertical component and their absolute
and Lipschitz bounds, to use when studying sleeves near a point.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Staff

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

open scoped KSolve ZoomCalc.KGrow KArith

open Room.Zones (ray ray_eq ray_time dot_ray hol_ray)
open Hall (radius spatialPart)
open ZoomCalc.Cart ZoomCalc.BigZ
variable [Zoom]

theorem product {a b c d A D F G : K} (ha : |a| ≤ A) (hac : |a-c| ≤ F)
    (hbd : |b-d| ≤ G) (hd : |d| ≤ D) : |a*b-c*d| ≤ A*G + F*D := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by karith]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hac hd (abs_nonneg _) ((abs_nonneg _).trans hac))

/-! ## Geometry with radius -/

theorem radius_sq (x : K4) : radius x ^ 2 = spatialPart x ⬝ᵥ spatialPart x :=
  K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

theorem radius_nonneg (x : K4) : 0 ≤ radius x := K.sqrt_nonneg _

theorem le_radius (x : K4) (i : Fin 3) : |x i.succ| ≤ radius x := by
  apply le_of_sq_le_sq _ (radius_nonneg x)
  rw [sq_abs, sq, radius_sq]
  change spatialPart x i * spatialPart x i ≤ _
  exact Finset.single_le_sum (f := fun i => spatialPart x i * spatialPart x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

section

variable [GenericTheory]

private theorem sp (x : K4) : size (spatialPart x) ≤ radius x :=
  size_vector_le_iff.mpr (le_radius x)

private theorem squares (x y : K4) :
    |radius x ^ 2 - radius y ^ 2| ≤ 3 * (size (x-y) * (radius x + radius y)) := by
  have h : size (spatialPart x - spatialPart y) ≤ size (x-y) :=
    size_vector_le_iff.mpr fun i => abs_apply_le_size (x-y) i.succ
  have k := (size_add_le ..).trans (add_le_add (sp x) (sp y))
  have g := abs_dotProduct_le_of_le h k
  rw [Fintype.card_fin, Nat.cast_ofNat] at g
  rw [sub_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (spatialPart y) (spatialPart x),
    ← radius_sq, ← radius_sq] at g
  refine le_trans (le_of_eq ?_) g
  congr 1; karith

theorem radius_lip (x y : K4) : |radius x - radius y| ≤ 3 * size (x-y) := by
  rcases (add_nonneg (radius_nonneg x) (radius_nonneg y)).eq_or_lt with q|q
  · ksolve [q, radius_nonneg x, radius_nonneg y, size_nonneg (x-y)]
  rw [← mul_le_mul_iff_left₀ q, ← abs_of_pos q, ← abs_mul,
    abs_of_pos q]
  rw [show (radius x - radius y) * (radius x + radius y) = radius x ^ 2 - radius y ^ 2 by
    karith, mul_assoc]
  exact squares x y

end

theorem ray_coord (x : K4) (i : Fin 3) : ray x i.succ = x i.succ / radius x := by
  rw [div_eq_inv_mul, Room.Zones.ray, Pi.smul_apply, Fin.cons_succ]
  rfl

theorem ray_three (x : K4) : ray x 3 = x 3 / radius x :=
  ray_coord x 2

theorem ray_unit (x : K4) (i) : |ray x i| ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp [ray_time]
  | succ i =>
    rw [ray_coord, abs_div, abs_of_nonneg (radius_nonneg _)]
    exact div_le_one_of_le₀ (le_radius _ _) (radius_nonneg _)

section

variable [GenericTheory]

theorem size_ray (x : K4) : size (ray x) ≤ 1 :=
  size_vector_le_iff.mpr (ray_unit x)

variable {x y : K4}

omit [GenericTheory] in
/-- Difference of quotients with denominator at least one. -/
private theorem fraction {u v a b C D E : K} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : |u-v| ≤ C) (hd : |a-b| ≤ D) (he : |v/b| ≤ E) :
    |u/a-v/b| ≤ C + E*D := by
  have k : |u-v-v/b*(a-b)| ≤ C+E*D := by ksolve [hn,hd,he]
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  rw [show u/a-v/b = (u-v-v/b*(a-b))/a by field_simp; karith, abs_div]
  exact (div_le_self (abs_nonneg _) (ha.trans (le_abs_self _))).trans k

theorem ray_lip (hx : 1 ≤ radius x) (hy : 1 ≤ radius y) :
    size (ray x - ray y) ≤ 4 * size (x-y) := by
  apply size_vector_le_iff.mpr
  intro i
  rw [Pi.sub_apply]
  cases i using Fin.cases with
  | zero =>
    rw [ray_time, ray_time, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (size_nonneg _)
  | succ i =>
    rw [ray_coord, ray_coord]
    have m := ray_unit y i.succ
    rw [ray_coord] at m
    exact (fraction hx hy (abs_apply_le_size (x-y) i.succ) (radius_lip x y) m).trans_eq (by
      karith)

private theorem dr (x u : K4) : |ray x ⬝ᵥ u| ≤ 4 * size u := by
  simpa using abs_dotProduct_le_of_le (size_ray x) (le_refl (size u))

private theorem dr_lip (hx : 1 ≤ radius x) (hy : 1 ≤ radius y) (u : K4) :
    |ray x ⬝ᵥ u - ray y ⬝ᵥ u| ≤ 16 * size (x-y) * size u := by
  rw [← sub_dotProduct]
  refine (abs_dotProduct_le_of_le (ray_lip hx hy) le_rfl).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat]; karith

end

/-! ## Tangents -/

variable {x y : K4}

private theorem low (hx : 1 ≤ radius x) : Low 0 (radius x) := by
  kgrow [hx]

/-- Sign for the hemisphere adjustment. -/
def hand (x : K4) : K := if x 3 < 0 then -1 else 1

theorem hand_abs (x : K4) : |hand x| = 1 := by unfold hand; split <;> simp

private theorem hand_eq (hx : 0.1 ≤ |x 3|) (h : |x 3-y 3| < 0.1) :
    hand x = hand y := by
  have k : x 3 < 0 ↔ y 3 < 0 := by constructor <;> intro s <;> ksolve [s,hx,h]
  simp only [hand, k]

theorem zed_eq (x : K4) : zed x = hand x * ray x 3 := by
  rw [zed, ray_three, abs_div, abs_of_nonneg (radius_nonneg x)]
  unfold hand
  split
  · rename_i h
    rw [abs_of_neg h]; karith
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h), one_mul]

theorem zed_loc (hx : 0.1 ≤ |x 3|) :
    (fun y => hand x * ray y 3) =ᶠ[nhdsZ x] zed := by
  refine ⟨0, fun y hy => ?_⟩
  have k : High 0 (y 3 - x 3) := (mem_disc.mp hy).apply 3
  change _ * _ = zed y
  rw [zed_eq, hand_eq hx (y := y)]
  kgrow [k]

variable [AxK.Theory]

theorem hol_radius (hx : 1 ≤ radius x) : HolAt radius x :=
  ⟨0, AxK.hol_srad (low hx)⟩

theorem hol_R (h : Hall K) (hx : 1 ≤ radius x) : HolAt h.R x := by
  unfold Hall.R
  simp only [div_eq_mul_inv]
  exact ((hol_radius hx).sub (.const 3)).mul (.const _)

theorem hol_z (hx : 1 ≤ radius x) (hz : 0.1 ≤ |x 3|) : HolAt zed x := by
  have hr : HolAt ray x := ⟨_, hol_ray (low hx)⟩
  exact ((HolAt.const _).mul (hr.apply 3)).congr (zed_loc hz)

variable [ArcTheory]

theorem dif_r (hx : 1 ≤ radius x) (u : K4) :
    HasDifZ radius x u (ray x ⬝ᵥ u) :=
  ((hol_radius hx).hasDifZ u).congr_value (by
    rw [ray_eq]
    exact AxK.difZ_srad (zero_lt_one.trans_le hx) _)

theorem dR_eq (h : Hall K) (hx : 1 ≤ radius x) (u : K4) :
    dR h x u = (ray x ⬝ᵥ u) / h.s := by
  unfold dR
  unfold Hall.R
  simp only [div_eq_mul_inv]
  simpa using (((dif_r hx u).sub (.const 3)).mul (.const h.s⁻¹)).difZ

private def dnum (x u : K4) := u 3 - ray x 3 * (ray x ⬝ᵥ u)

theorem dif_ray (hx : 1 ≤ radius x) (u : K4) (i : Fin 3) :
    HasDifZ (fun y => ray y i.succ) x u
      ((u i.succ - ray x i.succ * (ray x ⬝ᵥ u)) / radius x) := by
  simp only [ray_coord]
  have h := (HasDifZ.id (x := x) (v := u)).apply i.succ
  refine (h.div (dif_r hx u) (zero_lt_one.trans_le hx).ne').congr_value ?_
  have hr := zero_lt_one.trans_le hx
  field_simp

theorem dz_eq (hx : 1 ≤ radius x) (hz : 0.1 ≤ |x 3|) (u : K4) :
    dz x u = hand x * ((u 3 - ray x 3 * (ray x ⬝ᵥ u)) / radius x) := by
  have r := dif_ray hx u 2
  have c := HasDifZ.const (x := x) (v := u) (hand x)
  exact ((c.mul r).congr (zed_loc hz)).difZ.trans (by simp)

theorem dR_ray (h : Hall K) (hx : 1 ≤ radius x) :
    dR h x (ray x) = h.s⁻¹ := by
  rw [dR_eq _ hx, dot_ray (zero_lt_one.trans_le hx), one_div]

theorem dz_ray (hx : 1 ≤ radius x) (hz : 0.1 ≤ |x 3|) :
    dz x (ray x) = 0 := by
  rw [dz_eq hx hz, dot_ray (zero_lt_one.trans_le hx)]
  simp

/-! ## Bounds -/

variable [GenericTheory]

theorem dR_bound {h : Hall K} (hs : 0 < h.s) (hx : 1 ≤ radius x) (u : K4) :
    |dR h x u| ≤ 4 * size u / h.s := by
  rw [dR_eq _ hx, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (dr x u) hs.le

theorem dR_lip {h : Hall K} (hs : 0 < h.s) (hx : 1 ≤ radius x) (hy : 1 ≤ radius y) (u : K4) :
    |dR h x u - dR h y u| ≤ 16 * size (x-y) * size u / h.s := by
  rw [dR_eq _ hx, dR_eq _ hy, ← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (dr_lip hx hy u) hs.le

theorem dz_bound (hx : 1 ≤ radius x) (hz : 0.1 ≤ |x 3|) (u : K4) :
    |dz x u| ≤ 5 * size u := by
  rw [dz_eq hx hz, abs_mul, hand_abs, one_mul]
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) (hx.trans (le_abs_self _))).trans (by
    ksolve [abs_apply_le_size u 3, ray_unit x 3, dr x u])

omit [ArcTheory] [AxK.Theory] in
private theorem dnum_lip (hx : 1 ≤ radius x) (hy : 1 ≤ radius y) (u : K4) :
    |dnum x u - dnum y u| ≤ 32 * size (x-y) * size u := by
  have k : |ray x 3 - ray y 3| ≤ 4 * size (x-y) :=
    (abs_apply_le_size (ray x - ray y) 3).trans (ray_lip hx hy)
  unfold dnum
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (product (ray_unit x 3) k (dr_lip hx hy u) (dr y u)).trans_eq (by karith)

theorem dz_lip (hx : 1 ≤ radius x) (hy : 1 ≤ radius y)
    (hz : 0.1 ≤ |x 3|) (hz' : 0.1 ≤ |y 3|) (u : K4) :
    |dz x u - dz y u| ≤ 100 * size (x-y) * size u := by
  rcases lt_or_ge (size (x-y)) 0.1 with s|s
  · have b := dz_bound hy hz' u
    rw [dz_eq hy hz', abs_mul, hand_abs, one_mul] at b
    rw [dz_eq hx hz, dz_eq hy hz', hand_eq hz
      (show |x 3 - y 3| < 0.1 from (abs_apply_le_size (x-y) 3).trans_lt s),
      ← mul_sub, abs_mul, hand_abs, one_mul]
    refine (fraction hx hy (dnum_lip hx hy u) (radius_lip x y) b).trans ?_
    karith [size_nonneg (x-y) * size_nonneg u]
  · ksolve [s, dz_bound hx hz u, dz_bound hy hz' u]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Staff
