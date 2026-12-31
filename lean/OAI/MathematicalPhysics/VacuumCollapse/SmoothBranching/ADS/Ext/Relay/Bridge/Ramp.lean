module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Street
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Polar neighborhood estimates

Unwrapping an observer point. In particular we need this for
observers moving by small amounts from an existing pose. We give
rather explicit radii, fees and speed/angle bounds. As elsewhere
we work with the radial variable R = (r-3)/s.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KLinear

open Ultra Set ZoomCalc ZoomCalc.Cart KSolve

open AxK

variable [Zoom]

/-- Scaled polar coordinates, using the longitude near z. -/
def spool (h : Hall K) (z : K) (x : KV 4) :=
  vec4 (x 0) (longitude z x) (h.R x) (latitude x)

lemma R_eq (h : Hall K) (x) : h.R x = (srad x - 3) / h.s := rfl

lemma physical_spool {h : Hall K} (hs : h.s ≠ 0) (z x) :
    physical h.s (spool h z x) = polarInv z x := by
  ext i
  fin_cases i <;> try rfl
  change 3 + h.s * h.R x = srad x
  rw [R_eq, mul_div_cancel₀ _ hs, add_sub_cancel]

/-! ## Lipschitz estimates -/

private lemma hypot_leg {a b c : K} (hc : 0 ≤ c) (e : c ^ 2 = a ^ 2 + b ^ 2) :
    |a| ≤ c ∧ |b| ≤ c := by ksolve [hc,e]

private lemma hypot_lip {a b c x y z : K} (hc : 0 ≤ c) (e : c ^ 2 = a ^ 2 + b ^ 2)
    (hz : 0 ≤ z) (f : z ^ 2 = x ^ 2 + y ^ 2) :
    |c-z| ≤ |a-x| + |b-y| := by
  rcases (add_nonneg hc hz).eq_or_lt with h|h
  · klinear [h,hc,hz]
  rw [← mul_le_mul_iff_of_pos_right h, ← abs_of_pos h, ← abs_mul, abs_of_pos h,
    mul_comm (c-z), ← sq_sub_sq, e,f, add_sub_add_comm, sq_sub_sq, sq_sub_sq, add_mul (|a-x|)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by klinear [(hypot_leg hc e).1,(hypot_leg hz f).1]) (abs_nonneg _)
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by klinear [(hypot_leg hc e).2,(hypot_leg hz f).2]) (abs_nonneg _)

variable [AxK.Theory] [GenericTheory]

lemma cylrad_lip (x y : KV 4) : |cylrad x - cylrad y| ≤ 2 * size (x-y) := by
  rw [two_mul]
  exact (hypot_lip (cylrad_nonneg _) (cylrad_sq _) (cylrad_nonneg _) (cylrad_sq _)).trans
    (add_le_add (entry_sub ..) (entry_sub ..))

omit [GenericTheory] in
lemma last_le_radius (x : KV 4) : |x 3| ≤ srad x :=
  (hypot_leg (srad_nonneg _) (srad_sq' x)).2

lemma srad_lip (x y : KV 4) : |srad x - srad y| ≤ 3 * size (x-y) := by
  rw [show (3:K) = 2+1 by norm_num, add_mul, one_mul]
  exact (hypot_lip (srad_nonneg _) (srad_sq' _) (srad_nonneg _) (srad_sq' _)).trans
    (add_le_add (cylrad_lip ..) (entry_sub ..))

lemma R_lip {h : Hall K} (hs : 0 < h.s) (x y) :
    |h.R x - h.R y| ≤ 3 * size (x-y) / h.s := by
  rw [R_eq,R_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (srad_lip ..) hs.le

omit [AxK.Theory] in
lemma rot_lip (z : K) (x y : KV 4) :
    |rot z x 1 - rot z y 1| ≤ 2 * size (x-y) ∧
    |rot z x 2 - rot z y 2| ≤ 2 * size (x-y) := by
  simp only [rot,vec4_1, vec4_2]
  rw [sub_sub_sub_comm,add_sub_add_comm]
  simp only [← mul_sub]
  ksolve [entry_sub x y 1, entry_sub x y 2]

omit [AxK.Theory] [GenericTheory] in
private lemma quo {a b c d t : K} (hd : 0.1 ≤ d) (hb : 0.1 ≤ b)
    (hc : |c| ≤ 4) (h : |a-c| ≤ 2*t) (k : |b-d| ≤ 2*t) :
    |a/b - c/d| ≤ 1000 * t := by
  have dp : 0 < d := by klinear [hd]
  have bp : 0 < b := by klinear [hb]
  have p : |c/d| ≤ 40 := by
    rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
    klinear [hd,hc]
  have q : (a/b - c/d)*b = a-c - c/d * (b-d) := by
    rw [sub_mul,div_mul_cancel₀ _ (by klinear [hb]), mul_sub, div_mul_cancel₀ _ (by klinear [hd])]
    klinear
  have r : |(a/b - c/d)*b| ≤ 82*t := by
    rw [q]
    have w : |c/d * (b-d)| ≤ 40 * (2*t) := by
      rw [abs_mul]
      exact mul_le_mul p k (abs_nonneg _) (by norm_num)
    klinear [w,h]
  rw [abs_mul,abs_of_pos bp] at r
  klinear [(mul_le_mul_of_nonneg_left hb (abs_nonneg (a/b-c/d))).trans r]

/-! ## A branch of the longitude -/

lemma latitude_lip {x y : KV 4}
    (hx : 0.1 ≤ cylrad x) (hy : 0.1 ≤ cylrad y) (h : srad y ≤ 4) :
    |latitude x - latitude y| ≤ 1000 * size (x-y) :=
  (K.abs_arctan_sub_arctan_le ..).trans (quo hy hx
    ((last_le_radius _).trans h) (by klinear [entry_sub x y 3]) (cylrad_lip ..))

omit [GenericTheory] in
private lemma rot_le (z : K) (x : KV 4) :
    rot z x 1 ≤ cylrad x ∧ |rot z x 2| ≤ srad x := by
  have k := hypot_leg (cylrad_nonneg _) (cylrad_sq (rot z x))
  rw [cylrad_rot] at k
  exact ⟨(le_abs_self _).trans k.1,k.2.trans (cylrad_le _)⟩

lemma longitude_lip {x y : KV 4} {z}
    (hx : 0.1 ≤ rot (-z) x 1) (hy : 0.1 ≤ rot (-z) y 1) (h : srad y ≤ 4) :
    |longitude z x - longitude z y| ≤ 1000 * size (x-y) := by
  rw [longitude, longitude, add_sub_add_left_eq_sub]
  exact (K.abs_arctan_sub_arctan_le ..).trans (quo hy hx
    ((rot_le ..).2.trans h) (rot_lip ..).2 (rot_lip ..).1)

lemma polarInv_lip {x y : KV 4} {z}
    (hx : 0.1 ≤ rot (-z) x 1) (hy : 0.1 ≤ rot (-z) y 1) (h : srad y ≤ 4) :
    size (polarInv z x - polarInv z y) ≤ 1000 * size (x-y) := by
  apply by_entry_diffs
  intro i
  fin_cases i
  · exact (entry_sub x y 0).trans (by klinear [size_nonneg (x-y)])
  · exact longitude_lip hx hy h
  · exact (srad_lip x y).trans (by klinear [size_nonneg (x-y)])
  · exact latitude_lip (hx.trans (rot_le ..).1) (hy.trans (rot_le ..).1) h

/-! ## Regular points -/

/-- A good unwrapping of x; q is in scaled polar coordinates. -/
structure Spool (h : Hall K) (x q : KV 4) : Prop where
  small : h.s ∈ Ioc 0 1e-6
  cart_eq : cart h.s q = x
  radial : |q 2| ≤ 100
  band : |q 3| ≤ 1.5

namespace Spool

variable {h : Hall K} {x q : KV 4} (u : Spool h x q)
include u

section
open scoped ZoomCalc.KTrigBox
omit [GenericTheory]

omit [AxK.Theory] in
lemma range : physical h.s q 2 ∈ Icc 2.99 3.01 := by
  change (3 + h.s * q 2) ∈ _
  ktrigbox [show h.s ∈ Icc 0 1e-6 from ⟨u.small.1.le,u.small.2⟩, abs_le.mp u.radial]

omit [AxK.Theory] in
lemma patch : physical h.s q ∈ polarPatch (q 1) := by
  have := u.band
  exact ⟨⟨by klinear [u.range], this.trans_lt (by ktrigbox)⟩, by simp [physical]; ktrigbox⟩

lemma srad_eq : srad x = 3 + h.s * q 2 :=
  u.cart_eq ▸ srad_polar u.patch.1

lemma R_eq : h.R x = q 2 := by
  rw [Bridge.R_eq, u.srad_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ u.small.1.ne']

lemma srad_bounds : srad x ∈ Icc 2.99 3.01 := u.srad_eq.symm ▸ u.range

omit [AxK.Theory] in
lemma time : x 0 = q 0 := u.cart_eq ▸ rfl

lemma lat : latitude x = q 3 := u.cart_eq ▸ latitude_polar u.patch.1

lemma long : longitude (q 1) x = q 1 := u.cart_eq ▸ longitude_polar u.patch

lemma self : spool h (q 1) x = q := by
  rw [spool, u.time, u.long, u.R_eq, u.lat, vec4_eta]

lemma ahead : 0.2 ≤ rot (-(q 1)) x 1 := by
  rw [← u.cart_eq,cart,← polar_shiftZ,polar_eq,vec4_1]
  change _ ≤ physical h.s q 2 * (K.cos (q 3) * K.cos (q 1 + -(q 1)))
  rw [add_neg_cancel,K.cos_zero,mul_one]
  ktrigbox [u.range, abs_le.mp u.band]

lemma cyl : 0.2 ≤ cylrad x := u.ahead.trans (rot_le ..).1

lemma last : x 3 = srad x * K.sin (q 3) := by
  rw [u.srad_eq, ← u.cart_eq]
  rfl

end

section
variable {y : KV 4} (d : size (y-x) ≤ 0.001)
include d

lemma ahead_near : 0.1 ≤ rot (-(q 1)) y 1 := by
  klinear [(rot_lip (-(q 1)) y x).1, u.ahead, d]

lemma target : y ∈ polarTarget (q 1) :=
  lt_of_lt_of_le (by norm_num) (u.ahead_near d)

lemma cart_spool : cart h.s (spool h (q 1) y) = y := by
  rw [cart, physical_spool u.small.1.ne']
  exact polar_polarInv (u.target d)

lemma shift_lip (i) (hi : i ≠ 2) :
    |spool h (q 1) y i - q i| ≤ 1000 * size (y-x) := by
  have j := polarInv_lip (u.ahead_near d) (by klinear [u.ahead])
    (u.srad_bounds.2.trans (by norm_num))
  nth_rw 2 [← u.self]
  have k := (entry_sub _ _ i).trans j
  fin_cases i <;> first | exact k | contradiction

lemma lip :
    size (spool h (q 1) y - q) ≤ 3 * size (y-x) / h.s := by
  apply by_entry_diffs
  intro i
  rcases eq_or_ne i 2 with rfl|ne
  · change |h.R y - q 2| ≤ _
    rw [← u.R_eq]
    exact R_lip u.small.1 ..
  refine (u.shift_lip d i ne).trans ?_
  rw [le_div_iff₀ u.small.1, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by klinear [u.small]) (size_nonneg _)

end

omit [GenericTheory] in
lemma hol [ArcTheory] : Hol (spool h (q 1)) (disc 0 x) := by
  have l : Low 0 (rot (-(q 1)) x 1) :=
    (ExactPrice.real (c := 0.2) (by norm_num)).low.of_abs_le (by klinear [u.ahead])
  intro a ha h' i
  have p := hol_polarInv l ha h'
  rcases eq_or_ne i 2 with rfl|ne
  · change Arc (fun t => (srad (a t) - 3) / h.s)
    simp only [div_eq_mul_inv]
    exact ((p.apply 2).sub (.const _)).mul (.const _)
  have k := p.apply i
  fin_cases i <;> first | exact k | contradiction

omit u [AxK.Theory] in
private lemma close {y} (hy : y ∈ disc 0 x) : size (y-x) ≤ 0.001 := by
  have k := (high_size.mpr (show High 0 (y-x) from hy)).abs_lt
    (ExactPrice.real (c := 0.001) (by norm_num)).low
  klinear [k]

lemma disc_inv : EqOn (cart h.s ∘ spool h (q 1)) id (disc 0 x) :=
  fun _ d => u.cart_spool (close d)

end Spool

/-! ## Tangents -/

variable [ArcTheory]

omit [GenericTheory] in
lemma cart_dif (s q v) : HasDifZ (cart s) q v (tangent s q v) :=
  cart_tangent s q v

section
omit [AxK.Theory] [ArcTheory]

lemma polar_speed (q v : KV 4) (hr : |q 2| ≤ 4) :
    size ((polarJac q).mulVec v) ≤ max |v 0| (4 * |v 1| + |v 2| + 4 * |v 3|) := by
  have row {a b c : K} (h : |a| ≤ 4) (k : |b| ≤ 1) (l : |c| ≤ 4) :
      |vec4 0 a b c ⬝ᵥ v| ≤ max |v 0| (4 * |v 1| + |v 2| + 4 * |v 3|) := by
    apply le_trans _ (le_max_right ..)
    simp [dotProduct, Fin.sum_univ_four]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
      <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · exact mul_le_of_le_one_left (abs_nonneg _) k
    · exact mul_le_mul_of_nonneg_right l (abs_nonneg _)
  have m {a b c : K} (h : |a| ≤ c) (k : |b| ≤ 1) : |a*b| ≤ c := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) k).trans h
  have hn : |-(q 2)| ≤ 4 := by rwa [abs_neg]
  have X := K.abs_sin_le_one (q 1)
  have Y := K.abs_cos_le_one (q 1)
  have S := K.abs_sin_le_one (q 3)
  have C := K.abs_cos_le_one (q 3)
  apply by_entries
  intro i
  fin_cases i
  · simp [Matrix.mulVec, polarJac, dotProduct, Fin.sum_univ_four]
  · exact row (m (m hn C) X) (m C Y) (m (m hn S) Y)
  · exact row (m (m hr C) Y) (m C X) (m (m hn S) X)
  · exact row (a := 0) (by klinear) S (m hr C)

end

namespace Spool

variable {h : Hall K} {x q : KV 4} (u : Spool h x q)
include u

/-- Velocity in the scaled polar coordinates. -/
def vel (_ : Spool h x q) := difZ (spool h (q 1)) x

omit [GenericTheory] in
lemma holAt : HolAt (spool h (q 1)) x := ⟨_,u.hol⟩

lemma tangent_vel (v) : tangent h.s q (u.vel v) = v := by
  have c : Price 0 h.s := Price.one.of_abs_le (by klinear [u.small])
  have t : HasDifZ (cart h.s ∘ spool h (q 1)) x v (tangent h.s q (u.vel v)) := by
    have a := (u.holAt.hasDifZ v).comp (g:=cart h.s) ⟨_,cart_hol c _⟩
    rw [u.self, (cart_dif _ _ _).difZ] at a
    exact a
  exact (t.congr (g:=id) (mem_nhdsZ.mpr ⟨0,fun _ d => u.disc_inv d⟩)).uniq .id

lemma vel_tangent (v) : u.vel (tangent h.s q v) = v := by
  have r : Function.LeftInverse (tangent h.s q) u.vel := u.tangent_vel
  have w : Function.Surjective u.vel :=
    (LinearMap.injective_iff_surjective (f:=u.holAt.difZLinear)).mp r.injective
  obtain ⟨v,rfl⟩ := w v
  rw [tangent_vel]

omit [GenericTheory] in
lemma radial_vel (v) : u.vel v 2 = difZ h.R x v :=
  ((u.holAt.hasDifZ v).apply 2).difZ.symm

omit [GenericTheory] in
lemma latitude_vel (v) : u.vel v 3 = difZ latitude x v :=
  ((u.holAt.hasDifZ v).apply 3).difZ.symm

lemma vel_bound (v i) (hi : i ≠ 2) :
    |u.vel v i| ≤ 1000 * size v := by
  have w := Plate.Shape.lip_dif ((u.holAt.hasDifZ v).apply i)
    (d := 1000) (mem_nhdsZ.mpr ⟨0, fun y hy => by
      simpa only [mem_ofPred,u.self, size_k] using u.shift_lip (close hy) i hi⟩)
  simpa only [vel,size_k] using w

omit [AxK.Theory] [ArcTheory] in
lemma tangent_bound (v) :
    size (tangent h.s q v) ≤ max |v 0| (4*|v 1| + |h.s*v 2| + 4*|v 3|) :=
  polar_speed _ _ (by klinear [u.range])

omit [AxK.Theory] [ArcTheory] in
lemma tangent_speed (v) :
    size (tangent h.s q v) ≤ 10 * size (bodily h.s v) := by
  refine (polar_speed _ _ (by klinear [u.range])).trans ?_
  have w := entry (bodily h.s v)
  klinear [w 0,w 1,w 2,w 3]

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
