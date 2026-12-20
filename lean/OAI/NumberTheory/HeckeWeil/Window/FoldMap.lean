module

public import OAI.NumberTheory.HeckeWeil.Window.ConePL
public import OAI.NumberTheory.HeckeWeil.Window.Rear

/-!
# Map physical momentum into the cone

Anisotropy, including the compact folded angle interval, comes from this map.
Its defect control enables us (over large background t D)
to transport product/subadditivity tests, by Lipschitz control on the defect
from adding first and then mapping (`multiply_test`).

The constants depend on each individual fold; "large" is inside the transverse
construction, not required uniformly in the final folding limit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Filter Prism

variable {r y : ℝ}

@[simp] lemma ray_zero (x : ℝ) : ray 0 x = 0 := by
  ext i; fin_cases i <;> simp [ray]

@[simp] lemma ray_hor (r x : ℝ) : ray r x 0 = r * x := rfl

@[simp] lemma ray_vert (r x : ℝ) : ray r x 1 = r := rfl

lemma smul_ray (a r x : ℝ) : a • ray r x = ray (a * r) x := by
  ext i; fin_cases i <;> simp [mul_assoc]

@[fun_prop] lemma continuous_ray : Continuous (Function.uncurry ray) := by
  unfold Function.uncurry ray
  fun_prop

namespace Cell

variable (c : Cell)

@[simp] lemma lift_hor : c.lift r y 0 = r * c.coord y := rfl

@[simp] lemma lift_vert : c.lift r y 1 = r := rfl

lemma tangent_apply (z) :
    c.tangent z = (z 0 - c.a * z 1) / c.b := rfl

lemma tangent_lift : c.tangent (c.lift r y) = r * y := by
  simp only [tangent_apply, lift_hor, lift_vert, coord, div_eq_iff c.slope]
  ring

end Cell

namespace Fold

variable (F : Fold)

@[simp] lemma fst_map (z) : (F.map z).1 = seg z := rfl

@[simp] lemma snd_map (z) : (F.map z).2 = F.Y z := rfl

lemma mem (z) : F.map z ∈ cone cell :=
  mem_cone_cell.mpr ⟨F.nonneg z, F.upper z⟩

@[fun_prop] lemma continuous_map : Continuous F.map :=
  seg_hp.continuous.prodMk F.regular.continuous

lemma map_smul (hr : 0 ≤ r) (z) : F.map (r • z) = r • F.map z :=
  Prod.ext (seg_hp.hom hr _) (F.regular.hom hr _)

lemma angle_mem (x) : F.angle x ∈ cell :=
  ⟨F.nonneg _, (F.upper _).trans (by simp [seg])⟩

@[fun_prop] lemma continuous_angle : Continuous F.angle :=
  F.regular.continuous.comp (continuous_ray.comp (continuous_const.prodMk continuous_id))

lemma map_ray (hr : 0 ≤ r) (x) : F.map (ray r x) = mom r (F.angle x) := by
  rw [show ray r x = r • ray 1 x by simp [smul_ray], F.map_smul hr]
  ext <;> simp [angle, seg]

lemma angle_coord (i) (hy : y ∈ cell) :
    F.angle ((F.chart i).coord y) = y := by
  exact (F.lifts i zero_le_one hy).trans (one_mul _)

lemma map_lift (i) (hr : 0 ≤ r) (hy : y ∈ cell) :
    F.map ((F.chart i).lift r y) = mom r y := by
  rw [Cell.lift, F.map_ray hr, F.angle_coord _ hy]

lemma map_zero_of_nonpos {z : Plane} (hz : z 1 ≤ 0) : F.map z = 0 :=
  norm_eq_zero.mp ((norm_of_cone (F.mem z)).trans (max_eq_right hz))

lemma map_defect (x y : Plane) :
    dist (F.map (x + y)) (F.map x + F.map y) ≤
      max 1 F.K * (F.D x + F.D y - F.D (x + y)) := by
  have nn : 0 ≤ F.D x + F.D y - F.D (x + y) := sub_nonneg.mpr (F.direction.add_le x y)
  simp only [Prod.dist_eq, fst_map, snd_map, Prod.fst_add, Prod.snd_add, Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (seg_add x y)), neg_sub,
      ← sub_sub (F.Y _) _ _, max_mul_of_nonneg _ _ nn, one_mul]
  exact max_le_max (F.direction.defect x y) (F.defect x y)

variable {f g h : Heat}

lemma unfoldFee_def (f z) : F.unfoldFee f z = energy f (F.map z) := rfl

lemma unfoldTap_def (g z) : F.unfoldTap g z = energy (rear g) (F.map z) := rfl

lemma unfoldTap_ray (g) (hr : 0 ≤ r) (x) :
    F.unfoldTap g (ray r x) = r * g (F.angle x) := by
  rw [unfoldTap_def, F.map_ray hr, energy_rear_mom]

lemma unfoldTap_lift (g) (i) (hr : 0 ≤ r) (hy : y ∈ cell) :
    F.unfoldTap g ((F.chart i).lift r y) = r * g y := by
  rw [unfoldTap_def, F.map_lift _ hr hy, energy_rear_mom]

lemma unfoldFee_ray (f) (hr : 0 ≤ r) (x) :
    F.unfoldFee f (ray r x) = r * f (-Real.log r, F.angle x) := by
  rw [unfoldFee_def, F.map_ray hr]
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  simp [energy, polar, hr'.ne']

lemma unfoldFee_lift (f) (i) (hr : 0 ≤ r) (hy : y ∈ cell) :
    F.unfoldFee f ((F.chart i).lift r y) = r * f (-Real.log r, y) := by
  rw [Cell.lift, F.unfoldFee_ray _ hr, F.angle_coord _ hy]

lemma unfoldFee_mono (hle : ∀ x ∈ region, f x ≤ g x) : F.unfoldFee f ≤ F.unfoldFee g :=
  fun z => energy_le hle (F.mem z)

@[simp] lemma unfoldFee_add (f g) :
    F.unfoldFee (f + g) = F.unfoldFee f + F.unfoldFee g := by ext; exact mul_add ..

@[simp] lemma unfoldFee_sub (f g) :
    F.unfoldFee (f - g) = F.unfoldFee f - F.unfoldFee g := by ext; exact mul_sub ..

@[simp] lemma unfoldFee_zero : F.unfoldFee 0 = 0 := by ext; exact mul_zero _

@[simp] lemma unfoldFee_smul (f) (t : ℝ) :
    F.unfoldFee (t • f) = t • F.unfoldFee f := by ext; exact mul_left_comm ..

@[simp] lemma unfoldFee_sup (f g) :
    F.unfoldFee (f ⊔ g) = F.unfoldFee f ⊔ F.unfoldFee g :=
  funext fun z => energy_sup f g (F.mem z)

@[simp] lemma unfoldTap_zero : F.unfoldTap 0 = 0 := F.unfoldFee_zero

lemma unfoldTap_const (t) : F.unfoldTap (fun _ => t) = t • seg := by ext; exact mul_comm ..

@[simp] lemma unfoldTap_add (f g) :
    F.unfoldTap (f + g) = F.unfoldTap f + F.unfoldTap g :=
  F.unfoldFee_add (rear f) (rear g)

@[simp] lemma unfoldTap_sub (f g) :
    F.unfoldTap (f - g) = F.unfoldTap f - F.unfoldTap g :=
  F.unfoldFee_sub (rear f) (rear g)

lemma unfoldTap_mono {f g} (hle : ∀ x ∈ cell, f x ≤ g x) : F.unfoldTap f ≤ F.unfoldTap g :=
  F.unfoldFee_mono (fun _ hx => hle _ (mem_region.mp hx))

lemma unfoldFee_pl (hf : ConePL (energy f)) : IsPL (F.unfoldFee f) := by
  obtain ⟨φ, h, h'⟩ := hf
  convert pl_plane h F.regular.pl seg_hp.pl using 1
  exact funext fun z => h' _ (F.mem z)

lemma multiply_test (hh : ConePL (energy h))
    (hle : ∀ x ∈ cone cell, ∀ y ∈ cone cell, energy h (x + y) ≤ energy f x + energy g y) :
    ∀ᶠ t : ℝ in atTop, ∀ x y : Plane,
      t * F.D (x + y) + F.unfoldFee h (x + y) ≤
        t * F.D x + F.unfoldFee f x + (t * F.D y + F.unfoldFee g y) := by
  obtain ⟨L, hL⟩ := hh.lipschitz
  filter_upwards [eventually_ge_atTop ((L : ℝ) * max 1 F.K)] with t ht x y
  have k := (hL.dist_le_mul _ (F.mem (x + y)) _
    (add_mem_cone_cell (F.mem x) (F.mem y))).trans
    (mul_le_mul_of_nonneg_left (F.map_defect x y) L.coe_nonneg)
  rw [← mul_assoc, Real.dist_eq] at k
  simp only [unfoldFee_def]
  linear_combination (le_abs_self _).trans k + hle _ (F.mem x) _ (F.mem y) +
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (F.direction.add_le x y))

end Fold
end OAI.NumberTheory.HeckeWeil.Win.Phys
