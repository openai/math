module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI

/-!
# Sensor factors as masks

We have exact Factor equalities. For sensors centered at 0, `Band.mask`
represents each band factor in any Page, profile a multiple of a tent.
To shift sensors to a point of Base, use `Obs.factor_shift`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory
open scoped NNReal RealInnerProductSpace

variable {K L Λ : Type} [Field K] [Field L]

/-- Unit-speed line through x in the direction e. -/
def Axis.track (e : Axis) (x : Point) (r : ℝ) : Point :=
  Space.map (· + r • e.val) x

@[simp] lemma Axis.track_zero (e : Axis) (x : Point) : e.track x 0 = x :=
  Space.ext (by simp [track]) rfl

lemma Axis.track_add (e : Axis) (x : Point) (r s : ℝ) :
    e.track x (r+s) = e.track (e.track x r) s :=
  Space.ext (by simp [track,add_smul,add_assoc]) rfl

def Axis.ray (e : Axis) : ℝ →ₗᵢ[ℝ] Plane :=
  rayIso (show ‖Base.plane e.val‖ = 1 from (Base.plane.norm_map _).trans e.property)

lemma Axis.adj_ray (e : Axis) (q : Plane) : adj e.ray q = horizontal e q :=
  (adj_rayIso ..).trans (horizontal_apply ..).symm

lemma Axis.track_place (e : Axis) (P : Page) (u : Plane) (r : ℝ) :
    e.track (P.place u) r = P.place (u + e.ray r) := by
  change _ = P.place (u + r • Base.plane _)
  rw [← map_smul, Pages.place_add_ofBase]
  rfl

lemma Axis.track_isometry (e : Axis) (x : Point) : Isometry (e.track x) := by
  obtain ⟨P,⟨u,rfl⟩,_⟩ := Pages.two x x
  apply Isometry.of_dist_eq
  intro a b
  rw [track_place, track_place, Pages.dist_place, dist_add_left, e.ray.dist_map]

namespace Band

variable (b : Band) (s : ℝ≥0)

def tent (r : ℝ) := min (r-b.a) (b.b-r)

@[fun_prop] lemma continuous_tent : Continuous b.tent := by unfold tent; fun_prop

@[simp] lemma tent_pos (r : ℝ) : 0 < b.tent r ↔ r ∈ b.range := by simp [tent,range]

@[simp] lemma tent_zero : b.tent 0 = -b.a := by
  unfold tent
  rw [zero_sub, sub_zero, min_eq_left]
  linarith [b.pos,b.pos_b]

lemma tent_grow {x : ℝ} (hx : x ∈ b.interval) (r : ℝ) :
    (b.grow x).tent r = b.tent r + x := by
  rw [tent, tent, b.grow_a hx, b.grow_b hx, ← min_add_add_right]
  congr 1 <;> ring

def lineMask : Mask ℝ Unit :=
  .tent (s, -(s:ℝ) * b.a) (-(s:ℝ), (s:ℝ) * b.b)

lemma lineMask_proper : (b.lineMask s).Proper := by
  rw [lineMask,Mask.tent_proper]
  rcases eq_or_ne s 0 with rfl | h
  · right; simp
  · left
    have h0 : 0 < (s:ℝ) := by positivity
    exact lt_trans (mul_neg_of_neg_of_pos (neg_neg_of_pos h0) b.pos) (mul_pos h0 b.pos_b)

lemma lineMask_profile (r : ℝ) :
    (b.lineMask s).profile r = s * b.tent r := by
  rw [lineMask,Mask.tent_profile,tent,mul_min_of_nonneg _ _ s.coe_nonneg]
  simp only [Pair.eval,Real.inner_apply]
  congr 1 <;> ring

lemma lineMask_beta (r : ℝ) :
    (b.lineMask s).beta r = s * max (2 * r - (b.a + b.b)) 0 := by
  rw [lineMask,Mask.tent_beta, posPart_def, mul_max_of_nonneg _ _ s.coe_nonneg, mul_zero]
  simp only [Pair.eval,Real.inner_apply]
  congr 1
  ring

lemma lineMask_base (t : Temp) : (b.lineMask s).base t = s * b.base t := by
  simp [base,Mask.base,lineMask_beta,integral_const_mul]

variable (e : Axis) (z : Λ → K)

lemma factor_eq_lineMask (p : Pose) (t : Temp) :
    b.factor e z p t = (b.lineMask p.size).fac t (e.track p.center) z := by
  rw [Mask.fac, lineMask_base, lineMask, Mask.raw_tent]
  simp only [factor,layout,Axis.track,Pose.atBase,neg_smul, smul_neg, neg_mul]
  rfl

lemma mapCoeff_factor (f : K →+* L) (p : Pose) (t : Temp) :
    Factor.mapCoeff f (b.factor e z p t) = b.factor e (f ∘ z) p t := by
  rw [factor_eq_lineMask, factor_eq_lineMask, Mask.mapCoeff_fac]
  rfl

/-- Plane mask centered at 0. -/
def mask : Mask Plane Unit := (b.lineMask s).map (Pair.mapX e.ray)

lemma mask_proper : (b.mask s e).Proper := (b.lineMask_proper s).mapX _

lemma mask_profile (q : Plane) :
    (b.mask s e).profile q = s * b.tent (horizontal e q) := by
  rw [mask,Mask.profile_mapX,Axis.adj_ray,lineMask_profile]

lemma factor_eq_mask (P : Page) (t : Temp) :
    b.factor e z ⟨0,s⟩ t = (b.mask s e).fac t P.place z := by
  have tr : e.track 0 = fun r => P.place (e.ray r) := by
    funext r
    simpa using e.track_place P 0 r
  rw [factor_eq_lineMask, mask, Mask.fac_mapX (hp:=b.lineMask_proper s) (ht:=by positivity)]
  simp only [tr]

end Band

lemma Sensor.mapCoeff_factor {F : Type} [Field F] [NumberField F] [Places F] {A : Type}
    (d : Sensor F A) (f : F →+* K) (a : Λ → A) (s : ℝ≥0) (t : Temp) (P : Page) :
    Factor.mapCoeff f (d.factor a ⟨0,s⟩ t) =
      Factor.record 0 a *
      ∏ i, ((d.band i).mask s d.axis).fac t P.place (fun l => f (d.z i (a l))) := by
  simp only [factor, map_mul, map_prod, Factor.mapCoeff_record, Band.mapCoeff_factor]
  simp_rw [Band.factor_eq_mask (P:=P)]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
