module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Triple
public import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic

/-!
# Polar coordinates for apo cuts

Reading, writing and transformations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple
open Geographic
open scoped RealInnerProductSpace

variable {d d' : ℕ} {x v : V d}
variable {s : Split} {m : M} {z : Pt d}

lemma ray_fst (x v : V d) : (ray x v).1 = unitDir x := rfl
lemma ray_snd (x v : V d) : (ray x v).2 = ‖x‖ • orthoRem x v := rfl
lemma radial_fst (x v : V d) : (radial x v).1 = ‖x‖ := rfl
lemma radial_snd (x v : V d) : (radial x v).2 = ⟪unitDir x, v⟫ := rfl

lemma isRay_ray (hx : x ≠ 0) (v) : IsRay (ray x v) := by
  refine ⟨norm_unitDir hx, ?_⟩
  rw [ray_fst, ray_snd, real_inner_smul_right, inner_unitDir_orthoRem, mul_zero]

lemma norm_ray_snd (x v : V d) : ‖(ray x v).2‖ = ‖wedge x v‖ := by
  rw [ray_snd, norm_smul_of_nonneg (norm_nonneg _), norm_wedge_eq]

lemma wedge_ray (x v : V d) : wedge (ray x v).1 (ray x v).2 = wedge x v := by
  rw [ray_fst, ray_snd, map_smul, ← smul_apply, ← map_smul,
    norm_smul_unitDir, wedge_orthoRem]

lemma isRays_rays (ho : z.1.1 ≠ 0) (hi : z.1.2 ≠ 0) : IsRays (rays z) :=
  ⟨isRay_ray ho _, isRay_ray hi _⟩

lemma totalJ_rays (z : Pt d) : totalJ (rays z) = J z :=
  congrArg₂ (· + ·) (wedge_ray _ _) (wedge_ray _ _)

lemma radius_mul_radial (x v : V d) : ‖x‖ * (radial x v).2 = ⟪x, v⟫ := by
  rw [radial_snd, ← real_inner_smul_left, norm_smul_unitDir]

lemma radial_zero (h : ⟪x, v⟫ = 0) : (radial x v).2 = 0 := by
  rw [radial_snd, unitDir, real_inner_smul_left, h, mul_zero]

lemma ray_snd_of_orth (h : ⟪x, v⟫ = 0) : (ray x v).2 = ‖x‖ • v := by
  rw [ray_snd, orthoRem, ← radial_snd, radial_zero h, zero_smul, sub_zero]

lemma Split.IsApo.radial (h : s.IsApo m z) : (innerRad z).2 = 0 :=
  radial_zero h.stop

lemma Split.IsApo.momentum (h : s.IsApo m z) : (innerRay z).2 = ‖z.1.2‖ • z.2.2 :=
  ray_snd_of_orth h.stop

lemma pos_ray (x v : V d) : (radial x v).1 • (ray x v).1 = x :=
  norm_smul_unitDir x

lemma vel_ray (hx : x ≠ 0) (v) :
    (radial x v).2 • (ray x v).1 + (radial x v).1⁻¹ • (ray x v).2 = v := by
  rw [radial_snd, ray_fst, radial_fst, ray_snd, inv_smul_smul₀ (norm_ne_zero_iff.mpr hx),
    orthoRem, add_sub_cancel]

lemma apoState_rays (ho : z.1.1 ≠ 0) (hi : z.1.2 ≠ 0) (h : ⟪z.1.2, z.2.2⟫ = 0) :
    apoState (rays z) (outerRad z) ‖z.1.2‖ = z := by
  have hvel := vel_ray hi z.2.2
  rw [radial_zero h, zero_smul, zero_add] at hvel
  exact Prod.ext (Prod.ext (pos_ray _ _) (pos_ray _ _)) (Prod.ext (vel_ray ho _) hvel)

/-! ### Reading -/

variable {r : ℝ} {a : Ray d} {A : Rays d}

lemma radial_of_ray (hr : 0 < r) (ha : IsRay a) (p : ℝ) :
    radial (r • a.1) (p • a.1 + r⁻¹ • a.2) = (r, p) := by
  rw [radial, unitDir_smul hr, unitDir_eq_self ha.1, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, ha.2, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    norm_smul_of_nonneg hr.le, ha.1, one_pow, mul_one, mul_one]

lemma ray_of_ray (hr : 0 < r) (ha : IsRay a) (p : ℝ) :
    ray (r • a.1) (p • a.1 + r⁻¹ • a.2) = a := by
  rw [ray, ← radial_snd, radial_of_ray hr ha, unitDir_smul hr,
    unitDir_eq_self ha.1, add_sub_cancel_left, norm_smul_of_nonneg hr.le, ha.1, mul_one,
    smul_inv_smul₀ hr.ne']

lemma radial_of_tan (hr : 0 < r) (ha : IsRay a) :
    radial (r • a.1) (r⁻¹ • a.2) = (r, 0) := by
  simpa only [zero_smul, zero_add] using radial_of_ray hr ha 0

lemma ray_of_tan (hr : 0 < r) (ha : IsRay a) :
    ray (r • a.1) (r⁻¹ • a.2) = a := by
  simpa only [zero_smul, zero_add] using ray_of_ray hr ha 0

lemma outerRad_apoState (h : IsRays A) {rp : Pair} (hr : 0 < rp.1) (ρ : ℝ) :
    outerRad (apoState A rp ρ) = rp :=
  radial_of_ray hr h.1 _

lemma innerRad_apoState (h : IsRays A) (rp) {ρ : ℝ} (hρ : 0 < ρ) :
    innerRad (apoState A rp ρ) = (ρ, 0) :=
  radial_of_tan hρ h.2

lemma rays_apoState (h : IsRays A) {rp : Pair} (hr : 0 < rp.1) {ρ : ℝ} (hρ : 0 < ρ) :
    rays (apoState A rp ρ) = A :=
  Prod.ext (ray_of_ray hr h.1 _) (ray_of_tan hρ h.2)

lemma apoState_orth (h : IsRays A) (rp) (ρ : ℝ) :
    ⟪(apoState A rp ρ).1.2, (apoState A rp ρ).2.2⟫ = 0 := by
  change ⟪ρ • A.2.1, ρ⁻¹ • A.2.2⟫ = 0
  rw [real_inner_smul_left, real_inner_smul_right, h.2.2, mul_zero, mul_zero]

/-! ### Map -/

section map
variable {f : V d →L[ℝ] V d'} (hf : ∀ x, ‖f x‖ = ‖x‖)

lemma apoState_map (f : V d →L[ℝ] V d') (A : Rays d) (rp ρ) :
    apoState (mapRays f A) rp ρ = mapPt f (apoState A rp ρ) :=
  Prod.ext (Prod.ext (map_smul f _ _).symm (map_smul f _ _).symm)
    (Prod.ext ((map_add f _ _).trans
      (congrArg₂ (· + ·) (map_smul f _ _) (map_smul f _ _))).symm
      (map_smul f _ _).symm)

include hf

lemma inner_map_map (x y : V d) : ⟪f x, f y⟫ = ⟪x, y⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, hf]

lemma unitDir_map (x : V d) : unitDir (f x) = f (unitDir x) := by
  rw [unitDir, hf, unitDir, map_smul]

lemma radial_map (x v : V d) : radial (f x) (f v) = radial x v := by
  rw [radial, hf, unitDir_map hf, inner_map_map hf, radial]

lemma ray_map (x v : V d) : ray (f x) (f v) = mapRay f (ray x v) := by
  simp only [ray, hf, unitDir_map hf, inner_map_map hf, mapRay_apply, map_smul, map_sub]

lemma outerRad_mapPt (z : Pt d) : outerRad (mapPt f z) = outerRad z :=
  radial_map hf _ _

lemma outerRay_mapPt (z : Pt d) : outerRay (mapPt f z) = mapRay f (outerRay z) :=
  ray_map hf _ _

lemma innerRad_mapPt (z : Pt d) : innerRad (mapPt f z) = innerRad z :=
  radial_map hf _ _

lemma innerRay_mapPt (z : Pt d) : innerRay (mapPt f z) = mapRay f (innerRay z) :=
  ray_map hf _ _

lemma rays_mapPt (z : Pt d) : rays (mapPt f z) = mapRays f (rays z) :=
  Prod.ext (outerRay_mapPt hf z) (innerRay_mapPt hf z)
end map

/-! ### Time reversal -/

lemma radial_neg_right (x v : V d) :
    radial x (-v) = ((radial x v).1, -(radial x v).2) :=
  Prod.ext rfl (inner_neg_right _ _)

lemma ray_neg_right (x v : V d) : ray x (-v) = revRay d (ray x v) := by
  refine Prod.ext rfl ?_
  change (ray x (-v)).2 = -(ray x v).2
  rw [ray_snd, ray_snd, orthoRem, orthoRem, inner_neg_right, neg_smul, neg_sub_neg,
    ← neg_sub v, smul_neg]

lemma outerRad_rev (z : Pt d) :
    outerRad (rev d z) = ((outerRad z).1, -(outerRad z).2) :=
  radial_neg_right _ _

lemma outerRay_rev (z : Pt d) :
    outerRay (rev d z) = revRay d (outerRay z) :=
  ray_neg_right _ _

lemma innerRad_rev (z : Pt d) :
    innerRad (rev d z) = ((innerRad z).1, -(innerRad z).2) :=
  radial_neg_right _ _

lemma innerRay_rev (z : Pt d) :
    innerRay (rev d z) = revRay d (innerRay z) :=
  ray_neg_right _ _

lemma rays_rev (z : Pt d) : rays (rev d z) = revRays d (rays z) :=
  Prod.ext (outerRay_rev z) (innerRay_rev z)

lemma Split.IsApo.reverse (h : s.IsApo m z) : s.IsApo m (rev d z) := by
  refine ⟨h.dom, ?_, ?_⟩
  · change ⟪z.1.2, -z.2.2⟫ = 0
    rw [inner_neg_right, h.stop, neg_zero]
  · change ⟪-z.2.2, -z.2.2⟫ + _ < 0
    rw [inner_neg_left, inner_neg_right, neg_neg]
    exact h.strict

/-! ### Scaling -/

variable {s₁ : ℝ}

lemma radial_smul (h : 0 < s₁) (s₂ : ℝ) (x v : V d) :
    radial (s₁ • x) (s₂ • v) = (s₁ * (radial x v).1, s₂ * (radial x v).2) := by
  rw [radial, norm_smul_of_nonneg h.le, unitDir_smul h, real_inner_smul_right]
  rfl

lemma ray_smul (h : 0 < s₁) (s₂ : ℝ) (x v : V d) :
    ray (s₁ • x) (s₂ • v) = scaleRay d (s₁ * s₂) (ray x v) := by
  refine Prod.ext (unitDir_smul h _) ?_
  change (ray (s₁ • x) (s₂ • v)).2 = (s₁ * s₂) • (ray x v).2
  have hh : orthoRem (s₁ • x) v = orthoRem x v := by
    rw [orthoRem, unitDir_smul h, orthoRem]
  rw [ray_snd, orthoRem_smul_right, hh, norm_smul_of_nonneg h.le, ray_snd, smul_smul,
    smul_smul, mul_right_comm]

lemma outerRad_scale (h : 0 < s₁) (s₂ : ℝ) (z : Pt d) :
    outerRad (scale s₁ s₂ z) = (s₁ * (outerRad z).1, s₂ * (outerRad z).2) :=
  radial_smul h _ _ _

lemma outerRay_scale (h : 0 < s₁) (s₂ : ℝ) (z : Pt d) :
    outerRay (scale s₁ s₂ z) = scaleRay d (s₁ * s₂) (outerRay z) :=
  ray_smul h _ _ _

lemma innerRad_scale (h : 0 < s₁) (s₂ : ℝ) (z : Pt d) :
    innerRad (scale s₁ s₂ z) = (s₁ * (innerRad z).1, s₂ * (innerRad z).2) :=
  radial_smul h _ _ _

lemma innerRay_scale (h : 0 < s₁) (s₂ : ℝ) (z : Pt d) :
    innerRay (scale s₁ s₂ z) = scaleRay d (s₁ * s₂) (innerRay z) :=
  ray_smul h _ _ _

lemma rays_scale (h : 0 < s₁) (s₂ : ℝ) (z : Pt d) :
    rays (scale s₁ s₂ z) = scaleRays d (s₁ * s₂) (rays z) :=
  Prod.ext (outerRay_scale h s₂ z) (innerRay_scale h s₂ z)

namespace Split

lemma isApo_iff :
    s.IsApo m z ↔ z ∈ s.dom m ∧ ⟪z.1.2, z.2.2⟫ = 0 ∧
      ⟪z.2.2, z.2.2⟫ + ⟪z.1.2, (s.accel m z.1).2⟫ < 0 :=
  ⟨fun h => ⟨h.dom, h.stop, h.strict⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma isApo_rev_iff : s.IsApo m (rev d z) ↔ s.IsApo m z :=
  ⟨fun h => by simpa only [rev_rev] using h.reverse, IsApo.reverse⟩

variable {f : V d →L[ℝ] V d'}

lemma isApo_map_iff (hf : ∀ x, ‖f x‖ = ‖x‖) :
    s.IsApo m (mapPt f z) ↔ s.IsApo m z := by
  rw [isApo_iff, isApo_iff, mapPt_mem_dom s m hf, mapPt_apply]
  dsimp only
  rw [accel_mapQ s m hf]
  simp only [mapQ_apply, inner_map_map hf]

lemma IsApo.map (h : s.IsApo m z) (hf : ∀ x, ‖f x‖ = ‖x‖) : s.IsApo m (mapPt f z) :=
  (isApo_map_iff hf).mpr h

end Split

end OAI.MathematicalPhysics.NewtonianGravity.Triple
