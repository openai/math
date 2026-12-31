module

public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Dilations in BT cones -/

noncomputable section

@[expose] public section

open OAI.NumberTheory.Langlands

namespace OAI.Geometry.Langlands

variable {X : Type*} [Lattice X] [MetricSpace X] [Zero X]
variable {r : ℝ}

section
variable [BTCone X]

lemma dilate_le_dilate_iff (hr : 0 < r) {x y : X} :
    dilate r x ≤ dilate r y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => BTCone.dilate_mono _ h⟩
  simpa [dilate_dilate _ (inv_nonneg.mpr hr.le) hr.le, hr.ne'] using
    BTCone.dilate_mono r⁻¹ h

/-- Positive dilations are order isomorphisms. -/
def dilateOrderIso (hr : 0 < r) : X ≃o X where
  toFun := dilate r
  invFun := dilate r⁻¹
  left_inv x := by simp [dilate_dilate _ (inv_nonneg.mpr hr.le) hr.le, hr.ne']
  right_inv x := by simp [dilate_dilate _ hr.le (inv_nonneg.mpr hr.le), hr.ne']
  map_rel_iff' := dilate_le_dilate_iff hr

lemma dilate_sup (x y : X) (r : ℝ) :
    dilate r (x ⊔ y) = dilate r x ⊔ dilate r y := by
  rcases le_or_gt r 0 with h | h
  · have (z : X) : dilate r z = 0 := by rw [← dilate_clamp,max_eq_right h,zero_dilate]
    simp [this]
  · exact (dilateOrderIso h).map_sup x y

lemma dilate_inf (x y : X) (r : ℝ) :
    dilate r (x ⊓ y) = dilate r x ⊓ dilate r y := by
  rcases le_or_gt r 0 with h | h
  · have (z : X) : dilate r z = 0 := by rw [← dilate_clamp,max_eq_right h,zero_dilate]
    simp [this]
  · exact (dilateOrderIso h).map_inf x y
end

variable [Ranked X] [BT X] [BTMetric X]

lemma pairing_shift (x y : X) (t : ℝ) :
    pairing (shift x t) y = pairing x y + t * (rk y - rk (0:X)) := by
  unfold pairing
  rw [BTMetric.dist_shift_left_sq, BTMetric.dist_shift_left_sq]
  ring

lemma pairing_shift_right (x y : X) (t : ℝ) :
    pairing x (shift y t) = pairing x y + t * (rk x - rk (0:X)) := by
  rw [pairing_comm, pairing_shift, pairing_comm]

section
variable [CAT0Cone X]

lemma rk_dilate (x : X) (hr : 0 ≤ r) :
    rk (dilate r x) - rk (0:X) = r * (rk x - rk (0:X)) := by
  simpa [pairing_shift_right] using pairing_dilate x (shift 0 1) hr

lemma dilate_shift (x : X) (hr : 0 ≤ r) (t : ℝ) :
    dilate r (shift x t) = shift (dilate r x) (r*t) := by
  apply eq_of_pairing_eq
  intro z
  rw [pairing_dilate _ _ hr, pairing_shift, pairing_shift, pairing_dilate _ _ hr]
  ring
end


variable [BTCone X]

lemma gap_dilate (x y : X) (hr : 0 ≤ r) :
    gap (dilate r x) (dilate r y) = r * gap x y := by
  unfold gap
  rw [← dilate_inf]
  linarith only [rk_dilate x hr, rk_dilate (x ⊓ y) hr]

lemma rdist_dilate (x y : X) (hr : 0 ≤ r) :
    rdist (dilate r x) (dilate r y) = r * rdist x y := by
  unfold rdist
  rw [gap_dilate _ _ hr, gap_dilate _ _ hr, mul_add]

omit [Ranked X] [BT X] [BTMetric X] in
private lemma factors (x : X) {s t : ℝ} (h : s ≤ t) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ dilate s x = interp 0 (dilate t x) r := by
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨0, le_rfl, zero_le_one, by
      rw [interp_zero,← dilate_clamp,max_eq_right hs,zero_dilate]⟩
  · have ht := hs.trans_le h
    have hr := div_nonneg hs.le ht.le
    have hr' := (div_le_one ht).mpr h
    exact ⟨s/t, hr, hr', by
      rw [interp_zero_left _ hr hr', dilate_dilate _ hr ht.le, div_mul_cancel₀ _ ht.ne']⟩

lemma monotone_dilate {x : X} (hx : 0 ≤ x) : Monotone (fun s => dilate s x) := by
  intro s t h
  obtain ⟨r,h₀,h₁,e⟩ := factors x h
  dsimp only
  rw [e]
  let y := dilate t x
  have hy : 0 ≤ y := by simpa using BTCone.dilate_mono t hx
  change interp 0 y r ≤ y
  apply inf_eq_left.mp
  apply eq_interp h₀ h₁
  · have := BTMetric.dist_inf_right_le (interp 0 y r) 0 y
    rwa [inf_eq_left.mpr hy, dist_interp_left _ _ h₀ h₁] at this
  · have := BTMetric.dist_inf_right_le (interp 0 y r) y y
    rwa [inf_idem, dist_interp_right _ _ h₀ h₁] at this

lemma antitone_dilate {x : X} (hx : x ≤ 0) : Antitone (fun s => dilate s x) := by
  intro s t h
  obtain ⟨r,h₀,h₁,e⟩ := factors x h
  dsimp only
  rw [e]
  let y := dilate t x
  have hy : y ≤ 0 := by simpa using BTCone.dilate_mono t hx
  change y ≤ interp 0 y r
  apply sup_eq_left.mp
  apply eq_interp h₀ h₁
  · have := BTMetric.dist_sup_right_le (interp 0 y r) 0 y
    rwa [sup_eq_left.mpr hy, dist_interp_left _ _ h₀ h₁] at this
  · have := BTMetric.dist_sup_right_le (interp 0 y r) y y
    rwa [sup_idem, dist_interp_right _ _ h₀ h₁] at this

end OAI.Geometry.Langlands

namespace OAI.Geometry.Langlands

variable {X : Type*} [Lattice X] [MetricSpace X] [Ranked X] [BT X] [BTMetric X]

/-- Sorting preserves midpoints: apply nonexpansiveness about the original
midpoint, and use that sorting preserves distance. -/
lemma interp_sup_inf [CAT0 X] (x y : X) :
    interp (x ⊔ y) (x ⊓ y) (1/2) = interp x y (1/2) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  have hsort := BTMetric.dist_sup_add_dist_inf x y (interp x y (1/2)) (interp x y (1/2))
  rw [sup_idem,inf_idem,dist_comm x,dist_comm y,dist_interp_left _ _ h h',
      dist_interp_right _ _ h h'] at hsort
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  refine (dist_interp_sq_le _ _ _ h h').trans ?_
  rw [BTMetric.dist_sup_inf]
  linarith

lemma dist_sup_zero_sq_add_dist_inf_zero_sq [Zero X] [CAT0Cone X] (x y : X) :
    dist (x ⊔ y) 0 ^ 2 + dist (x ⊓ y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 := by
  have h := flatTriangle_zero (x ⊔ y) (x ⊓ y) (1/2) (by norm_num) (by norm_num)
  rw [interp_sup_inf,BTMetric.dist_sup_inf,
      flatTriangle_zero x y _ (by norm_num) (by norm_num)] at h
  linarith

end OAI.Geometry.Langlands
