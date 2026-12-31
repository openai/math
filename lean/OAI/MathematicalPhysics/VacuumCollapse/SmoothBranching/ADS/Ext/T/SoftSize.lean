module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Positioning in the torus atlas

Length units
* x: compact ADM construction unit (reference mass)
* y: glide D
* Z: ring r
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block]
variable [Ridge]

def offsetZ (j : Center) : K := K.real (Ridge.offset j)

/-- The meridian center. -/
def loc (j : Center) : KV 2 := vec2 (DZ * offsetZ j) 0

/-- D units at center j → atlas. -/
def site (j : Center) (y : KV 2) : KV 2 := loc j + DZ • y

/-- Atlas → D units at j. -/
def unsit (j : Center) (x : KV 2) : KV 2 := DZ⁻¹ • (x - loc j)

/-- Z units (ring radius r) → atlas. -/
def place (j : Center) (Z : KV 2) : KV 2 :=
  loc j + rZ • Z

/-- Atlas → Z units. -/
def pinpoint (j : Center) (x : KV 2) : KV 2 :=
  rZ⁻¹ • (x - loc j)

variable (j : Center)

lemma unsit_place (Z : KV 2) :
    unsit j (place j Z) = εZ • Z := by
  rw [unsit, place, add_sub_cancel_left, smul_smul, rZ_eq,
    ← mul_assoc _ DZ, inv_mul_cancel₀ (mon_pos _).ne', one_mul]

lemma place_eq_site (Z : KV 2) :
    place j Z = site j (εZ • Z) := by
  rw [place, site, smul_smul, rZ_eq]

@[simp] lemma place_zero : place j 0 = loc j := by simp [place]
@[simp] lemma site_zero : site j 0 = loc j := by simp [site]
@[simp] lemma pinpoint_loc : pinpoint j (loc j) = 0 := by simp [pinpoint]
@[simp] lemma unsit_loc : unsit j (loc j) = 0 := by simp [unsit]

@[simp] lemma unsit_site (y : KV 2) : unsit j (site j y) = y := by
  rw [unsit, site, add_sub_cancel_left, inv_smul_smul₀ (mon_pos _).ne']

@[simp] lemma site_unsit (x : KV 2) : site j (unsit j x) = x := by
  rw [site, unsit, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]

@[simp] lemma pinpoint_place (Z : KV 2) : pinpoint j (place j Z) = Z := by
  rw [pinpoint, place, add_sub_cancel_left, inv_smul_smul₀ (mon_pos _).ne']

@[simp] lemma place_pinpoint (x : KV 2) : place j (pinpoint j x) = x := by
  rw [place, pinpoint, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]

lemma site_sub (x y : KV 2) : site j x - site j y =
    DZ • (x - y) := by simp [site, smul_sub]

lemma site_hol : Hol (site j) Set.univ :=
  (Hol.const _).add ((Hol.const _).smul .id)

lemma site_lifts : LiftsOn (site j) Set.univ :=
  (LiftsOn.const _).add ((LiftsOn.const _).smul .id)

lemma site_hasDifZ (x v : KV 2) : HasDifZ (site j) x v (DZ • v) := by
  simpa only [zero_add] using!
    (HasDifZ.const (loc j)).add ((HasDifZ.id (x := x) (v := v)).const_smul DZ)

lemma unsit_sub (x y : KV 2) : unsit j x - unsit j y =
    DZ⁻¹ • (x - y) := by simp [unsit, smul_sub]

lemma unsit_hol : Hol (unsit j) Set.univ :=
  (Hol.const _).smul (Hol.id.sub (.const _))

lemma unsit_lifts : LiftsOn (unsit j) Set.univ :=
  (LiftsOn.const _).smul (LiftsOn.id.sub (.const _))

lemma unsit_hasDifZ (x v : KV 2) : HasDifZ (unsit j) x v (DZ⁻¹ • v) := by
  simpa only [sub_zero] using!
    (HasDifZ.id.sub (HasDifZ.const (loc j)) (x := x) (v := v)).const_smul DZ⁻¹

lemma place_sub (x y : KV 2) : place j x - place j y =
    rZ • (x - y) := by simp [place, smul_sub]

lemma place_hol : Hol (place j) Set.univ :=
  (Hol.const _).add ((Hol.const _).smul .id)

lemma place_lifts : LiftsOn (place j) Set.univ :=
  (LiftsOn.const _).add ((LiftsOn.const _).smul .id)

lemma place_hasDifZ (x v : KV 2) : HasDifZ (place j) x v (rZ • v) := by
  simpa only [zero_add] using!
    (HasDifZ.const (loc j)).add ((HasDifZ.id (x := x) (v := v)).const_smul rZ)

lemma pinpoint_sub (x y : KV 2) : pinpoint j x - pinpoint j y =
    rZ⁻¹ • (x - y) := by simp [pinpoint, smul_sub]

lemma pinpoint_hol : Hol (pinpoint j) Set.univ :=
  (Hol.const _).smul (Hol.id.sub (.const _))

lemma pinpoint_lifts : LiftsOn (pinpoint j) Set.univ :=
  (LiftsOn.const _).smul (LiftsOn.id.sub (.const _))

lemma pinpoint_hasDifZ (x v : KV 2) : HasDifZ (pinpoint j) x v (rZ⁻¹ • v) := by
  simpa only [sub_zero] using!
    (HasDifZ.id.sub (HasDifZ.const (loc j)) (x := x) (v := v)).const_smul rZ⁻¹

lemma offsetZ_sh : Shadows (offsetZ j) (Ridge.offset j) := Shadows.real _

lemma loc_eq : loc j = DZ • vec2 (offsetZ j) 0 :=
  ext2 rfl (mul_zero DZ).symm

lemma loc_price : Price DVal (loc j) := by
  have : Price 0 (vec2 (offsetZ j) (0:K)) := by
    rw [price_pi_iff]
    intro i
    fin_cases i
    · exact (offsetZ_sh j).price
    · change Price 0 (0 : K)
      zprice []
  rw [loc_eq]; zprice [this]

lemma loc_sh : Shadows (loc j) 0 :=
  High.shadows (by zprice [loc_price j])

lemma site_price {y : KV 2} (hy : Price 0 y) : Price DVal (site j y) := by
  unfold site; zprice [hy, loc_price j]

lemma place_price {Z : KV 2} (hZ : Price 0 Z) :
    Price DVal (place j Z) := by
  unfold place; zprice [hZ, loc_price j]

lemma offsetZ_exact [Ridge.Valid] {j k : Center} (hne : j ≠ k) :
    ExactPrice 0 (offsetZ j - offsetZ k) :=
  ((offsetZ_sh j).sub (offsetZ_sh k)).exactPrice
    (sub_ne_zero.mpr (Ridge.Valid.separated.ne hne))

lemma loc_exact [Ridge.Valid] {j k : Center} (hne : j ≠ k) :
    ExactPrice DVal (loc j - loc k) := by
  have e : (loc j - loc k) 0 = DZ * (offsetZ j - offsetZ k) :=
    (mul_sub _ _ _).symm
  zprice [offsetZ_exact hne, e, loc_price j, loc_price k]

lemma site_disc (x : KV 2) (w : ℝ) :
    Set.MapsTo (site j) (disc w x) (disc (w + DVal) (site j x)) := by
  intro y h
  zprice [h, site_sub j y x]

lemma unsit_disc (x : KV 2) (w : ℝ) :
    Set.MapsTo (unsit j) (disc w x) (disc (w - DVal) (unsit j x)) := by
  intro y h
  zprice [h, unsit_sub j y x]

lemma place_disc (x : KV 2) (w : ℝ) :
    Set.MapsTo (place j) (disc w x) (disc (w + rVal) (place j x)) := by
  intro y h
  zprice [h, place_sub j y x]

lemma pinpoint_disc (x : KV 2) (w : ℝ) :
    Set.MapsTo (pinpoint j) (disc w x) (disc (w - rVal) (pinpoint j x)) := by
  intro y h
  zprice [h, pinpoint_sub j y x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
