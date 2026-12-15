module
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import OAI.NumberTheory.Beal.Klein.GeometryFibre

/-!
## Reduction at a valuation

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open IsLocalRing

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

@[expose] def size (x : Vec ℝ) := max (ν x.x) (max (ν x.y) (ν x.z))

lemma valCast (n : ℤ) : ν (n:ℝ) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (intCast_mem V n)

lemma size_le {x : Vec ℝ} {s : V.ValueGroup} :
    size V x ≤ s ↔ ν x.x ≤ s ∧ ν x.y ≤ s ∧ ν x.z ≤ s := by
  simp [size]

lemma size_lt {x : Vec ℝ} {s : V.ValueGroup} :
    size V x < s ↔ ν x.x < s ∧ ν x.y < s ∧ ν x.z < s := by
  simp [size]

lemma size_scale (s : ℝ) (x : Vec ℝ) : size V (x.scale s) = ν s * size V x := by
  simp [size, mul_max]

lemma size_data_scale {s : ℝ} (hs : ν s ≤ 1) (x : Vec ℝ) :
    size V (data (x.scale s)) ≤ ν s * size V (data x) := by
  simp only [size, data, K_scale, h_scale, T_scale, map_mul, map_pow, mul_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  all_goals
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hs (by decide)) zero_le

lemma size_add {x y : Vec ℝ} (hx : size V x ≤ 1) (hy : size V y ≤ 1) :
    size V (x+y) ≤ 1 := by
  rw [size_le] at *
  exact ⟨(V.valuation.map_add ..).trans (max_le hx.1 hy.1),
    (V.valuation.map_add ..).trans (max_le hx.2.1 hy.2.1),
    (V.valuation.map_add ..).trans (max_le hx.2.2 hy.2.2)⟩

lemma res_zero (a : V) :
    IsLocalRing.residue V a = 0 ↔ ν (V.subtype a) < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

lemma size_in {x : Vec ℝ} :
    size V x ≤ 1 ↔ ∃ x' : Vec V, x'.map V.subtype = x := by
  rw [size_le]
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨⟨_, (V.valuation_le_one_iff _).mp hx⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hy⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hz⟩⟩, rfl⟩
  · rintro ⟨x',rfl⟩
    exact ⟨V.valuation_le_one x'.x, V.valuation_le_one x'.y, V.valuation_le_one x'.z⟩

lemma size_res (x : Vec V) :
    x.map (IsLocalRing.residue V) = 0 ↔ size V (x.map V.subtype) < 1 := by
  simp only [Vec.ext_iff, Vec.map_x, Vec.map_y, Vec.map_z, Vec.zero_x, Vec.zero_y, Vec.zero_z,
    size_lt, res_zero]

lemma size_data {x : Vec ℝ} (hx : size V x ≤ 1) : size V (data x) ≤ 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx
  rw [← map_data]
  exact (size_in V).mpr ⟨data x', rfl⟩

lemma res_data (x : Vec V) :
    data (x.map (IsLocalRing.residue V)) = 0 ↔ size V (data (x.map V.subtype)) < 1 := by
  rw [← map_data, size_res, map_data]

lemma unit_coords {x : Vec ℝ} (hx : size V x = 1) (hd : size V (data x) < 1) :
    ν x.x = 1 ∧ ν x.y = 1 ∧ ν x.z = 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx.le
  have hn := nonzero_coords ((res_data V x').mpr hd)
    (mt (size_res V x').mp (not_lt.mpr hx.ge))
  have eq (a : V) (ha : IsLocalRing.residue V a ≠ 0) : ν (V.subtype a) = 1 :=
    le_antisymm (V.valuation_le_one a) (le_of_not_gt (mt (res_zero V a).mpr ha))
  exact ⟨eq _ hn.1, eq _ hn.2.1, eq _ hn.2.2⟩

lemma val_cubic {a b c r : ℝ} (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (h : ν (cubic a b c r) ≤ 1) : ν r ≤ 1 := by
  by_contra! hn
  have h3 : 1 < ν r ^ 3 := one_lt_pow₀ hn (by decide)
  have h1 : ν (a*r^2) < ν r ^ 3 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (pow_lt_pow_right₀ hn (by decide))
  have h2 : ν (b*r) < ν r ^ 3 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hb).trans_lt
      (by simpa only [pow_one] using pow_lt_pow_right₀ hn (by decide : 1 < 3))
  rw [cubic, add_assoc, add_assoc, V.valuation.map_add_eq_of_lt_left, map_pow] at h
  · exact h3.not_ge h
  · rw [map_pow]
    exact (V.valuation.map_add ..).trans_lt (max_lt h1
      ((V.valuation.map_add ..).trans_lt (max_lt h2 (hc.trans_lt h3))))

lemma val_P {P : ℝ} (hP : P^3 = 7) : ν P ≤ 1 := by
  by_contra! hn
  have h := one_lt_pow₀ hn (by decide : 3 ≠ 0)
  rw [← map_pow, hP] at h
  exact h.not_ge (by simp)

lemma res_bezout {P E r : ℝ} (hP : P^3 = 7) (hE : ν E < 1)
    (hH : ν (Hbar P r E) < 1) (hS : ν (Sbar P r E) < 1) : False := by
  have hp := val_P V hP
  have hp' : P ∈ V := (V.valuation_le_one_iff _).mp hp
  have he' : E ∈ V := (V.valuation_le_one_iff _).mp hE.le
  have hr : ν r ≤ 1 := by
    unfold Hbar at hH
    refine val_cubic V ?_ ?_ ?_ hH.le
    all_goals
      rw [V.valuation_le_one_iff]
      repeat' first
        | assumption
        | apply sub_mem
        | apply add_mem
        | apply mul_mem
        | apply pow_mem
        | exact one_mem _
        | exact ofNat_mem _ _
  let p : V := ⟨P, hp'⟩
  let e : V := ⟨E, he'⟩
  let r' : V := ⟨r, (V.valuation_le_one_iff _).mp hr⟩
  let f := IsLocalRing.residue V
  have hp3 : p^3 = 7 := V.subtype_injective (by rwa [map_pow, map_ofNat])
  have he : f e = 0 := (res_zero V _).mpr hE
  obtain ⟨a, b, hab⟩ := bezout (f p) (f r') (by rw [← map_pow, hp3, map_ofNat])
  have hh : f (Hbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Hbar]; exact hH)
  have hs : f (Sbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Sbar]; exact hS)
  rw [map_Hbar, he] at hh
  rw [map_Sbar, he] at hs
  simp [hh, hs] at hab

end OAI.NumberTheory.Beal.Klein.Geo
