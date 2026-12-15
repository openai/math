module
public import OAI.NumberTheory.Beal.Klein.GeometryChart
public import OAI.NumberTheory.Beal.Klein.Linear
import Mathlib.Tactic.LinearCombination

/-!
## Reduction identities

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

/-- Physical invariants as a polynomial map. -/
@[expose] def data {R : Type} [CommRing R] (v : Vec R) : Vec R := ⟨K v, h v, T v⟩

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma K_scale (s : R) (v : Vec R) : K (v.scale s) = s^4 * K v := by
  simp [K]
  ring

lemma h_scale (s : R) (v : Vec R) : h (v.scale s) = s^6 * h v := by
  simp [h]
  ring

lemma T_scale (s : R) (v : Vec R) : T (v.scale s) = s^14 * T v := by
  have hC : C (v.scale s) = (C v).scale (s^2) := by
    ext <;> simp [C, ofSymm] <;> ring
  have hG : G (v.scale s) = (G v).scale (s^5) := by
    ext <;> simp [G] <;> ring
  simp only [T, hC, hG, adj_scale, scale_mulVec, mulVec_scale, scale_dot, dot_scale]
  ring

attribute [local simp] map_ofNat

lemma map_data (f : R →+* R') (v : Vec R) : (data v).map f = data (v.map f) := by
  simp [data, K, h, T, G, C, adj, transpose, ofSymm, Vec.dot, mulVec, cross, Vec.map]

lemma map_det (f : R →+* R') (A : Mat R) : f A.det = (A.map f).det := by
  simp [det, Vec.dot, cross]

lemma map_Hbar (f : R →+* R') (P r E : R) :
    f (Hbar P r E) = Hbar (f P) (f r) (f E) := by
  simp [Hbar, cubic]

lemma map_Sbar (f : R →+* R') (P r E : R) :
    f (Sbar P r E) = Sbar (f P) (f r) (f E) := by
  simp [Sbar]

end

/-- Vanishing at a point with a zero coordinate forces the zero vector. -/
lemma nonzero_coords {R : Type} [Field R] {v : Vec R} (hv : data v = 0) (hne : v ≠ 0) :
    v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  have hK : K v = 0 := congrArg Vec.x hv
  have hT : T v = 0 := congrArg Vec.z hv
  rcases v with ⟨x,y,z⟩
  clear hv
  change x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
  by_contra hc
  have h : (y=0 ∧ z=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ y=0) := by
    simp only [K] at hK
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp_all
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [T, G, C, ofSymm, adj, transpose, mulVec, Vec.dot, cross] at hT <;>
    apply hne <;> ext <;> simp_all

/-- In characteristic 7 any common zero has z = 4x. -/
lemma line {R : Type} [Field R] (hc : (7:R) = 0) {v : Vec R}
    (hv : data v = 0) : v.z = 4 * v.x := by
  by_cases hne : v = 0
  · simp [hne]
  have ⟨hx,_,hz⟩ := nonzero_coords hv hne
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y)/z^3
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hx) hz
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx, hz0]
    rfl
  have hk : K v = 0 := congrArg Vec.x hv
  have hh : h v = 0 := congrArg Vec.y hv
  have hs := K_scale v.x⁻¹ v
  rw [hk, mul_zero, hv', K_chart] at hs
  have he := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 3 hz0)
  have hc' := h_chart b z
  rw [he, ← hv', h_scale, hh, mul_zero, mul_zero] at hc'
  have hH := (mul_eq_zero.mp hc'.symm).resolve_left (neg_ne_zero.mpr hz0)
  have hb : b = 2 := by
    have : (b-2)^3 = 0 := by
      unfold H at hH
      linear_combination hH - (2*b^2-b+1)*hc
    exact sub_eq_zero.mp (by simpa using this)
  have hz4 : z = 4 := by
    rw [hb] at he
    have : (z-4)^7 = 0 := by
      clear * - hc he
      grind only
    exact sub_eq_zero.mp (by simpa using this)
  rwa [show z = v.z / v.x by simp [z, div_eq_mul_inv, mul_comm], div_eq_iff hx] at hz4

end OAI.NumberTheory.Beal.Klein.Geo
