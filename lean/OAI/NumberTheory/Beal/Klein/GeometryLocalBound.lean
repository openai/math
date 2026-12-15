module
public import OAI.NumberTheory.Beal.Klein.GeometryVal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
## Local bound for physical coordinates

Part of the finite exclusion of (3,4,7).

Let P³ = 7. Integral data (K,h,T) implies integrality of P
times the coordinates. Indeed otherwise taking a rescaled vector
we can assume coordinates integral and primitive, with data
after scaling the vector by 1/P reducing to zero. Thus data
itself reduces to zero, forcing unit coordinates. Normalize the
first to one and use the chart. Then E and both Hbar and Sbar
have to be small; impossible by Bézout.

This works at all valuations: P is a unit or small.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private def root : ℝ := (7:ℝ) ^ ((↑(3:ℕ):ℝ))⁻¹

private lemma root_cube : root ^ 3 = 7 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide)

private lemma root_ne : root ≠ 0 := by unfold root; positivity

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

private lemma chart_impossible (b z : ℝ) (hb : ν b = 1) (hz : ν z = 1)
    (hd : size V (data ((⟨1,b*z^3,z⟩ : Vec ℝ).scale root⁻¹)) < 1) : False := by
  obtain ⟨hk,hh,ht⟩ := (size_lt V).mp hd
  dsimp only [data] at hk hh ht
  obtain ⟨E, hE⟩ : ∃ E, 1+b+b^3*z^7 = root^4*E :=
    ⟨_, (mul_div_cancel₀ _ (pow_ne_zero _ root_ne)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, b = 2+root^2*r := by
    refine ⟨(b-2)/root^2, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero _ root_ne)]
    ring
  apply res_bezout V (E := E) (r := r) root_cube
  · rw [K_scale, K_chart, hE, mul_left_comm, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul, map_pow, hz, one_pow, one_mul] at hk
    exact hk
  · have hu : ∀ x : ℝ, ν (b^2*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [h_scale, ← hu, mul_left_comm, h_chart, hE, hr, H_rescale _ _ _ root_cube,
      mul_left_comm, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul,
      Valuation.map_neg, hz, one_mul] at hh
    exact hh
  · have hu : ∀ x : ℝ, ν (b^6*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [T_scale, ← hu, mul_left_comm, T_chart, hE, hr, S_rescale _ _ _ root_cube,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne)] at ht
    exact ht

private lemma stays_small {s : ℝ} (hs : ν s ≤ 1)
    {x : Vec ℝ} (hx : size V (data x) < 1) : size V (data (x.scale s)) < 1 :=
  (size_data_scale V hs x).trans_lt ((mul_le_of_le_one_left' hs).trans_lt hx)

private lemma normalized {v : Vec ℝ} (hv : size V v = 1)
    (hd : size V (data (v.scale root⁻¹)) < 1) : False := by
  have hd' := stays_small V (val_P V root_cube) hd
  rw [Vec.scale_scale, mul_inv_cancel₀ root_ne, Vec.one_scale] at hd'
  obtain ⟨hx,hy,hz⟩ := unit_coords V hv hd'
  have hx0 : v.x ≠ 0 := (map_ne_zero ν).mp (by rw [hx]; exact one_ne_zero)
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y) / z^3
  have hi : ν (v.x⁻¹) = 1 := by rw [map_inv₀, hx, inv_one]
  have hz' : ν z = 1 := by unfold z; rw [map_mul, hi, hz, one_mul]
  have hz0 : z ≠ 0 := (map_ne_zero ν).mp (by rw [hz']; exact one_ne_zero)
  have hb : ν b = 1 := by
    unfold b
    rw [map_div₀, map_pow, map_mul, hi, hy, hz', one_mul, one_pow, div_one]
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx0, hz0]
    rfl
  apply chart_impossible V b z hb hz'
  rw [← hv', Vec.scale_scale, mul_comm, ← Vec.scale_scale]
  exact stays_small V hi.le hd

private lemma control {v : Vec ℝ} (hv : 1 ≤ size V (v.scale root)) :
    size V (v.scale root) ≤ size V (data v) := by
  by_contra! h
  obtain ⟨s, hs⟩ := V.valuation_surjective (size V (v.scale root))⁻¹
  apply normalized V (v := (v.scale root).scale s)
  · rw [size_scale, hs, inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']
  rw [Vec.scale_scale (r := root⁻¹), Vec.scale_scale, mul_comm root⁻¹, mul_assoc,
    inv_mul_cancel₀ root_ne, mul_one]
  apply (size_data_scale V (hs.le.trans (inv_le_one_of_one_le₀ hv)) _).trans_lt
  rw [hs]
  exact (inv_mul_lt_one₀ (zero_lt_one.trans_le hv)).mpr h

private lemma unit_size (h7 : ν 7 = 1) (x : Vec ℝ) :
    size V (x.scale root) = size V x := by
  have h : ν root = 1 := by
    apply le_antisymm (val_P V root_cube)
    by_contra! hn
    have h := pow_lt_one₀ zero_le hn (by decide : 3 ≠ 0)
    rw [← map_pow, root_cube, h7] at h
    exact lt_irrefl _ h
  rw [size_scale, h, one_mul]

lemma physical_int (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) ≤ 1) : size V x ≤ 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hn.not_ge ((control V hn.le).trans hx)

lemma physical_small (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) < 1) : size V x < 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hx.not_ge (hn.trans (control V hn))

lemma det_int {a b c : Vec ℝ}
    (ha : size V a ≤ 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) ≤ 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  change ν (((⟨a',b',c'⟩ : Mat V).map V.subtype).det) ≤ 1
  rw [← map_det]
  exact V.valuation_le_one _

private lemma det_small_of_residue (A : Mat V)
    (h : (A.map (IsLocalRing.residue V)).det = 0) : ν (A.map V.subtype).det < 1 := by
  rwa [← map_det, ← res_zero, map_det]

lemma det_small {a b c : Vec ℝ}
    (ha : size V a < 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha.le
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  apply det_small_of_residue V ⟨a',b',c'⟩
  rw [det, map_a]
  dsimp only
  rw [(size_res V _).mpr ha, zero_dot]

/-- At 7, integral data implies the vector scaled by the cube root
of 7 is integral and has residue annihilated by all three polynomials. -/
private lemma at_bad (h7 : ν 7 < 1) {x : Vec ℝ} (hx : size V (data x) ≤ 1) :
    ∃ a : Vec V, a.map V.subtype = x.scale root ∧
      data (a.map (IsLocalRing.residue V)) = 0 := by
  have hp : ν root < 1 := by
    refine lt_of_le_of_ne (val_P V root_cube) (fun h => ?_)
    rw [← root_cube, map_pow, h, one_pow] at h7
    exact lt_irrefl _ h7
  have hs : size V (x.scale root) ≤ 1 := by
    by_contra! hn
    exact hn.not_ge ((control V hn.le).trans hx)
  obtain ⟨a, ha⟩ := (size_in V).mp hs
  refine ⟨a, ha, (res_data V a).mpr ?_⟩
  rw [ha]
  exact (size_data_scale V hp.le _).trans_lt ((mul_le_of_le_one_right zero_le hx).trans_lt hp)

private lemma det_zero {R : Type} [Field R] (h7 : (7:R) = 0) {a b c : Vec R}
    (ha : data a = 0) (hb : data b = 0) (hc : data c = 0) :
    det ⟨a,b,c⟩ = 0 := by
  simp only [det, Vec.dot, cross, line h7 ha, line h7 hb, line h7 hc]
  ring

lemma det_bad (h7 : ν 7 < 1) {a b c : Vec ℝ}
    (ha : size V (data a) ≤ 1) (hb : size V (data b) ≤ 1) (hc : size V (data c) ≤ 1) :
    ν (7 * det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',ea,ha'⟩ := at_bad V h7 ha
  obtain ⟨b',eb,hb'⟩ := at_bad V h7 hb
  obtain ⟨c',ec,hc'⟩ := at_bad V h7 hc
  rw [← root_cube, ← det_scale]
  change ν (det ⟨a.scale root, b.scale root, c.scale root⟩) < 1
  rw [← ea, ← eb, ← ec]
  apply det_small_of_residue V ⟨a',b',c'⟩
  refine det_zero ?_ ha' hb' hc'
  have h := (res_zero V 7).mpr (by rwa [map_ofNat])
  rwa [map_ofNat] at h

end OAI.NumberTheory.Beal.Klein.Geo
