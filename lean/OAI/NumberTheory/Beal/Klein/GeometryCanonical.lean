module
public import OAI.NumberTheory.Beal.Klein.Lattice
public import OAI.NumberTheory.Beal.Klein.GeometryLocalBound
public import OAI.NumberTheory.Beal.Klein.GeometryValInteger
import Mathlib.Tactic.NormNum.Prime

/-!
## Canonical lattice lemma

Part of the finite exclusion of (3,4,7).

If `L` is a matrix of volume 1 passing `Test` on its lattice, then

* `Gamma L` contains the lattice;
* volumes in `Gamma L` have denominator dividing 108;
* `Gamma L` is additive;
* the good-prime test holds.

The proof uses valuations of ℝ. Integrality at 7 for additivity
comes by multiplying by 108 to return to the lattice.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private lemma z_mul {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x*y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n*m, (Int.cast_mul ..).symm⟩

private lemma test_val {x : Vec ℝ} (hx : Test x) (V : ValuationSubring ℝ) :
    size V (data x) ≤ 1 :=
  (size_le V).mpr ⟨val_le_of_z V hx.1, val_le_of_z V hx.2.1, val_le_of_z V hx.2.2⟩

private lemma val_delta (V : ValuationSubring ℝ) : V.valuation delta ≤ 1 := by
  by_contra! h
  have h' := one_lt_pow₀ h (by decide : 2 ≠ 0)
  rw [← map_pow, delta_sq] at h'
  exact h'.not_ge (by simp)

private lemma vol108 (A : Mat ℝ) : 108 * A.vol = delta * A.det := by
  rw [← A.vol_mul_delta, ← delta_sq]
  ring

variable {L : Mat ℝ} {x y : Vec ℝ}

lemma gamma_lattice (hL : Ready L) (hx : InL L x) : Gamma L x :=
  ⟨hx.inQ, hL.test _ hx⟩

lemma gamma_cols (hL : Ready L) : L.Cols (Gamma L) :=
  ⟨gamma_lattice hL (InL.a _), gamma_lattice hL (InL.b _), gamma_lattice hL (InL.c _)⟩

/-- Volumes in Gamma have denominator dividing 108. -/
lemma gamma_vol (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) :
    IsZ (108 * A.vol) := by
  apply isZ
  · obtain ⟨n,d,hd,e⟩ := InQ.vol (X := A) ⟨h.1.1, h.2.1.1, h.2.2.1⟩ hL.vol
    refine ⟨d, hd, 108*n, ?_⟩
    push_cast
    rw [← e]
    ring
  intro p hp V hV
  rw [vol108, mul_left_comm, map_mul]
  apply (mul_le_of_le_one_left' (val_delta V)).trans_lt
  have ha := test_val h.1.2 V
  have hb := test_val h.2.1.2 V
  have hc := test_val h.2.2.2 V
  by_cases he : p = 7
  · subst p
    norm_num only [Nat.cast_ofNat] at *
    exact det_bad V hV ha hb hc
  · have hv : V.valuation 7 = 1 := by
      simpa only [Nat.cast_ofNat] using val_prime V hp hV (by norm_num) he
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hV
    exact
      (det_int V (physical_int V hv ha) (physical_int V hv hb) (physical_int V hv hc))

/-- Cramer's rule with cyclic volumes as coordinates. -/
lemma cramer {A : Mat ℝ} {v : Vec ℝ} {s : ℝ}
    (ha : IsZ (s * vol ⟨v,A.b,A.c⟩))
    (hb : IsZ (s * vol ⟨v,A.c,A.a⟩))
    (hc : IsZ (s * vol ⟨v,A.a,A.b⟩)) :
    InL A (v.scale (s*A.vol)) := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨c, ec⟩ := hc
  refine ⟨⟨a,b,c⟩, ?_⟩
  have he : (⟨a,b,c⟩ : Vec ℤ).cast = (A.adj.mulVec v).scale (s/delta) := by
    simp only [Mat.vol, det] at ea eb ec
    rw [adj, transpose_mulVec]
    ext <;> simp [← ea, ← eb, ← ec, Vec.dot_comm v] <;> ring
  rw [he, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec, one_mulVec, Vec.scale_scale]
  rw [Mat.vol]
  congr 1
  ring

lemma gamma_coord (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (hx : Gamma L x) :
    InL A (x.scale (108 * A.vol)) :=
  cramer (gamma_vol hL ⟨hx,h.2.1,h.2.2⟩) (gamma_vol hL ⟨hx,h.2.2,h.1⟩)
    (gamma_vol hL ⟨hx,h.1,h.2.1⟩)

/-- Characterization: to be in Gamma is to be in the 1/108-scaled
lattice with additional local integrality in *physical coordinates*
at 2 and 3. -/
lemma gamma_iff (hL : Ready L) :
    Gamma L x ↔ InL L (x.scale (108:ℝ)) ∧
      ∀ p : ℕ, p.Prime → p ≤ 3 → ∀ V : ValuationSubring ℝ,
        V.valuation (p:ℝ) < 1 → size V x ≤ 1 := by
  constructor
  · intro hx
    constructor
    · simpa only [hL.vol, mul_one] using gamma_coord hL (gamma_cols hL) hx
    intro p hp hs V hv
    exact physical_int V (by
      simpa only [Nat.cast_ofNat] using
        val_prime V hp hv (q := 7) (by norm_num) (by omega)) (test_val hx.2 V)
  rintro ⟨hl, hs⟩
  refine ⟨⟨108, by decide, by simpa only [Int.cast_ofNat] using hl⟩, ?_⟩
  obtain ⟨hk,hh,ht⟩ := hL.test _ hl
  rw [K_scale] at hk
  rw [h_scale] at hh
  rw [T_scale] at ht
  have aux {a : ℝ} {n : ℕ} (ha : IsZ (108^n * a))
      (hval : ∀ V : ValuationSubring ℝ, size V (data x) ≤ 1 → V.valuation a ≤ 1) :
      IsZ a := by
    apply isZ ⟨108^n, pow_ne_zero _ (by decide), by simpa only [Int.cast_pow, Int.cast_ofNat]⟩
    intro p hp V hv
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hv
    by_cases hb : p ≤ 3
    · exact hval V (size_data V (hs p hp hb V hv))
    have hv2 := val_prime V hp hv (q := 2) (by norm_num) (by omega)
    have hv3 := val_prime V hp hv (q := 3) (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hv2 hv3
    have h108 : V.valuation 108 = 1 := by
      rw [show (108:ℝ)=2^2*3^3 by norm_num, map_mul, map_pow, map_pow, hv2, hv3,
        one_pow, one_pow, one_mul]
    have hv' := val_le_of_z V ha
    rwa [map_mul, map_pow, h108, one_pow, one_mul] at hv'
  exact ⟨aux hk (fun V h => ((size_le V).mp h).1),
    aux hh (fun V h => ((size_le V).mp h).2.1),
    aux ht (fun V h => ((size_le V).mp h).2.2)⟩

lemma gamma_add (hL : Ready L) (hx : Gamma L x) (hy : Gamma L y) : Gamma L (x+y) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  obtain ⟨ly,my⟩ := (gamma_iff hL).mp hy
  apply (gamma_iff hL).mpr
  rw [Vec.scale_add]
  exact ⟨lx.add ly, fun p hp hb V hv => size_add V (mx p hp hb V hv) (my p hp hb V hv)⟩

lemma gamma_scale (hL : Ready L) (hx : Gamma L x) (n : ℤ) : Gamma L (x.scale (n:ℝ)) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  apply (gamma_iff hL).mpr
  constructor
  · rw [Vec.scale_scale, mul_comm, ← Vec.scale_scale]
    exact lx.scale n
  intro p hp hb V hv
  rw [size_scale]
  exact (mul_le_of_le_one_left zero_le (valCast V n)).trans (mx p hp hb V hv)

lemma gamma_comb (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (v : Vec ℤ) :
    Gamma L (A.mulVec v.cast) :=
  gamma_add hL
    (gamma_add hL (gamma_scale hL h.1 v.x) (gamma_scale hL h.2.1 v.y))
    (gamma_scale hL h.2.2 v.z)

/-- Good prime test: for p≥5 other than 7, if the data are integers
divisible by p, scaling the vector by 1/p preserves data integrality. -/
lemma good {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hL : Ready L) (hq : InQ L x)
    (ht : IsZ (K x / p) ∧ IsZ (h x / p) ∧ IsZ (T x / p)) :
    Test (x.scale (p:ℝ)⁻¹) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : Gamma L x := by
    have aux {a : ℝ} (ha : IsZ (a/p)) : IsZ a := by
      rw [← div_mul_cancel₀ a hp0]
      exact z_mul ha ⟨(p:ℤ), by simp⟩
    exact ⟨hq, aux ht.1, aux ht.2.1, aux ht.2.2⟩
  suffices Gamma L (x.scale (p:ℝ)⁻¹) from this.2
  apply (gamma_iff hL).mpr
  constructor
  swap
  · intro q hq' hb V hv
    rw [size_scale, map_inv₀, val_prime V hq' hv hp (by omega), inv_one, one_mul]
    exact ((gamma_iff hL).mp hx).2 q hq' hb V hv
  obtain ⟨V, hv⟩ := exists_val hp
  have hv7 : V.valuation 7 = 1 := by
    simpa only [Nat.cast_ofNat] using val_prime V hp hv (by norm_num) hp7
  have hxs : size V x < 1 := by
    apply physical_small V hv7
    have aux {a : ℝ} (ha : IsZ (a/p)) : V.valuation a < 1 := by
      rw [← div_mul_cancel₀ a hp0, map_mul]
      exact (mul_le_of_le_one_left' (val_le_of_z V ha)).trans_lt hv
    exact (size_lt V).mpr ⟨aux ht.1, aux ht.2.1, aux ht.2.2⟩
  -- Mixed volumes with first column x have an extra p.
  have vz {b c} (hb : Gamma L b) (hc : Gamma L c) :
      IsZ ((108 * (p:ℝ)⁻¹) * vol ⟨x,b,c⟩) := by
    obtain ⟨n,hn⟩ := gamma_vol hL (A := ⟨x,b,c⟩) ⟨hx,hb,hc⟩
    obtain ⟨m,rfl⟩ := dvd_of_small V hp hv (n := n) (by
      rw [← hn, vol108, map_mul]
      exact (mul_le_of_le_one_left' (val_delta V)).trans_lt (det_small V hxs
        (physical_int V hv7 (test_val hb.2 V)) (physical_int V hv7 (test_val hc.2 V))))
    refine ⟨m, ?_⟩
    rw [mul_comm 108, mul_assoc, hn, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hp0]
  obtain ⟨ha,hb,hc⟩ := gamma_cols hL
  have h := cramer (A := L) (vz hb hc) (vz hc ha) (vz ha hb)
  rw [hL.vol, mul_one] at h
  rwa [Vec.scale_scale]

end OAI.NumberTheory.Beal.Klein.Geo
