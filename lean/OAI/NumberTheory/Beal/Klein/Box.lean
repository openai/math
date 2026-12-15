module

public import OAI.NumberTheory.Beal.Klein.Lattice
import OAI.NumberTheory.Beal.Klein.RealGeometry
import OAI.NumberTheory.Beal.Klein.Map

/-!
# Size of boxes for the final searches

Suppose we have a triple in Gamma giving the model specified by one of our boxes
and blocked at 2 and 3. The saturation result then gives integral coordinates for
the lift of the solution. This file shows that their size is ≤ 100, so we are within
the search region for that model. We use lower bounds for invariants to control each
of the three column lengths; Hadamard then does it.
-/

namespace OAI.NumberTheory.Beal.Klein.Box

set_option autoImplicit false
open Phys

/-! Small check, on the list of boxes. -/

/-- Integer bound on (d ‖v‖²)^42 for the vector with coordinates u. -/
private def weight (b : Box) (u : Vec ℤ) : ℤ :=
  max ((18 * b.d * |b.A.q u|)^21)
    (max ((10 * b.d^2 * |b.A.h u|)^14)
      ((12 * b.d^5 * |b.A.t9 u|)^6))

private def ok (b : Box) : Bool :=
  let pair := fun s t : ℤ => decide ((78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
  let x := weight b .e1
  let y := weight b .e2
  let z := weight b .e3
  decide (b.g = b.d ∧ 0 < b.d) && pair y z && pair z x && pair x y

set_option maxHeartbeats 5000000 in
private theorem all_ok : boxes.all ok = true := by decide +kernel

variable {b : Box} {Y : Mat ℝ}

/-- Evaluation in a box model. We exploit `g = d` in our list. -/
private lemma eval [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (u : Vec ℤ) :
    let v := Y.mulVec u.cast
    (b.A.q u : ℝ) = b.d * q v ∧
    (b.A.h u : ℝ) = b.d * h v ∧
    (b.A.t9 u : ℝ) = 9 * (b.d : ℝ)^2 * t v := by
  have vy : Y.vol ≠ 0 := left_ne_zero_of_mul_eq_one vol
  have e₂ : (b.d : ℝ)^3 * Y.vol^2 = b.d := by
    calc
      _ = (Y.vol * b.d)^2 * b.d := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have e₆ : 9 * (b.d : ℝ)^8 * Y.vol^6 = 9 * (b.d : ℝ)^2 := by
    calc
      _ = (Y.vol * b.d)^6 * (9 * (b.d : ℝ)^2) := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have H := PhysicalTheory.eval vy m u.cast
  rw [e₂, e₆] at H
  dsimp only
  rw [(IsMap.intCast ℝ).q, (IsMap.intCast ℝ).h, (IsMap.intCast ℝ).t9]
  exact H

private lemma weight_bound [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (hd : (0 : ℝ) ≤ b.d) (u : Vec ℤ) :
    ((b.d : ℝ) * (Y.mulVec u.cast).sq)^42 ≤ weight b u := by
  obtain ⟨Q, H, T⟩ := eval vol m u
  unfold weight
  push_cast
  rw [Q, H, T]
  clear Q H T vol m
  generalize Y.mulVec u.cast = v
  generalize (b.d : ℝ) = d at *
  have aux {k n : ℕ} {t s : ℝ} (kn : k*n = 42)
      (hk : v.sq^k ≤ t) (hs : d^k * t ≤ s) : (d * v.sq)^42 ≤ s^n := by
    rw [← kn, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (mul_nonneg hd v.sq_nonneg') _) ?_ _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hd _)).trans hs
  rcases PhysicalTheory.lower v with hk|hk|hk
  · refine le_max_of_le_left (aux rfl hk ?_)
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_left (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_right (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 9 * d^2)]
    linarith only [show 0 ≤ d^7 * |t v| by positivity]

/-- Combine bounds for a single coordinate. `s` and `t` are weight bounds
for the *other* columns. -/
private lemma coordinate {d : ℝ} (vol : Y.vol * d = 1)
    {m : ℝ} (hm : m ≤ 78^2) {u v : Vec ℝ} {s t : ℤ}
    (hs : (d * u.sq)^42 ≤ s) (ht : (d * v.sq)^42 ≤ t)
    (bound : (78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
    {k : ℤ} (had : Y.det^2 * (k : ℝ)^2 ≤ m * (u.sq * v.sq)) :
    k.natAbs ≤ 100 := by
  have hu := u.sq_nonneg'
  have hv := v.sq_nonneg'
  have power : (108 * (k : ℝ)^2)^42 ≤ (108 * 100^2)^42 := by
    calc
      _ ≤ (78^2 * ((d * u.sq) * (d * v.sq)))^42 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc
          108 * (k : ℝ)^2 = d^2 * (Y.det^2 * (k : ℝ)^2) := by
            have e : d * Y.det = delta := by
              rw [mul_comm, ← Y.vol_mul_delta, mul_right_comm, vol, one_mul]
            rw [← mul_assoc, ← mul_pow, e, delta_sq]
          _ ≤ d^2 * (78^2 * (u.sq * v.sq)) :=
            mul_le_mul_of_nonneg_left
              (had.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hu hv))) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ (78^2)^42 * ((s : ℝ) * t) := by
        rw [mul_pow, mul_pow]
        have s0 : (0 : ℝ) ≤ s := le_trans (by positivity) hs
        exact mul_le_mul_of_nonneg_left (mul_le_mul hs ht (by positivity) s0) (by positivity)
      _ ≤ _ := by exact_mod_cast bound
  have h := le_of_pow_le_pow_left₀ (by decide) (by positivity) power
  have h := sq_le_sq.mp (le_of_mul_le_mul_left h (by norm_num))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at h
  have h' : ((k.natAbs : ℤ) : ℝ) ≤ 100 := by simpa using h
  exact_mod_cast h'

/-- Closing a box. -/
public theorem exclude [PhysicalTheory] [GeometryTheory] (search : BoxGoal)
    {s : Solution} {L : Mat ℝ} (ready : Ready L) (lifted : Lifted s L.a)
    (hb : b ∈ boxes) (basis : Y.Cols (Gamma L))
    (b2 : Blocked Y 2) (b3 : Blocked Y 3)
    (vol : Y.vol * b.d = 1) (m : Model Y b.g b.A.cast) : False := by
  have ok_b := List.all_eq_true.mp all_ok b hb
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ok_b
  obtain ⟨⟨⟨⟨hg, hd⟩, bx⟩, by'⟩, bz⟩ := ok_b
  rw [hg] at m
  obtain ⟨u, hu, hc⟩ := GeometryTheory.coords ready basis vol b2 b3
  have e₁ : ((Vec.e1 : Vec ℤ).cast : Vec ℝ) = .e1 := by ext <;> simp
  have e₂ : ((Vec.e2 : Vec ℤ).cast : Vec ℝ) = .e2 := by ext <;> simp
  have e₃ : ((Vec.e3 : Vec ℤ).cast : Vec ℝ) = .e3 := by ext <;> simp
  have W := weight_bound vol m (by exact_mod_cast hd.le)
  have wx := W .e1
  have wy := W .e2
  have wz := W .e3
  rw [e₁, Mat.mulVec_e1] at wx
  rw [e₂, Mat.mulVec_e2] at wy
  rw [e₃, Mat.mulVec_e3] at wz
  obtain ⟨hx, hy, hz⟩ := Y.coord_bound u.cast
  have lifted' : Lifted s (Y.mulVec u.cast) := hu.symm ▸ lifted
  have value := lifted'.1
  simp only [invs, InvData.mk.injEq] at value
  obtain ⟨Q, H, T⟩ := eval vol m u
  rw [value.1, mul_zero] at Q
  rw [value.2.1] at H
  rw [value.2.2.1] at T
  apply search b hb s u
    (coordinate vol lifted'.2 wy wz bx hx)
    (coordinate vol lifted'.2 wz wx by' hy)
    (coordinate vol lifted'.2 wx wy bz hz) hc
  · exact_mod_cast Q
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [H]
    ring
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [T]
    ring

end OAI.NumberTheory.Beal.Klein.Box
