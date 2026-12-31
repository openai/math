module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-!
# Changes of geometry for tape transports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend

/-- Time-frequency lens; direction **new → old** for coordinates.
Scale widths and ages by `b`, local window endpoints (times) by `k`, and
shift log-frequencies by `d` so `b * exp d = k`. Include the transforms
themselves as fields, for strict identities. -/
structure Lens where
  b : ℝ
  k : ℝ
  d : ℝ
  bpos : 0 < b
  k_eq : k = b * Real.exp d
  width : ℝ → ℝ
  time : ℝ → ℝ
  band {L} : FBand L → FBand L
  width_eq w : width w = b * w
  time_eq t : time t = k * t
  band_eq {L} (I : FBand L) : band I = I.shift d

namespace Lens

variable {L : ℝ} (z : Lens)

@[implicit_reducible] def id : Lens where
  b := 1
  k := 1
  d := 0
  bpos := one_pos
  k_eq := by simp
  width x := x
  time x := x
  band x := x
  width_eq _ := by simp
  time_eq _ := by simp
  band_eq _ := by simp

lemma kpos : 0 < z.k :=
  z.k_eq.symm ▸ mul_pos z.bpos (Real.exp_pos z.d)

@[implicit_reducible] def box (B : Box L) : Box L where
  band := z.band B.band
  age := z.width B.age
  pos := (z.width_eq _).symm ▸ mul_pos z.bpos B.pos

@[simp] lemma width_zero : z.width 0 = 0 := by rw [z.width_eq, mul_zero]

lemma width_add (x y) : z.width (x + y) = z.width x + z.width y := by simp [z.width_eq, mul_add]
lemma width_sub (x y) : z.width (x - y) = z.width x - z.width y := by simp [z.width_eq, mul_sub]

lemma width_mono : Monotone z.width := by
  simpa only [funext z.width_eq] using! (monotone_id.const_mul z.bpos.le)

lemma width_lt : StrictMono z.width :=
  fun _ _ h => by simpa [z.width_eq] using mul_lt_mul_of_pos_left h z.bpos

lemma width_nonneg {x} (h : 0 ≤ x) : 0 ≤ z.width x := by simpa using z.width_mono h

@[simp] lemma time_zero : z.time 0 = 0 := by rw [z.time_eq, mul_zero]

lemma time_mono : Monotone z.time := by
  simpa only [funext z.time_eq] using! (monotone_id.const_mul z.kpos.le)

lemma time_surj : Function.Surjective z.time :=
  fun x => ⟨x / z.k, by rw [z.time_eq, mul_div_cancel₀ x z.kpos.ne']⟩

@[simp] lemma len (I : FBand L) : (z.band I).len = I.len := by simp [z.band_eq]

lemma lower (I : FBand L) : (z.band I).lower = I.lower * Real.exp z.d := by
  rw [z.band_eq, FBand.shift_lower]

lemma upper (I : FBand L) : (z.band I).upper = I.upper * Real.exp z.d := by
  rw [z.band_eq, FBand.shift_upper]

open Classical in
lemma partition {s : Finset (FBand L)} {a b} (h : FBand.Partition s a b) :
    FBand.Partition (s.image z.band) (a + z.d) (b + z.d) := by
  rw [funext z.band_eq]
  exact h.shift z.d

@[simp] lemma band_box (B : Box L) : (z.box B).band = z.band B.band := rfl
@[simp] lemma age (B : Box L) : (z.box B).age = z.width B.age := rfl

lemma box_mono : Monotone (z.box (L := L)) := by
  intro B C h
  exact ⟨by simpa [z.band_eq] using h.1, z.width_mono h.2⟩

lemma mass (B : Box L) : (z.box B).mass = z.width B.mass := by
  simp [Box.mass, z.width_eq, mul_assoc]

lemma moment (B : Box L) : (z.box B).moment = z.k * B.moment := by
  simp only [Box.moment, z.age, z.band_box, z.width_eq, z.band_eq, FBand.shift_moment, z.k_eq]
  ring

lemma lowerDepth (B : Box L) (p) (s) :
    (z.box B).lowerDepth p (z.width s) = z.k * B.lowerDepth p s := by
  simp only [Box.lowerDepth, z.age, z.band_box, z.width_eq, z.lower, z.k_eq, mul_assoc,
    ← mul_sub]
  rw [show max (z.b * _) 0 = z.b * max (s - B.age * logPrime p) 0 from by
    rw [mul_max_of_nonneg _ _ z.bpos.le, mul_zero]]
  ring

lemma crossDepth_box (p) (B C : Box L) :
    crossDepth p (z.box B) (z.box C) = z.k * crossDepth p B C := by
  simp only [crossDepth, z.age, z.band_box, z.width_eq, z.lower, z.k_eq]
  rw [← min_mul_of_nonneg _ _ (Real.exp_pos z.d).le]
  ring

lemma cross {p j} {B C : Box L} {a b} (h : Cross p j B C a b) :
    Cross p j (z.box B) (z.box C) (z.time a) (z.time b) where
  band := by simp [z.band_eq, h.band, ← FBand.shift_add, add_comm]
  age := z.width_lt h.age
  le := z.time_mono h.le
  bound := by
    rw [z.time_eq, z.time_eq, ← mul_sub, z.crossDepth_box]
    exact mul_le_mul_of_nonneg_left h.bound z.kpos.le

/-- Scale widths and ages in the same arithmetic; keep window endpoints. -/
@[implicit_reducible]
def shrink (q : ℝ) (hq : 0 < q) : Lens where
  b := q
  k := 1
  d := -Real.log q
  bpos := hq
  k_eq := by rw [Real.exp_neg, Real.exp_log hq, mul_inv_cancel₀ hq.ne']
  width x := q * x
  time x := x
  band I := I.shift (-Real.log q)
  width_eq _ := rfl
  time_eq _ := by rw [one_mul]
  band_eq _ := rfl

end Lens

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
