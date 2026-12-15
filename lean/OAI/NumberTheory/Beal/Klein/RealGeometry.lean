module
public import OAI.NumberTheory.Beal.Klein.Linear
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Northcott
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
## The Euclidean lattice step

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

open Vec Mat

lemma Vec.sq_nonneg' (v : Vec ℝ) : 0 ≤ v.sq := by
  unfold sq dot
  nlinarith

lemma Vec.dot_bound (u v : Vec ℝ) : (u.dot v)^2 ≤ u.sq * v.sq := by
  have := (u.cross v).sq_nonneg'
  rwa [sq_cross, sub_nonneg] at this

lemma Mat.det_bound (A : Mat ℝ) :
    A.det^2 ≤ A.a.sq * (A.b.sq * A.c.sq) := by
  apply (Vec.dot_bound _ _).trans
  rw [Vec.sq_cross]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) A.a.sq_nonneg'

/-- Hadamard bound for coordinates relative to the columns. -/
lemma Mat.coord_bound (A : Mat ℝ) (u : Vec ℝ) :
    let s := (A.mulVec u).sq
    A.det^2 * u.x^2 ≤ s * (A.b.sq * A.c.sq) ∧
    A.det^2 * u.y^2 ≤ s * (A.c.sq * A.a.sq) ∧
    A.det^2 * u.z^2 ≤ s * (A.a.sq * A.b.sq) := by
  have h (v w : Vec ℝ) : ((v.cross w).dot (A.mulVec u))^2 ≤
      (A.mulVec u).sq * (v.sq * w.sq) := by
    rw [Vec.dot_comm]
    exact det_bound ⟨_,v,w⟩
  have e : u.scale A.det = A.adj.mulVec (A.mulVec u) := by
    rw [mulVec_mulVec, adj_mul_self, scale_mulVec, one_mulVec]
  rw [adj, transpose_mulVec] at e
  dsimp only
  simp only [← mul_pow, ← scale_x, ← scale_y, ← scale_z, e]
  exact ⟨h .., h .., h ..⟩

private def phys (A : Mat ℝ) (v : Vec ℤ) : Vec ℝ := A.mulVec v.cast

private lemma finiteHeight (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    Northcott (fun v => (phys A v).sq) := by
  constructor
  intro B
  let S (u v : Vec ℝ) := {n : ℤ | (108:ℝ) * (n:ℝ)^2 ≤ B * (u.sq * v.sq)}
  have fin (u v : Vec ℝ) : (S u v).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (B * (u.sq * v.sq) + 1)
    apply (Set.finite_Icc (-(N:ℤ)) N).subset
    intro n hn
    change 108 * (n:ℝ)^2 ≤ _ at hn
    have : -(N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (N:ℝ) := by
      constructor <;> linarith [sq_nonneg ((n:ℝ) + 1), sq_nonneg ((n:ℝ) - 1), sq_nonneg (n:ℝ)]
    change -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)
    exact_mod_cast this
  apply (((fin A.b A.c).prod ((fin A.c A.a).prod (fin A.a A.b))).image
    (fun p => (⟨p.1, p.2.1, p.2.2⟩ : Vec ℤ))).subset
  intro v hv
  have h := coord_bound A v.cast
  dsimp only at h
  rw [hA] at h
  refine ⟨(v.x, v.y, v.z), ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩, rfl⟩
  all_goals exact mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))

/-- Minimize first and then second length among oriented bases. -/
private lemma shortest (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (phys A B.a).sq ≤ (phys A B.b).sq ∧
      ∀ v w, det ⟨B.a, v, w⟩ = 1 → (phys A B.b).sq ≤ (phys A v).sq := by
  have := finiteHeight A hA
  obtain ⟨u, ⟨v, w, h⟩, hu⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {u | ∃ v w, det ⟨u, v, w⟩ = 1}
    ⟨.e1, .e2, .e3, (det_one (R := ℤ))⟩
  obtain ⟨v', ⟨w', h'⟩, hv⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {v | ∃ w, det ⟨u, v, w⟩ = 1} ⟨v, w, h⟩
  exact ⟨⟨u,v',w'⟩, h', hu _ ⟨w', u, (dot_cross_rotate u v' w').symm.trans h'⟩,
    fun v w e => hv _ ⟨w, e⟩⟩

private lemma phys_add_scale (A : Mat ℝ) (v u : Vec ℤ) (n : ℤ) :
    phys A (v + u.scale n) = phys A v + (phys A u).scale (n:ℝ) := by
  unfold phys
  rw [← mulVec_scale, ← mulVec_add]
  congr 1
  ext <;> simp

private lemma phys_vol (A : Mat ℝ) {u v w : Vec ℤ} (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).dot ((phys A v).cross (phys A w)) = A.det := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  have hc' : det (⟨u.cast,v.cast,w.cast⟩ : Mat ℝ) = 1 := by
    simpa [det, Vec.dot, cross] using hc
  exact (det_mul A ⟨u.cast,v.cast,w.cast⟩).trans (by rw [hc', mul_one])

private lemma shift (u v : Vec ℝ) (hu : 0 < u.sq) :
    ∃ n : ℤ, (u.dot (v + u.scale (n:ℝ)))^2 ≤ u.sq^2 / 4 := by
  refine ⟨-round (u.dot v / u.sq), ?_⟩
  have hb := mul_le_mul_of_nonneg_right (abs_sub_round (u.dot v / u.sq)) hu.le
  have he (x : ℝ) : |x| * u.sq = |x * u.sq| := by rw [abs_mul, abs_of_pos hu]
  rw [he, sub_mul, div_mul_cancel₀ _ hu.ne'] at hb
  rw [dot_add, dot_scale, ← Vec.sq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans_eq (by ring)

/-- Cross-product squared length lower bound, by shifting along u. -/
private lemma areaLower (A : Mat ℝ) (u : Vec ℤ) (hu : 0 < (phys A u).sq) (b : ℝ)
    (hmin : ∀ v w, det ⟨u,v,w⟩ = 1 → b ≤ (phys A v).sq)
    (v w : Vec ℤ) (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).sq * (b - (phys A u).sq/4) ≤ ((phys A u).cross (phys A v)).sq := by
  obtain ⟨n, hn⟩ := shift _ (phys A v) hu
  have hv := hmin (v + u.scale n) w (by simpa [det, add_cross, scale_cross, dot_add, dot_scale] using h)
  rw [phys_add_scale] at hv
  have hs := sq_cross (phys A u) (phys A v + (phys A u).scale (n:ℝ))
  rw [cross_add, cross_scale, cross_self, scale_zero, add_zero] at hs
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left hv hu.le, hn]

private lemma areaArea (u v w : Vec ℝ) :
    (u.cross v).sq * (u.cross w).sq - ((u.cross v).dot (u.cross w))^2 =
      (u.dot (v.cross w))^2 * u.sq := by
  rw [← sq_cross, cross_cross, Vec.dot_comm _ u, dot_self_cross, zero_scale, sub_zero,
    sq_scale, Vec.dot_comm _ w, dot_cross_rotate]

private lemma areaCalc {a b c e f : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : a * (b-a/4) ≤ c) (hc' : c ≤ a*b)
    (he : a * (b-a/4) ≤ e) (hf : f ≤ c^2 / 4)
    (hvol : c*e - f = 108*a) :
    a * (b-a/4)^2 ≤ 144 := by
  have hcp : 0 < c := (mul_pos ha (by linarith : 0 < b-a/4)).trans_le hc
  have hc3 : c ≤ 3 * (a * (b-a/4)) := by
    linarith [mul_le_mul_of_nonneg_left hab ha.le, sq_nonneg a]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hf, hvol, mul_le_mul_of_nonneg_left he hcp.le,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc3)]

private lemma sizeCalc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : a * (b-a/4)^2 ≤ 144) :
    a ≤ 7.72 ∧ (1 ≤ 0.114 * a ^ 2 → b ≤ 7.72) := by
  have ha7 : a ≤ 7.72 := by
    by_contra! hn
    have : (7.72 : ℝ) * 5^2 ≤ a * (b-a/4)^2 :=
      mul_le_mul hn.le (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num) ha.le
    linarith
  refine ⟨ha7, fun hlo => ?_⟩
  by_contra! hn
  have ha2 : 2.96 ≤ a := by
    apply (sq_le_sq₀ (by norm_num) ha.le).mp
    linarith
  have h' : a * (7.72 - a/4)^2 ≤ 144 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) ha.le) h
  have hp : 0 ≤ 7.72^2 - 7.72/2*(a+2.96) + (a^2 + a*2.96 + 2.96^2)/16 := by
    linarith [sq_nonneg a]
  linarith only [h', mul_nonneg (sub_nonneg.mpr ha2) hp]

/-- Find a short vector and (unless this one is very short) a second.
They form part of a unimodular basis.

Choose the first two basis vectors u,v minimizing squared lengths a,b
lexicographically. The squared length c of u × v satisfies
`a*(b-a/4) ≤ c ≤ a*b`, since shifting v by multiples of u cannot
improve it. The same lower bound holds for u × w, with any choice of
last basis vector w. Adjust w by multiples of v so inner product
of these two cross products is at most c/2 in absolute value.
Thus the Gram determinant of the two (equal to `108*a`) is at
least `3/4 * (a*(b-a/4))^2`. -/
theorem hermite (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (A.mulVec B.a.cast).sq ≤ 7.72 ∧
      (1 ≤ 0.114 * (A.mulVec B.a.cast).sq ^ 2 → (A.mulVec B.b.cast).sq ≤ 7.72) := by
  obtain ⟨B, hB, hab, hmin⟩ := shortest A hA
  refine ⟨B, hB, ?_⟩
  have ha : 0 < (phys A B.a).sq := by
    have hx := det_bound ⟨phys A B.a, phys A B.b, phys A B.c⟩
    dsimp only [det] at hx
    rw [phys_vol A (show det ⟨B.a, B.b, B.c⟩ = 1 from hB), hA] at hx
    exact pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 108).trans_le hx)
      (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))
  apply sizeCalc ha hab
  have hc := areaLower A B.a ha _ hmin B.b B.c hB
  have hcp := (mul_pos ha (by linarith)).trans_le hc
  obtain ⟨n, hn⟩ := shift _ ((phys A B.a).cross (phys A B.c)) hcp
  let w := B.c + B.b.scale n
  have hw : det ⟨B.a, B.b, w⟩ = 1 := by
    simpa [det, w, cross_add, cross_scale] using hB
  have hw' : det ⟨B.a, w, -B.b⟩ = 1 := by
    dsimp only [det]
    rw [cross_neg, cross_anticomm]
    exact hw
  have hvol := areaArea (phys A B.a) (phys A B.b) (phys A w)
  rw [phys_vol A hw, hA] at hvol
  refine areaCalc ha hab hc ?_ (areaLower A B.a ha _ hmin _ _ hw') ?_ hvol
  · rw [sq_cross]
    exact sub_le_self _ (sq_nonneg _)
  · rwa [phys_add_scale, cross_add, cross_scale]

end OAI.NumberTheory.Beal.Klein
