module

public import OAI.NumberTheory.HeckeWeil.AR.Polar

/-!
# Cone arithmetic

Radial linearity follows by applying chord comparison to both
variables on the segment toward the origin; the overall comparison
is an equality by joint dilation. Radial linearity then upgrades
the squared size chord estimate to equality. Thus pairing against
a fixed test vector becomes a concave function.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cone X] {s t : ℝ}

@[simp] lemma dil_zero_left (x : X) : dil 0 x = 0 := dil_nonpos le_rfl x
@[simp] lemma dil_one_eq (x : X) : dil 1 x = x := dil_one x

lemma size_dil (ht : 0 ≤ t) (x : X) : size (dil t x) = t * size x := by
  simpa [abs_of_nonneg ht, dist_origin] using dist_dil_self ht (le_refl 0) x

@[simp] lemma dil_zero (t : ℝ) : dil t (0 : X) = 0 := by
  rcases le_total 0 t with h | h
  · rw [← size_eq_zero, size_dil h, size_zero, mul_zero]
  · exact dil_nonpos h _

@[simp] lemma dil_max_zero (t : ℝ) (x : X) : dil (max t 0) x = dil t x := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, dil_zero_left, dil_nonpos h]

lemma dil_dil (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil t (dil s x) = dil (t * s) x :=
  (dil_mul ht hs x).symm

lemma dil_comm (t s : ℝ) (x : X) : dil t (dil s x) = dil s (dil t x) := by
  rw [← dil_max_zero t, ← dil_max_zero s, ← dil_max_zero s (dil t x),
    ← dil_max_zero t, dil_dil (le_max_right ..) (le_max_right ..),
    dil_dil (le_max_right ..) (le_max_right ..), mul_comm]

lemma inv_dil_dil (ht : 0 < t) (x : X) : dil t⁻¹ (dil t x) = x := by
  rw [dil_dil (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', dil_one]

lemma dil_inv_dil (ht : 0 < t) (x : X) : dil t (dil t⁻¹ x) = x :=
  (dil_comm ..).trans (inv_dil_dil ht x)

lemma dil_injective (ht : 0 < t) : Function.Injective (dil t : X → X) :=
  Function.LeftInverse.injective (inv_dil_dil ht)

lemma dist_to_dil (ht : 0 ≤ t) (x : X) : dist (dil t x) x = |t - 1| * size x := by
  simpa using dist_dil_self ht zero_le_one x

lemma chord_zero_left (x : X) (t : I) : chord 0 x t = dil t x := by
  symm
  apply eq_chord
  · rw [dist_origin, size_dil t.2.1, dist_origin_left]
  · rw [dist_origin_left, dist_to_dil t.2.1, abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub]

lemma chord_zero_right (x : X) (t : I) : chord x 0 t = dil (1 - (t : ℝ)) x := by
  rw [← chord_symm, chord_zero_left, unitInterval.coe_symm_eq]

lemma dil_chord (t : ℝ) (x y : X) (u : I) :
    dil t (chord x y u) = chord (dil t x) (dil t y) u := by
  rcases le_total t 0 with h | h
  · simp [dil_nonpos h]
  · apply eq_chord
    · rw [dist_dil h, dist_dil h, dist_chord_left, mul_left_comm]
    · rw [dist_dil h, dist_dil h, dist_chord_right, mul_left_comm]

lemma dist_dil_all (t : ℝ) (x y : X) :
    dist (dil t x) (dil t y) = max t 0 * dist x y := by
  simpa using dist_dil (le_max_right t 0) x y

lemma dist_dil_self_all (t s : ℝ) (x : X) :
    dist (dil t x) (dil s x) = |max t 0 - max s 0| * size x := by
  simpa using dist_dil_self (le_max_right t 0) (le_max_right s 0) x

@[fun_prop] lemma continuous_dil : Continuous (fun p : ℝ × X => dil p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g (q : ℝ × X) := max q.1 0 * dist q.2 p.2 + |max q.1 0 - max p.1 0| * size p.2
  have gc : Continuous g := by unfold g; fun_prop
  have gp : g p = 0 := by simp [g]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_)
    (show Tendsto g (𝓝 p) (𝓝 0) from gp ▸ gc.tendsto p)
  refine (dist_triangle (dil q.1 q.2) (dil q.1 p.2) (dil p.1 p.2)).trans_eq ?_
  rw [dist_dil_all, dist_dil_self_all]

lemma _root_.Filter.Tendsto.dil {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {g : ι → X} {a : ℝ} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => dil (f i) (g i)) l (𝓝 (dil a b)) :=
  tendsto_op AR.dil continuous_dil hf hg

@[fun_prop] lemma _root_.Continuous.dil {ι : Type*} [TopologicalSpace ι]
    {f : ι → ℝ} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => dil (f i) (g i)) :=
  continuous_op AR.dil continuous_dil hf hg

lemma pair_dil (ht : 0 ≤ t) (x y : X) :
    pair (dil t x) (dil t y) = t ^ 2 * pair x y := by
  rw [pair, size_dil ht, size_dil ht, dist_dil ht, pair]
  ring

lemma pair_dil_left (ht : 0 ≤ t) (x y : X) : pair (dil t x) y = t * pair x y := by
  have small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (a b : X) :
      pair (dil s a) b = s * pair a b := by
    have H (p q : X) : s * pair p q ≤ pair (dil s p) q := by
      simpa only [chord_zero_left] using chord_origin_pair_le p q ⟨s, hs.le, hs'⟩
    refine le_antisymm ?_ (H ..)
    have h := H b (dil s a)
    rw [pair_dil hs.le, pair_comm b, pair_comm b, sq, mul_assoc] at h
    exact le_of_mul_le_mul_left h hs
  rcases ht.eq_or_lt with h | h
  · subst t; simp
  rcases le_total t 1 with h' | h'
  · exact small h h' x y
  · have e := small (inv_pos.mpr h) (inv_le_one_of_one_le₀ h') (dil t x) y
    rw [inv_dil_dil h] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

lemma pair_dil_right (ht : 0 ≤ t) (x y : X) : pair x (dil t y) = t * pair x y := by
  rw [pair_comm, pair_dil_left ht, pair_comm]

/-- CN equality about the origin (test CN also against twice the chord point). -/
lemma size_sq_chord (x y : X) (t : I) :
    size (chord x y t) ^ 2 =
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  refine (size_sq_chord_le ..).antisymm ?_
  have e (m z : X) :
      dist (dil 2 m) z ^ 2 = 2 * dist m z ^ 2 + 2 * size m ^ 2 - size z ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, size_dil (by norm_num), pair_dil_left (by norm_num)]
    ring
  have h := cn x y t (dil 2 (chord x y t))
  rw [e, e, e, dist_self, dist_chord_left, dist_chord_right] at h
  linarith

lemma pair_chord_left (x y : X) (t : I) :
    pair (chord x y t) x = (1 - (t : ℝ)) * size x ^ 2 + t * pair x y := by
  rw [pair, dist_chord_left, size_sq_chord, pair]; ring

lemma pair_chord_right (x y : X) (t : I) :
    pair (chord x y t) y = (1 - (t : ℝ)) * pair x y + t * size y ^ 2 := by
  rw [pair, dist_chord_right, size_sq_chord, pair]; ring

lemma pair_chord (x y z : X) (t : I) :
    (1 - (t : ℝ)) * pair x z + t * pair y z ≤ pair (chord x y t) z := by
  have h := cn x y t z
  rw [dist_comm z, dist_comm z, dist_comm z] at h
  rw [pair, pair, pair, size_sq_chord]
  linarith

lemma cadd_eq (x y : X) : cadd x y = dil 2 (chord x y halfTime) := rfl

lemma cadd_comm (x y : X) : cadd x y = cadd y x := by rw [cadd, cadd, halfChord_comm]

@[simp] lemma cadd_zero (x : X) : cadd x 0 = x := by
  rw [cadd_eq, chord_zero_right, coe_halfTime, dil_dil (by norm_num) (by norm_num)]
  norm_num

@[simp] lemma zero_cadd (x : X) : cadd 0 x = x := by rw [cadd_comm, cadd_zero]

lemma cadd_self (x : X) : cadd x x = dil 2 x := by rw [cadd, halfChord_self]

lemma dil_cadd (t : ℝ) (x y : X) : dil t (cadd x y) = cadd (dil t x) (dil t y) := by
  rw [cadd_eq, cadd_eq, dil_comm, dil_chord]

@[fun_prop] lemma continuous_cadd : Continuous (fun p : X × X => cadd p.1 p.2) :=
  continuous_const.dil continuous_halfChord

lemma _root_.Filter.Tendsto.cadd {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => cadd (f i) (g i)) l (𝓝 (cadd a b)) :=
  tendsto_op AR.cadd continuous_cadd hf hg

@[fun_prop] lemma _root_.Continuous.cadd {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => cadd (f i) (g i)) :=
  continuous_op AR.cadd continuous_cadd hf hg

lemma dist_cadd_le (x y z w : X) :
    dist (cadd x y) (cadd z w) ≤ dist x z + dist y w := by
  rw [cadd, cadd, dist_dil (by norm_num)]
  linarith [dist_halfChord_le x y z w]

lemma size_sq_cadd (x y : X) :
    size (cadd x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * pair x y := by
  rw [cadd_eq, size_dil (by norm_num), mul_pow, size_sq_chord, coe_halfTime, pair]
  ring

/-- Superadditivity; for the equality case see `Flat`. -/
lemma pair_cadd (x y z : X) : pair x z + pair y z ≤ pair (cadd x y) z := by
  have h := pair_chord x y z halfTime
  rw [coe_halfTime] at h
  rw [cadd_eq, pair_dil_left (by norm_num)]
  linarith

lemma pair_cadd_left (x y : X) :
    pair (cadd x y) x = size x ^ 2 + pair x y := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_left, coe_halfTime]
  ring

lemma pair_cadd_right (x y : X) :
    pair (cadd x y) y = pair x y + size y ^ 2 := by
  rw [cadd_eq, pair_dil_left (by norm_num), pair_chord_right, coe_halfTime]
  ring

@[simp] lemma dist_cadd_left (x y : X) : dist (cadd x y) x = size y := by
  apply (sq_eq_sq₀ dist_nonneg (size_nonneg y)).mp
  rw [dist_sq_eq, size_sq_cadd, pair_cadd_left]
  ring

@[simp] lemma dist_cadd_right (x y : X) : dist (cadd x y) y = size x := by
  rw [cadd_comm, dist_cadd_left]

lemma size_cadd_le (x y : X) : size (cadd x y) ≤ size x + size y := by
  simpa using size_triangle (cadd x y) y

lemma eq_cadd {x y z : X}
    (h : size z ^ 2 + size x ^ 2 + size y ^ 2 + 2 * pair x y ≤
      2 * (pair x z + pair y z)) : z = cadd x y := by
  symm
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq, size_sq_cadd]
  linarith [pair_cadd x y z]

lemma chord_eq_cadd (x y : X) (t : I) :
    chord x y t = cadd (dil (1 - (t : ℝ)) x) (dil t y) := by
  have ht := unitInterval.nonneg t
  have hs := unitInterval.one_minus_nonneg t
  apply eq_cadd
  rw [size_sq_chord, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_comm x (chord ..), pair_comm y,
    pair_chord_left, pair_chord_right, dist_sq_eq]
  exact le_of_eq (by ring)

lemma dil_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dil (s + t) x = cadd (dil s x) (dil t x) := by
  have h := add_nonneg hs ht
  apply eq_cadd
  rw [size_dil h, size_dil hs, size_dil ht, pair_dil_left hs, pair_dil_right ht,
    pair_dil_left hs, pair_dil_left ht, pair_dil_right h, pair_self]
  exact le_of_eq (by ring)

end OAI.NumberTheory.HeckeWeil.AR
