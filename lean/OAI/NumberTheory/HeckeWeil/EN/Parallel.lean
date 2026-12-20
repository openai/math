module
public import OAI.NumberTheory.HeckeWeil.AR.Busemann

/-!
# Parallel line criterion and axial structure

The axial pairing condition (`Line.Fits` here) is absolute under pointed isometry carrying
the line along; via Busemann limits, it's also closed convex and preserved by
contractions intertwining given equal-speed lines. If all points satisfy it,
Busemann flows towards the two ends realize translation.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open Filter Topology AR

/-- A line through zero, allowing zero speed. -/
structure Line (X : Type*) [Cat X] (c : ℝ) where
  /-- Point at the specified parameter. -/
  pt : ℝ → X
  zero : pt 0 = 0
  speed (t u) : dist (pt t) (pt u) = |t - u| * c

namespace Line
variable {X : Type*} [Cat X] {c : ℝ} (l : Line X c)

/-- Reverse orientation of the line. -/
abbrev rev : Line X c where
  pt t := l.pt (-t)
  zero := by rw [neg_zero, l.zero]
  speed t u := by rw [l.speed, show -t - -u = -(t - u) by ring, abs_neg]

lemma size_pt (t : ℝ) : size (l.pt t) = |t| * c := by rw [size, ← l.zero, l.speed, sub_zero]

lemma half (t) : halfChord (l.pt t) (l.pt (-t)) = 0 := by
  have h := half_cn (l.pt t) (l.pt (-t)) 0
  simp only [dist_origin_left, size_pt, speed, mul_pow, sq_abs] at h
  rw [← size_eq_zero]
  nlinarith

lemma pair_nonpos (x : X) (t) : pair x (l.pt t) + pair x (l.pt (-t)) ≤ 0 := by
  have h := half_cn (l.pt t) (l.pt (-t)) x
  rw [half, dist_origin, speed, mul_pow, sq_abs] at h
  simp only [pair, size_pt, mul_pow, sq_abs]
  linarith

/-- Positive ray (zero ray in the degenerate case). -/
def dir : Tits X where
  path t := l.pt (max t 0)
  nonpos _ ht := by rw [max_eq_right ht, l.zero]
  isRay _ _ hs ht := by simp [hs, ht, speed]

lemma dir_apply {t : ℝ} (ht : 0 ≤ t) : l.dir t = l.pt t := congrArg _ (max_eq_left ht)

lemma size_dir : size (l.dir 1) = c := by simp [dir_apply, size_pt]

/-- Speed-scaled Busemann pairing against positive end. -/
abbrev coord := rayPair l.dir

/-- Test for fitting: sum of the two Busemann pairings. -/
def window (x : X) := l.coord x + l.rev.coord x

lemma limit (x : X) :
    Tendsto (fun t => (pair x (l.pt t) + pair x (l.pt (-t))) / t) atTop (𝓝 (l.window x)) := by
  apply ((tendsto_pair_apply ..).add (tendsto_pair_apply ..)).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [dir_apply _ ht, dir_apply _ ht, pair_comm, pair_comm _ x, add_div]

lemma window_nonpos (x : X) : l.window x ≤ 0 :=
  le_of_tendsto (l.limit x) ((eventually_ge_atTop 0).mono fun _ ht =>
    div_nonpos_of_nonpos_of_nonneg (l.pair_nonpos ..) ht)

lemma window_le (x : X) (t : ℝ) :
    |t| * l.window x ≤ pair x (l.pt t) + pair x (l.pt (-t)) := by
  have h := add_le_add (rayPair_sandwich l.dir x (abs_nonneg t)).1
    (rayPair_sandwich l.rev.dir x (abs_nonneg t)).1
  rw [dir_apply _ (abs_nonneg _), dir_apply _ (abs_nonneg _), ← mul_add,
    pair_comm, pair_comm _ x] at h
  rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h ⊢; exact h
  · rw [add_comm, e]
    nth_rw 1 [show l.pt t = l.rev.pt (-t) by simp]
    rwa [e] at h

/-- Parallel in the sense of vanishing axial pairing defect. -/
def Fits (x : X) := ∀ t, pair x (l.pt t) + pair x (l.pt (-t)) = 0

lemma fits (x : X) : l.Fits x ↔ l.window x = 0 := by
  constructor
  · intro h; exact tendsto_nhds_unique (l.limit x) (by simp [h _])
  intro h t
  apply le_antisymm (l.pair_nonpos ..)
  simpa [h] using l.window_le x t

lemma closed : IsClosed {x | l.Fits x} := by
  simp_rw [fits]
  exact isClosed_eq ((continuous_rayPair _).add (continuous_rayPair _)) continuous_const

lemma convex {x y : X} (hx : l.Fits x) (hy : l.Fits y) (t) : l.Fits (chord x y t) := by
  rw [fits] at hx hy ⊢
  apply le_antisymm (l.window_nonpos ..)
  unfold window coord at *
  linarith [congrArg (fun z => (t : ℝ) * z) hx, congrArg (fun z => (t : ℝ) * z) hy,
    rayPair_chord l.dir x y t, rayPair_chord l.rev.dir x y t]

lemma coord_le {Y : Type*} [Cat Y] (k : Line Y c) {x : X} {y : Y}
    (h : ∀ t, dist y (k.pt t) ≤ dist x (l.pt t)) : l.coord x ≤ k.coord y := by
  apply le_of_tendsto_of_tendsto (tendsto_rayPair ..) (tendsto_rayPair ..)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [dir_apply _ ht, dir_apply _ ht, size_pt, size_pt, dist_comm, dist_comm _ y]
  gcongr
  exact h _

lemma fits_of_le {Y : Type*} [Cat Y] (k : Line Y c) {x : X} {y : Y}
    (h : ∀ t, dist y (k.pt t) ≤ dist x (l.pt t)) (hx : l.Fits x) : k.Fits y := by
  rw [fits] at hx ⊢
  exact le_antisymm (k.window_nonpos y)
    (hx ▸ add_le_add (l.coord_le k h) (l.rev.coord_le k.rev fun t => h (-t)))

/-- Flow towards the positive (if `t ≥ 0`) or negative end. -/
def slide (x : X) (t : ℝ) := if 0 ≤ t then flow l.dir x t else flow l.rev.dir x (-t)

lemma slide_zero (t : ℝ) : l.slide 0 t = l.pt t := by
  unfold slide
  split
  · rw [flow_zero, dir_apply _ (by assumption)]
  · rw [flow_zero, dir_apply _ (by linarith)]
    simp

variable (full : ∀ x, l.Fits x)
include full

lemma neg_coord (x : X) : l.rev.coord x = -l.coord x :=
  eq_neg_of_add_eq_zero_left ((add_comm ..).trans ((l.fits x).mp (full x)))

lemma coord_slide (x : X) (t : ℝ) :
    l.coord (l.slide x t) = l.coord x + c ^ 2 * t := by
  unfold slide
  split
  · rw [coord, rayPair_flow _ _ (by assumption), size_dir, mul_comm]
  · rw [← neg_inj, neg_add, ← neg_coord l full, ← neg_coord l full, coord,
      rayPair_flow _ _ (by linarith), size_dir, neg_mul, mul_comm]

lemma upper (x y : X) (t : ℝ) :
    dist (l.slide x t) y ^ 2 ≤ dist x y ^ 2 + 2 * t * (l.coord x - l.coord y) + c ^ 2 * t ^ 2 := by
  unfold slide
  split
  · refine (dist_sq_flow_le _ _ _ (by assumption)).trans ?_
    rw [size_dir, mul_pow t, mul_comm (t ^ 2)]
  · refine (dist_sq_flow_le _ _ _ (by linarith)).trans ?_
    rw [size_dir, ← coord, neg_coord _ full, neg_coord _ full]
    exact le_of_eq (by ring)

lemma slide_slide (x : X) (s t) : l.slide (l.slide x s) t = l.slide x (s + t) := by
  have h := l.upper full (l.slide x s) (l.slide x (s + t)) t
  have g := l.upper full x (l.slide x (s + t)) s
  have f := l.upper full x x (s + t)
  rw [dist_self, dist_comm] at f
  simp only [coord_slide _ full] at g h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

/-- Under full parallelism: translations parallel to the line. -/
abbrev axial : Axial X where
  rate := c ^ 2
  rate_nonneg := sq_nonneg c
  len := l.coord
  len_zero := rayPair_origin _
  shift := l.slide
  shift_zero x := by simp [slide]
  shift_shift := l.slide_slide full
  len_shift := l.coord_slide full
  dist_sq_shift x y t := by
    apply le_antisymm (l.upper full ..)
    have h := l.upper full (l.slide x t) y (-t)
    rw [coord_slide _ full, slide_slide _ full, add_neg_cancel,
      show l.slide x 0 = x by simp [slide]] at h
    linarith

end Line

end OAI.NumberTheory.HeckeWeil.Ent.Extract
