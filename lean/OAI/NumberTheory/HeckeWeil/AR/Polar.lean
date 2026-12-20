module

public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs

/-!
# Pointed metric geometry and polarization

Basic API for `size`, `pair`, `halfChord`. Also re-export chord, convexity,
four-point results from the CAT library in `OAI.NumberTheory.Transcendence`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval Topology

export OAI.NumberTheory.Transcendence.Schanuel.CAT (cn eq_chord chord_zero chord_one chord_same
  chord_symm dist_chord_left dist_chord_right dist_chord_time dist_chord_tip
  dist_chord_le chord_convexComb chord_chord_tip continuous_chord
  halfTime coe_halfTime symm_halfTime Geoconvex Projects cross cross_le abs_cross_le)

lemma tendsto_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} {l : Filter ι} {f : ι → A} {g : ι → B} {a : A} {b : B}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => op (f i) (g i)) l (𝓝 (op a b)) :=
  (h.tendsto _).comp (hf.prodMk_nhds hg)

lemma continuous_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} [TopologicalSpace ι] {f : ι → A} {g : ι → B}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => op (f i) (g i)) :=
  h.comp (hf.prodMk hg)

variable {X : Type*} [MetricSpace X]

section
variable [Zero X]

lemma dist_origin (x : X) : dist x 0 = size x := rfl
lemma dist_origin_left (x : X) : dist 0 x = size x := dist_comm ..

lemma size_nonneg (x : X) : 0 ≤ size x := dist_nonneg
lemma size_pos {x : X} : 0 < size x ↔ x ≠ 0 := dist_pos
@[simp] lemma size_zero : size (0 : X) = 0 := dist_self _
@[simp] lemma size_eq_zero {x : X} : size x = 0 ↔ x = 0 := dist_eq_zero

lemma size_triangle (x y : X) : size x ≤ dist x y + size y := dist_triangle ..
lemma abs_size_sub (x y : X) : |size x - size y| ≤ dist x y := abs_dist_sub_le ..
lemma dist_le_size_add (x y : X) : dist x y ≤ size x + size y := dist_triangle_right ..

@[fun_prop] lemma continuous_size : Continuous (size : X → ℝ) :=
  continuous_id.dist continuous_const

lemma _root_.Filter.Tendsto.size {ι : Type*} {l : Filter ι}
    {f : ι → X} {a : X}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => size (f i)) l (𝓝 (size a)) :=
  (continuous_size.tendsto _).comp hf

@[fun_prop] lemma _root_.Continuous.size {ι : Type*} [TopologicalSpace ι]
    {f : ι → X}
    (hf : Continuous f) :
    Continuous (fun i => size (f i)) :=
  continuous_size.comp hf

lemma pair_eq (x y : X) :
    pair x y = (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2 := rfl

lemma dist_sq_eq (x y : X) :
    dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  rw [pair]; ring

lemma pair_comm (x y : X) : pair x y = pair y x := by
  rw [pair, pair, add_comm, dist_comm]

@[simp] lemma pair_self (x : X) : pair x x = size x ^ 2 := by
  rw [pair, dist_self]; ring

@[simp] lemma pair_zero_right (x : X) : pair x 0 = 0 := by
  rw [pair, size_zero, dist_origin]; ring

@[simp] lemma pair_zero_left (x : X) : pair 0 x = 0 := by rw [pair_comm, pair_zero_right]

lemma pair_le (x y : X) : pair x y ≤ size x * size y := by
  have h := sq_le_sq' (abs_le.mp (abs_size_sub x y)).1 (abs_le.mp (abs_size_sub x y)).2
  rw [pair]; linarith

lemma abs_pair_le (x y : X) : |pair x y| ≤ size x * size y := by
  refine abs_le.mpr ⟨?_, pair_le ..⟩
  have h := pow_le_pow_left₀ dist_nonneg (dist_le_size_add x y) 2
  rw [pair]; linarith

lemma eq_of_pair {x y : X} (hx : size x ^ 2 ≤ pair x y) (hy : size y ^ 2 ≤ pair x y) :
    x = y := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]; linarith

lemma pair_ext {x y : X} (h : ∀ z, pair x z = pair y z) : x = y := by
  apply eq_of_pair
  · rw [pair_comm, ← h, pair_self]
  · rw [h, pair_self]

@[fun_prop] lemma continuous_pair : Continuous (fun p : X × X => pair p.1 p.2) := by
  unfold pair
  fun_prop

lemma _root_.Filter.Tendsto.pair {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair a b)) :=
  tendsto_op AR.pair continuous_pair hf hg

@[fun_prop] lemma _root_.Continuous.pair {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => pair (f i) (g i)) :=
  continuous_op AR.pair continuous_pair hf hg

lemma cross_eq (x y z w : X) :
    cross x y z w = pair x z + pair y w - pair y z - pair x w := by
  rw [cross]; simp only [pair]; ring

lemma pair_sub_eq (x y z : X) : pair x z - pair y z = cross x y z 0 := by
  rw [cross_eq]; simp

variable [Space X]

lemma four_point (x y z w : X) :
    pair x z + pair y w - pair y z - pair x w ≤ dist x y * dist z w := by
  rw [← cross_eq]
  exact cross_le ..

lemma abs_pair_sub_left (x y z : X) :
    |pair x z - pair y z| ≤ dist x y * size z := by
  rw [pair_sub_eq]
  exact abs_cross_le ..

lemma abs_pair_sub_right (x y z : X) :
    |pair x y - pair x z| ≤ size x * dist y z := by
  rw [pair_comm x, pair_comm x, mul_comm]
  exact abs_pair_sub_left ..

lemma size_chord_le (x y : X) (t : I) :
    size (chord x y t) ≤ (1 - (t : ℝ)) * size x + t * size y := by
  simpa only [chord_same, dist_origin] using dist_chord_le x y 0 0 t

lemma size_sq_chord_le (x y : X) (t : I) :
    size (chord x y t) ^ 2 ≤
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  simpa only [dist_origin_left] using cn x y t 0

@[simp] lemma size_chord_origin (x : X) (t : I) :
    size (chord 0 x t) = t * size x := by
  rw [size, dist_chord_left, dist_origin_left]

lemma chord_origin_pair_le (x y : X) (t : I) :
    t * pair x y ≤ pair (chord 0 x t) y := by
  have h := cn 0 x t y
  rw [dist_comm y, dist_sq_eq, size_chord_origin, dist_origin, dist_comm y x,
    dist_sq_eq, dist_origin_left] at h
  linarith

end

variable [Space X]

lemma halfChord_eq (x y : X) : halfChord x y = chord x y halfTime := rfl

lemma halfChord_comm (x y : X) : halfChord x y = halfChord y x :=
  chord_halfTime_symm ..

@[simp] lemma halfChord_self (x : X) : halfChord x x = x := chord_same ..

@[simp] lemma dist_halfChord_left (x y : X) : dist (halfChord x y) x = dist x y / 2 := by
  rw [halfChord_eq, dist_chord_left, coe_halfTime]
  ring

@[simp] lemma dist_halfChord_right (x y : X) : dist (halfChord x y) y = dist x y / 2 := by
  rw [halfChord_comm, dist_halfChord_left, dist_comm]

lemma half_cn (x y z : X) : dist z (halfChord x y) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [halfChord_eq]
  refine (cn ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma dist_halfChord_le (x y z w : X) :
    dist (halfChord x y) (halfChord z w) ≤ (dist x z + dist y w) / 2 := by
  rw [halfChord_eq, halfChord_eq]
  refine (dist_chord_le ..).trans_eq ?_
  rw [coe_halfTime]
  ring

@[fun_prop] lemma continuous_halfChord : Continuous (fun p : X × X => halfChord p.1 p.2) :=
  continuous_chord continuous_fst continuous_snd continuous_const

lemma _root_.Filter.Tendsto.halfChord {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => halfChord (f i) (g i)) l (𝓝 (halfChord a b)) :=
  tendsto_op AR.halfChord continuous_halfChord hf hg

@[fun_prop] lemma _root_.Continuous.halfChord {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => halfChord (f i) (g i)) :=
  continuous_op AR.halfChord continuous_halfChord hf hg

end OAI.NumberTheory.HeckeWeil.AR
