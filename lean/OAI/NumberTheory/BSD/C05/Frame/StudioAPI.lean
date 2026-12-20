module
public import OAI.NumberTheory.BSD.C05.Frame.Studio
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.GFrame
open Paints

class Palette : Prop where
  size_push {T : Studio} (s : T.State) (x : T.F) : size (s.push x) = size x
  dist_push {T : Studio} (s : T.State) (x y : T.F) : dist (s.push x) (s.push y) ≤ dist x y
  ok_push {T : Studio} (s : T.State) {x : T.F} : T.ok x → s.ok (s.push x)
  le_D_push {T : Studio} (s : T.State) {X : T.P.Swatch} {x : T.F} :
    0 ≤ X → T.ok x → T.D x X ≤ s.D (s.push x) X
  ok_dil {T : Studio} (s : T.State) {x : s.F} (r : ℝ) : s.ok x → s.ok (dil r x)
  D_dil {T : Studio} (s : T.State) {r : ℝ} {x : s.F} :
    0 ≤ r → s.ok x → ∀ X, s.D (dil r x) X = r * s.D x X
  cen_mark {T : Studio} (s : T.State) (z : s.Z) : s.cen (s.mark z) = z
  pair_mark {T : Studio} (s : T.State) (x : s.F) (z : s.Z) : pair x (s.mark z) = ⟪s.cen x, z⟫
  ok_mark {T : Studio} (s : T.State) (z : s.Z) : s.ok (s.mark z)
  D_mark {T : Studio} (s : T.State) (z : s.Z) (X : T.P.Swatch) :
    s.D (s.mark z) X = ⟪z, s.g X⟫
  pair_slide {T : Studio} (s : T.State) (x : s.F) (z : s.Z) (y : s.F) : pair (s.slide x z) y = pair x y + ⟪z, s.cen y⟫
  ok_slide {T : Studio} (s : T.State) {x : s.F} : s.ok x → ∀ z, s.ok (s.slide x z)
  D_slide {T : Studio} (s : T.State) {x : s.F} :
    s.ok x → ∀ z X, s.D (s.slide x z) X = s.D x X + ⟪z, s.g X⟫
  ok_prox {T : Studio} (s : T.State) {X : T.P.Swatch} {x : s.F} :
    0 ≤ X → s.ok x → s.ok (s.prox X x)
  prox_support {T : Studio} (s : T.State) {X : T.P.Swatch} {x y : s.F} :
    0 ≤ X → s.ok x → s.ok y → s.D y X + pair x y ≤ pair (s.prox X x) y
  prox_hit {T : Studio} (s : T.State) {X : T.P.Swatch} {x : s.F} :
    0 ≤ X → s.ok x →
      s.D (s.prox X x) X + pair x (s.prox X x) = size (s.prox X x)^2
  prox_zero {T : Studio} (s : T.State) {X : T.P.Swatch} : 0 ≤ X → s.prox X 0 = s.G X
  continuousOn_G {T : Studio} (s : T.State) : ContinuousOn s.G (Set.Ici 0)
  G_smul {T : Studio} (s : T.State) {r : ℝ} {X : T.P.Swatch} : 0 ≤ r → 0 ≤ X → s.G (r • X) = dil r (s.G X)
  G_bound {T : Studio} (s : T.State) : ∃ C : ℝ, ∀ X : T.P.Swatch, 0 ≤ X → size (s.G X) ≤ C * ‖X‖
  G_bonus {T : Studio} (s : T.State) {X Y : T.P.Swatch} : 0 ≤ X → 0 ≤ Y → s.b X Y ≤ s.D (s.G X) Y

namespace Studio.State
export Palette
  (size_push dist_push ok_push le_D_push ok_dil D_dil cen_mark pair_mark
  ok_mark D_mark pair_slide ok_slide D_slide ok_prox prox_support prox_hit
  prox_zero continuousOn_G G_smul G_bound G_bonus)
end Studio.State

class Refinery : Prop where
  /-- Finite simultaneous centralization. -/
  finite {C ε : ℝ} (N : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {T : Studio} (s : T.State) {X : T.P.Swatch}, 0 ≤ X →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ N →
      ∀ y : ι → s.F, (∀ i, s.ok (y i)) → (∀ i, size (y i) ≤ C) →
      (∀ i, -δ ≤ s.D (y i) X) → size (s.G X) ≤ δ →
      ∃ (t : T.State) (r : Travel s t),
        size (t.G X) ≤ ε ∧ ∀ i, t.res (r.move (y i)) ≤ ε
  /-- More precise one-flag centralization preserving pairings. -/
  prox_refine {T : Studio} (s : T.State) {X : T.P.Swatch} {y : s.F} (hX : 0 ≤ X) (hy : s.ok y)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : T.State) (r : Travel s t) (H : s.F),
      s.ok H ∧ dist H (s.prox X y) ≤ ε ∧
      t.res (r.move H) = 0 ∧
      dist (r.move H) (t.prox X (r.move y)) ≤ ε ∧
      (∀ z, pair (r.move H) (r.move z) = pair H z)
  /-- Centralization from tangent estimates for prox (end of perturbation step). -/
  tangent {C ε : ℝ} (N : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {T : Studio} (s : T.State) {X : T.P.Swatch}, 0 ≤ X →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ N →
      ∀ (u : s.F) (v y : ι → s.F), s.ok u → (∀ i, s.ok (v i)) →
      (∀ i, size (y i) ≤ C) → (∀ i, dist (v i) u ≤ h * size (y i)) →
      ∃ (t : T.State) (r : Travel s t),
        size (t.G X) ≤ dist (s.prox X u) u + ε ∧
        ∀ i, (t.res (r.move (y i))) ^ 2 ≤
          2 * ((size (y i)) ^ 2 -
            (pair (s.prox X (v i)) (y i) - pair (s.prox X u) (y i)) / h) + ε

namespace Studio.State
export Refinery
  (finite prox_refine tangent)
end Studio.State

private lemma exists_nonneg_diff (P : Paint) (X : P.Swatch) :
    ∃ Y : P.Swatch, 0 ≤ Y ∧ ∃ Z : P.Swatch, 0 ≤ Z ∧ X = Y - Z :=
  ⟨‖X‖ • 1, P.smul_nonneg (norm_nonneg _) P.one_nonneg, _,
   sub_nonneg.mpr (P.le_norm_smul_one X), (sub_sub_cancel ..).symm⟩

private lemma pair_mono {A B : Type*} [Cat A] [Cat B] (p : A → B)
    (hsize : ∀ x, size (p x) = size x) (hdist : ∀ x y, dist (p x) (p y) ≤ dist x y)
    (x y : A) : pair x y ≤ pair (p x) (p y) := by
  rw [pair_eq, pair_eq, hsize, hsize]
  gcongr
  exact hdist x y

private lemma dil_transport {A B : Type*} [Cone A] [Cone B] (p : A → B)
    (hsize : ∀ x, size (p x) = size x)
    (hpair : ∀ x y, pair x y ≤ pair (p x) (p y))
    {r : ℝ} (hr : 0 ≤ r) (x : A) : p (dil r x) = dil r (p x) := by
  have hp := hpair (dil r x) x
  rw [pair_dil_left hr, pair_self] at hp
  have h : (r * size x)^2 ≤ pair (p (dil r x)) (dil r (p x)) := by
    rw [pair_dil_right hr]
    calc
      _ = r * (r * size x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hr
  apply eq_of_pair
  · rw [hsize, size_dil hr]; exact h
  · rw [size_dil hr, hsize]; exact h

variable {T : Studio}
namespace Studio.State

variable (s : T.State)
variable {X Y : T.P.Swatch} {r : ℝ} {x y : s.F}
variable [Palette]

lemma le_pair_push (x y : T.F) : pair x y ≤ pair (s.push x) (s.push y) :=
  pair_mono _ s.size_push s.dist_push x y

lemma push_dil (hr : 0 ≤ r) (x : T.F) : s.push (dil r x) = dil r (s.push x) :=
  dil_transport _ s.size_push s.le_pair_push hr x

@[fun_prop] lemma continuous_push : Continuous s.push :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using s.dist_push x y)).continuous

lemma push_zero : s.push 0 = 0 := by rw [← size_eq_zero, s.size_push, size_zero]

/-! ## The center -/

lemma pair_mark' (z : s.Z) (x : s.F) : pair (s.mark z) x = ⟪z, s.cen x⟫ := by
  rw [pair_comm, s.pair_mark, real_inner_comm]

lemma pair_mark_mark (z w : s.Z) : pair (s.mark z) (s.mark w) = ⟪z, w⟫ := by
  rw [s.pair_mark, s.cen_mark]

lemma size_mark (z : s.Z) : size (s.mark z) = ‖z‖ := by
  have h := s.pair_mark_mark z z
  rw [pair_self, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (size_nonneg _) (norm_nonneg _)).mp h

lemma mark_zero : s.mark 0 = 0 := by rw [← size_eq_zero, s.size_mark, norm_zero]

lemma dist_mark (z w : s.Z) : dist (s.mark z) (s.mark w) = dist z w := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, s.size_mark, s.size_mark,
      s.pair_mark_mark, dist_eq_norm, norm_sub_sq_real]
  ring

@[fun_prop] lemma continuous_mark : Continuous s.mark :=
  (isometry_iff_dist_eq.mpr s.dist_mark).continuous

lemma mark_smul (hr : 0 ≤ r) (z : s.Z) : s.mark (r • z) = dil r (s.mark z) := by
  apply pair_ext; intro x
  rw [pair_dil_left hr, s.pair_mark', s.pair_mark', real_inner_smul_left]

lemma cen_zero : s.cen 0 = 0 := by rw [← s.mark_zero, s.cen_mark]

lemma cen_dil (hr : 0 ≤ r) (x : s.F) : s.cen (dil r x) = r • s.cen x := by
  apply ext_inner_right ℝ; intro z
  rw [real_inner_smul_left, ← s.pair_mark, ← s.pair_mark, pair_dil_left hr]

lemma cen_slide (x : s.F) (z : s.Z) : s.cen (s.slide x z) = s.cen x + z := by
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, ← s.pair_mark, s.pair_slide, s.pair_mark, s.cen_mark]

lemma dist_cen (x y : s.F) : dist (s.cen x) (s.cen y) ≤ dist x y := by
  have h := (abs_le.mp (abs_pair_sub_left x y (s.mark (s.cen x - s.cen y)))).2
  rw [s.size_mark, s.pair_mark, s.pair_mark, ← inner_sub_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm] at h
  cash only [h, dist_nonneg (x := x) (y := y)]

@[fun_prop] lemma continuous_cen : Continuous s.cen :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using s.dist_cen x y)).continuous

lemma norm_cen (x : s.F) : ‖s.cen x‖ ≤ size x := by simpa [s.cen_zero, dist_origin] using s.dist_cen x 0

lemma pair_slide' (x y : s.F) (z : s.Z) : pair x (s.slide y z) = pair x y + ⟪s.cen x, z⟫ := by
  rw [pair_comm, s.pair_slide, pair_comm, real_inner_comm]

lemma size_slide_sq (x : s.F) (z : s.Z) :
    size (s.slide x z)^2 = size x ^ 2 + 2 * ⟪s.cen x, z⟫ + ‖z‖ ^ 2 := by
  rw [← pair_self, s.pair_slide, s.pair_slide', pair_self, s.cen_slide, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm z]
  ring

lemma size_slide (x : s.F) (z : s.Z) : size (s.slide x z) = dist x (s.mark (-z)) := by
  rw [← sq_eq_sq₀ (size_nonneg _) dist_nonneg, dist_sq_eq, s.size_slide_sq,
      s.size_mark, s.pair_mark, inner_neg_right, norm_neg]
  ring

lemma size_slide_neg (x : s.F) (z : s.Z) : size (s.slide x (-z)) = dist x (s.mark z) := by
  rw [s.size_slide, neg_neg]

/-! ## Orthogonal splitting -/

omit [Palette] in lemma res_nonneg (x : s.F) : 0 ≤ s.res x := dist_nonneg

@[fun_prop] lemma continuous_res : Continuous s.res := by unfold res; fun_prop

lemma res_le (x : s.F) (z : s.Z) : s.res x ≤ dist x (s.mark z) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [res, dist_sq_eq, dist_sq_eq, s.size_mark, s.size_mark, s.pair_mark, s.pair_mark,
      real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖s.cen x - z‖
  rw [norm_sub_sq_real] at h
  linarith only [h]

lemma res_triangle (x y : s.F) : s.res x ≤ dist x y + s.res y :=
  (s.res_le x (s.cen y)).trans (dist_triangle ..)

lemma res_le_size (x : s.F) : s.res x ≤ size x := by simpa [s.mark_zero, dist_origin] using s.res_le x 0

lemma res_mark (z : s.Z) : s.res (s.mark z) = 0 := by rw [res, s.cen_mark, dist_self]

lemma res_dil (hr : 0 ≤ r) (x : s.F) : s.res (dil r x) = r * s.res x := by
  unfold res
  rw [s.cen_dil hr, s.mark_smul hr, dist_dil hr]

lemma size_split (x : s.F) : size x ^ 2 = ‖s.cen x‖ ^ 2 + s.res x ^ 2 := by
  rw [res, dist_sq_eq, s.size_mark, s.pair_mark, real_inner_self_eq_norm_sq]
  ring

lemma dist_mark_split (x : s.F) (z : s.Z) :
    dist x (s.mark z) ^ 2 = dist (s.cen x) z ^ 2 + s.res x ^ 2 := by
  rw [dist_sq_eq, s.size_mark, s.pair_mark, s.size_split, dist_eq_norm, norm_sub_sq_real]
  ring

lemma size_center (x : s.F) : size (s.center x) = s.res x :=
  s.size_slide_neg _ _

lemma cen_center (x : s.F) : s.cen (s.center x) = 0 := by rw [center, s.cen_slide, add_neg_cancel]

lemma pair_split (x y : s.F) :
    pair x y = ⟪s.cen x, s.cen y⟫ + pair (s.center x) (s.center y) := by
  rw [center, s.pair_slide, s.cen_center, inner_zero_right, center, s.pair_slide', inner_neg_right]
  ring

lemma abs_pair_sub_cen (x y : s.F) :
    |pair x y - ⟪s.cen x, s.cen y⟫| ≤ s.res x * s.res y := by
  rw [s.pair_split, add_sub_cancel_left, ← s.size_center, ← s.size_center]
  exact abs_pair_le ..

lemma dist_split (x y : s.F) :
    dist x y ^ 2 = dist (s.cen x) (s.cen y) ^ 2 + dist (s.center x) (s.center y) ^ 2 := by
  rw [dist_sq_eq x, dist_sq_eq (s.center x), s.pair_split x, s.size_split x, s.size_split y,
      s.size_center, s.size_center, dist_eq_norm, norm_sub_sq_real]
  ring

lemma ok_center (hx : s.ok x) : s.ok (s.center x) := s.ok_slide hx _

lemma D_split (hx : s.ok x) (X : T.P.Swatch) :
    s.D x X = ⟪s.g X, s.cen x⟫ + s.D (s.center x) X := by
  rw [center, s.D_slide hx, inner_neg_left, real_inner_comm]; ring

lemma ok_zero : s.ok 0 := s.mark_zero ▸ s.ok_mark 0

lemma D_zero (X : T.P.Swatch) : s.D 0 X = 0 := by rw [← s.mark_zero, s.D_mark, inner_zero_left]

/-! ## Optimization -/

lemma dist_prox (hX : 0 ≤ X) (hx : s.ok x) (hy : s.ok y) :
    dist (s.prox X x) (s.prox X y) ≤ dist x y := by
  have h : dist (s.prox X x) (s.prox X y)^2 ≤ dist x y * dist (s.prox X x) (s.prox X y) := by
    refine le_trans ?_ (four_point ..)
    rw [dist_sq_eq]
    cash only [s.prox_hit hX hx, s.prox_hit hX hy, s.prox_support hX hx (s.ok_prox hX hy),
      s.prox_support hX hy (s.ok_prox hX hx), pair_comm (s.prox X y) (s.prox X x)]
  cash only [h, dist_nonneg (x := x) (y := y)]

lemma ok_G (hX : 0 ≤ X) : s.ok (s.G X) := by
  rw [← s.prox_zero hX]; exact s.ok_prox hX s.ok_zero

lemma G_support (hX : 0 ≤ X) (hx : s.ok x) : s.D x X ≤ pair (s.G X) x := by
  simpa [s.prox_zero hX] using s.prox_support hX s.ok_zero hx

lemma G_hit (hX : 0 ≤ X) : s.D (s.G X) X = size (s.G X)^2 := by
  simpa [s.prox_zero hX] using s.prox_hit hX s.ok_zero

lemma cen_G (hX : 0 ≤ X) : s.cen (s.G X) = s.g X := by
  apply ext_inner_right ℝ
  have hh (z : s.Z) : ⟪s.g X, z⟫ ≤ ⟪s.cen (s.G X), z⟫ := by
    rw [real_inner_comm, ← s.D_mark, ← s.pair_mark]
    exact s.G_support hX (s.ok_mark z)
  intro z
  refine le_antisymm ?_ (hh z)
  simpa using hh (-z)

lemma D_le (hX : 0 ≤ X) (hx : s.ok x) : s.D x X ≤ size (s.G X) * size x :=
  (s.G_support hX hx).trans (pair_le ..)

lemma G_zero : s.G 0 = 0 := by
  simpa using s.G_smul (r := 0) (X := 0) le_rfl le_rfl

lemma size_G_le (hX : 0 ≤ X) (hr : 0 ≤ r)
    (h : ∀ x, s.ok x → s.D x X ≤ r * size x) : size (s.G X) ≤ r := by
  cash only [hr, h _ (s.ok_G hX), s.G_hit hX]

lemma size_G_le_prox (hX : 0 ≤ X) (hx : s.ok x) : size (s.G X) ≤ dist (s.prox X x) x :=
  s.size_G_le hX dist_nonneg fun y hy =>
    by cash only [s.prox_support hX hx hy, abs_pair_sub_left (s.prox X x) x y]

lemma size_G_add_le (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    size (s.G (X + Y)) ≤ size (s.G X) + size (s.G Y) := by
  refine s.size_G_le (add_nonneg hX hY) (add_nonneg (size_nonneg _) (size_nonneg _)) fun y hy => ?_
  rw [map_add, add_mul]
  exact add_le_add (s.D_le hX hy) (s.D_le hY hy)

lemma norm_g_le (hX : 0 ≤ X) : ‖s.g X‖ ≤ size (s.G X) := by
  rw [← s.cen_G hX]; exact s.norm_cen _

lemma dist_G_mark (hX : 0 ≤ X) : dist (s.G X) (s.mark (s.g X)) = s.res (s.G X) := by
  rw [res, s.cen_G hX]

lemma b_le_pair (hX : 0 ≤ X) (hY : 0 ≤ Y) : s.b X Y ≤ pair (s.G X) (s.G Y) := by
  rw [pair_comm]
  exact (s.G_bonus hX hY).trans (s.G_support hY (s.ok_G hX))

lemma G_ei (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    size (s.G X)^2 + 2 * s.b X Y + dist (s.G (X + Y)) (s.G X)^2 ≤ size (s.G (X + Y))^2 := by
  have h := s.G_support (add_nonneg hX hY) (s.ok_G hX)
  rw [map_add, s.G_hit hX] at h
  rw [dist_sq_eq]
  cash only [h, s.G_bonus hX hY]

/-- Relative slope estimate. -/
lemma D_res_le (hX : 0 ≤ X) (hx : s.ok x) :
    s.D x X - ⟪s.g X, s.cen x⟫ ≤ s.res (s.G X) * s.res x := by
  rw [← s.cen_G hX]
  exact (sub_le_sub_right (s.G_support hX hx) _).trans (abs_le.mp (s.abs_pair_sub_cen ..)).2

lemma G_res_hit (hX : 0 ≤ X) :
    s.D (s.G X) X - ⟪s.g X, s.cen (s.G X)⟫ = s.res (s.G X) ^ 2 := by
  rw [← s.cen_G hX, s.G_hit hX, s.size_split, real_inner_self_eq_norm_sq, add_sub_cancel_left]

lemma res_G_le (hX : 0 ≤ X) (hr : 0 ≤ r)
    (h : ∀ x, s.ok x → s.D x X - ⟪s.g X, s.cen x⟫ ≤ r * s.res x) : s.res (s.G X) ≤ r := by
  cash only [hr, h _ (s.ok_G hX), s.G_res_hit hX]

lemma res_G_add_le (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    s.res (s.G (X + Y)) ≤ s.res (s.G X) + s.res (s.G Y) := by
  refine s.res_G_le (add_nonneg hX hY) (add_nonneg (s.res_nonneg _) (s.res_nonneg _)) fun y hy => ?_
  rw [map_add, map_add, inner_add_left, add_mul, add_sub_add_comm]
  exact add_le_add (s.D_res_le hX hy) (s.D_res_le hY hy)

lemma res_G_smul (hr : 0 ≤ r) (hX : 0 ≤ X) :
    s.res (s.G (r • X)) = r * s.res (s.G X) := by
  rw [s.G_smul hr hX, s.res_dil hr]

lemma b_res_le (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    s.b X Y - ⟪s.g X, s.g Y⟫ ≤ s.res (s.G X) * s.res (s.G Y) := by
  rw [← s.cen_G hX, ← s.cen_G hY]
  exact (sub_le_sub_right (s.b_le_pair hX hY) _).trans (abs_le.mp (s.abs_pair_sub_cen ..)).2

lemma G_res_ei (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    s.res (s.G X)^2 + (s.b X Y - ⟪s.g X, s.g Y⟫)
      ≤ s.res (s.G (X + Y)) * s.res (s.G X) := by
  refine le_trans ?_ (s.D_res_le (add_nonneg hX hY) (s.ok_G hX))
  rw [map_add, map_add, inner_add_left, add_sub_add_comm, s.G_res_hit hX]
  rw [s.cen_G hX, real_inner_comm]
  gcongr
  exact s.G_bonus hX hY

end Studio.State

namespace Travel

variable {s t : T.State} (r : Travel s t)

lemma le_pair_move (x y : s.F) : pair x y ≤ pair (r.move x) (r.move y) :=
  pair_mono _ r.size_move r.dist_move x y

lemma move_dil {a : ℝ} (ha : 0 ≤ a) (x : s.F) : r.move (dil a x) = dil a (r.move x) :=
  dil_transport _ r.size_move r.le_pair_move ha x

@[fun_prop] lemma continuous_move : Continuous r.move :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using r.dist_move x y)).continuous

lemma move_zero : r.move 0 = 0 := by rw [← size_eq_zero, r.size_move, size_zero]

variable [Palette]

lemma res_move (x : s.F) : t.res (r.move x) ≤ s.res x :=
  (t.res_le _ (r.up (s.cen x))).trans (by rw [← r.move_mark]; exact r.dist_move ..)

lemma norm_up (z : s.Z) : ‖r.up z‖ = ‖z‖ := by
  rw [← t.size_mark, ← r.move_mark, r.size_move, s.size_mark]

lemma inner_cen_up (x : s.F) (z : s.Z) :
    ⟪t.cen (r.move x), r.up z⟫ = ⟪s.cen x, z⟫ := by
  have h (w : s.Z) : ⟪s.cen x, w⟫ ≤ ⟪t.cen (r.move x), r.up w⟫ := by
    rw [← s.pair_mark, ← t.pair_mark, ← r.move_mark]
    exact r.le_pair_move ..
  exact le_antisymm (by simpa using h (-z)) (h z)

lemma inner_up (z w : s.Z) : ⟪r.up z, r.up w⟫ = ⟪z, w⟫ := by
  simpa [r.move_mark, s.cen_mark, t.cen_mark] using r.inner_cen_up (s.mark z) w

lemma inner_g_up (X : T.P.Swatch) (z : s.Z) :
    ⟪t.g X, r.up z⟫ = ⟪s.g X, z⟫ := by
  have h (Y : T.P.Swatch) (hY : 0 ≤ Y) (w : s.Z) : ⟪w, s.g Y⟫ ≤ ⟪r.up w, t.g Y⟫ := by
    rw [← s.D_mark, ← t.D_mark, ← r.move_mark]
    exact r.le_D_move hY (s.ok_mark _)
  have e (Y : T.P.Swatch) (hY : 0 ≤ Y) : ⟪r.up z, t.g Y⟫ = ⟪z, s.g Y⟫ :=
    le_antisymm (by simpa using h Y hY (-z)) (h Y hY z)
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := exists_nonneg_diff T.P X
  rw [real_inner_comm, real_inner_comm z _, map_sub, map_sub, inner_sub_right, inner_sub_right,
      e Y hY, e Z hZ]

lemma norm_g_sq (X : T.P.Swatch) :
    ‖t.g X‖ ^ 2 = ‖s.g X‖ ^ 2 + ‖t.g X - r.up (s.g X)‖ ^ 2 := by
  rw [norm_sub_sq_real, r.inner_g_up, r.norm_up, real_inner_self_eq_norm_sq]
  ring

lemma G_move {X : T.P.Swatch} (hX : 0 ≤ X) :
    size (s.G X)^2 + dist (t.G X) (r.move (s.G X))^2 ≤ size (t.G X)^2 := by
  have h := (r.le_D_move hX (s.ok_G hX)).trans
    (t.G_support hX (r.ok_move (s.ok_G hX)))
  rw [s.G_hit hX] at h
  rw [dist_sq_eq, r.size_move]
  cash only [h]

include r

lemma norm_g_mono (X : T.P.Swatch) : ‖s.g X‖ ≤ ‖t.g X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [r.norm_g_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma size_G_mono {X : T.P.Swatch} (hX : 0 ≤ X) : size (s.G X) ≤ size (t.G X) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (r.G_move hX)) (size_nonneg _)

lemma b_mono {X Y : T.P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) : s.b X Y ≤ t.b X Y := by
  suffices 0 ≤ (t.b - s.b) X Y from sub_nonneg.mp this
  refine T.P.euler_nonneg_of_probe ?_ hX hY
  intro i j x y
  rw [Biform.sub_apply, sub_nonneg]
  by_cases h : i = j
  · subst j
    rw [s.b_same, t.b_same]
    have := T.P.k_pos i
    gcongr
    exact r.norm_g_mono _
  · rw [s.b_diff h, t.b_diff h]

end Travel

lemma Studio.State.b_mono [Palette] (s : T.State) {t : T.State} (r : Travel s t)
    {X Y : T.P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) : s.b X Y ≤ t.b X Y :=
  r.b_mono hX hY

end OAI.NumberTheory.BSD.GFrame

/-! ## Slow automation -/

namespace OAI.NumberTheory.BSD

open MeasureTheory

lemma Slow.subtype {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : Slow f) {p : F → Prop} (h : ∀ x, p (f x)) :
    Slow (fun x => (⟨f x, h x⟩ : Subtype p)) := by
  refine ⟨hf.growth, fun s _ => ?_⟩
  borelize F (s : Type _)
  let u := fun x : s => f x
  have hu : StronglyMeasurable u := hf.onSep s
  let := hu.isSeparable_range.secondCountableTopology
  have hv : StronglyMeasurable (Set.rangeFactorization u) := hu.measurable.subtype_mk.stronglyMeasurable
  have hw (y : Set.range u) : p y := by obtain ⟨_,x,rfl⟩ := y; exact h x
  exact (continuous_subtype_val.subtype_mk hw).comp_stronglyMeasurable hv

namespace GFrame
open Paints

variable {T : Studio} {E : Type*} [PseudoMetricSpace E]

@[fun_prop] lemma Travel.slow_move {s t : T.State} (r : Travel s t)
    {f : E → s.F} (hf : Slow f) : Slow (fun x => r.move (f x)) :=
  Slow.comp (Slow.of_continuous_dist r.continuous_move Slow.id.size 0 (fun y => (r.size_move y).le)) hf

namespace Studio.State

variable [Palette] (s : T.State)

@[fun_prop] lemma slow_push {f : E → T.F} (hf : Slow f) : Slow (fun x => s.push (f x)) :=
  Slow.comp (Slow.of_continuous_dist s.continuous_push Slow.id.size 0 (fun y => (s.size_push y).le)) hf

@[fun_prop] lemma slow_mark {z : E → s.Z} (hz : Slow z) : Slow (fun x => s.mark (z x)) :=
  Slow.comp (Slow.of_continuous_dist s.continuous_mark Slow.id.norm 0 (fun y => (s.size_mark y).le)) hz

variable {f : E → s.F}

@[fun_prop] lemma slow_cen (hf : Slow f) : Slow (fun x => s.cen (f x)) :=
  Slow.comp (Slow.of_continuous s.continuous_cen Slow.id.size s.norm_cen) hf

@[fun_prop] lemma slow_res (hf : Slow f) : Slow (fun x => s.res (f x)) :=
  hf.dist (s.slow_mark (s.slow_cen hf))

@[fun_prop] lemma slow_slide (hf : Slow f) {z : E → s.Z} (hz : Slow z) :
    Slow (fun x => s.slide (f x) (z x)) :=
  hf.cadd (s.slow_mark hz)

@[fun_prop] lemma slow_center (hf : Slow f) : Slow (fun x => s.center (f x)) :=
  s.slow_slide hf (s.slow_cen hf).neg

omit [Palette] in
lemma G_psdRetract (X : T.P.Swatch) : s.G (T.P.psdRetract X) = s.G X :=
  s.G_here (T.P.psdRetract_nonneg X)

@[fun_prop] lemma continuous_G : Continuous s.G :=
  (s.continuousOn_G.comp_continuous T.P.continuous_psdRetract T.P.psdRetract_nonneg).congr
    s.G_psdRetract

lemma slow_G_fun : Slow s.G := by
  obtain ⟨C,hC⟩ := s.G_bound
  refine Slow.of_continuous_dist s.continuous_G
    ((Slow.const C).mul T.P.slow_psdRetract.norm) 0 (fun X => ?_)
  rw [← s.G_psdRetract X]
  exact hC _ (T.P.psdRetract_nonneg X)

@[fun_prop] lemma slow_G {f : E → T.P.Swatch} (hf : Slow f) :
    Slow (fun x => s.G (f x)) :=
  s.slow_G_fun.comp hf

lemma slow_prox {X : T.P.Swatch} (hX : 0 ≤ X) (hf : Slow f) (hok : ∀ x, s.ok (f x)) :
    Slow (fun x => s.prox X (f x)) := by
  have h : LipschitzWith 1 (fun y : Subtype s.ok => s.prox X y) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa [Subtype.dist_eq] using s.dist_prox hX y.2 z.2
  exact ((Slow.of_lipschitz h).comp (hf.subtype hok) :)

end Studio.State
end GFrame
end OAI.NumberTheory.BSD
