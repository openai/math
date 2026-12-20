module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Optimize

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Arena

open OAI.NumberTheory.BSD.RADCOM.Gauss

universe u v w

open Room Valid

variable {κ : Bool → ℝ} (A : Arena κ) (h : A.Grade)

local notation "F" => Room.F (A.room h)
local notation "R" => (A.room h)

/-- Optimizer with one charge. -/
def Y (X : A.T) (a : F) := A.opt h X 0 0 a

/-- Missing response in the q direction. -/
def drop (X : A.T) (a b q : F) (t : ℝ) : ℝ :=
  ‖q‖^2 - (A.Y h X b ⬝ q - A.Y h X a ⬝ q) / t

theorem single (X : A.T) (a y : F) :
    A.score h X 0 0 a y = A.d h y X + a ⬝ y := by simp [score]

variable [A.Valid] {X : A.T} (hX : A.good X)
include hX

theorem support_Y (a y : F) :
    A.d h y X + a ⬝ y ≤ A.Y h X a ⬝ y := by
  rw [← single]
  exact support h hX ..

theorem Y_eq (a : F) :
    A.d h (A.Y h X a) X + a ⬝ A.Y h X a = ‖A.Y h X a‖^2 := by
  rw [← single]
  exact score_opt h hX ..

theorem norm_Y (a : F) : ‖A.Y h X a‖ ≤ ‖a‖ + ‖A.G h X‖ :=
  A.norm_opt h hX 0 0 a

theorem dist_Y (a b : F) :
    dist (A.Y h X a) (A.Y h X b) ≤ dist a b :=
  A.dist_opt h hX ..

theorem lip_Y : LipschitzWith 1 (A.Y h X) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by rw [NNReal.coe_one, one_mul]; exact A.dist_Y h hX ..

theorem norm_G_Y (a : F) : ‖A.G h X‖ ≤ dist (A.Y h X a) a :=
  A.norm_uncharge h hX 0 0 a

theorem drop_bounds {t : ℝ} (ht : 0 < t) (a b q : F)
    (hd : dist b a ≤ t * ‖q‖) :
    0 ≤ A.drop h X a b q t ∧ A.drop h X a b q t ≤ 2 * ‖q‖^2 := by
  have hle := (abs_diff (A.Y h X b) (A.Y h X a) q).trans
    (mul_le_mul_of_nonneg_right ((A.dist_Y h hX ..).trans hd) (nn q))
  obtain ⟨l,r⟩ := abs_le.mp hle
  rw [drop]
  constructor
  · rw [sub_nonneg, div_le_iff₀ ht]
    linear_combination r
  · rw [sub_le_comm, le_div_iff₀ ht]
    linear_combination l

/-! ## Subtracting the center

Given charge a, introduce a second charge, negative an element z of the center.
-/

omit [A.Valid] hX in
theorem score_sub (X : A.T) (a : F) (z : (R).Z) (y : F) :
    A.score h X a ((R).embed (-z)) 0 y =
      A.score h X 0 0 a y - (R).embed z ⬝ y := by
  simp [score, dot_embed, sub_eq_add_neg]

theorem slope_sub (a : F) (z : (R).Z) :
    ‖A.opt h X a ((R).embed (-z)) 0‖ ≤ dist (A.Y h X a) ((R).embed z) := by
  refine A.bound_opt h hX dist_nonneg fun y => ?_
  rw [score_sub]
  exact (sub_le_sub_right (support h hX ..) _).trans (diff (A.Y h X a) _ y)

theorem undo_sub (a : F) (z : (R).Z) :
    ‖A.G h X‖ ≤ ‖A.opt h X a ((R).embed (-z)) 0‖ + dist ((R).embed z) a := by
  refine A.bound_G h hX (add_nonneg (nn _) dist_nonneg) fun y => ?_
  have s := A.slope h hX a ((R).embed (-z)) 0 y
  rw [score_sub, single] at s
  linear_combination s + diff ((R).embed z) a y

theorem sub_shift (a : F) (z : (R).Z) (y : F) :
    - A.deficit h X 0 0 a y ≤
      2 * A.score h X a ((R).embed (-z)) 0 ((R).shift (-z) y) := by
  have hd := A.deficit_nn h hX 0 0 a ((R).embed z)
  rw [deficit, single, d_embed, norm_embed, Room.symm a, dot_embed] at hd
  have hs := sq_nonneg (dist y ((R).embed z))
  rw [sqdist, norm_embed, Room.symm y, dot_embed] at hs
  rw [score_sub, single, d_shift, Room.symm a, dot_shift, Room.symm y a,
      Room.symm _ ((R).shift ..), dot_shift, Room.symm y ((R).embed _), dot_embed,
      proj_embed, inner_neg_left, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, deficit, single]
  linear_combination hd + hs

/-- The candidate after translating and dividing by t. -/
def velocity (t : ℝ) (z : (R).Z) (y : F) : F :=
  (R).scale t⁻¹ ((R).shift (-z) y)

theorem sub_velocity {t : ℝ} (ht : 0 < t) (a : F) (z : (R).Z) (y : F) :
    - A.deficit h X 0 0 a y ≤
      2 * (t * A.score h X a ((R).embed (-z)) 0 (A.velocity h t z y)) := by
  rw [velocity, A.score_scale _ _ _ _ _ (inv_nonneg.mpr ht.le),
    mul_inv_cancel_left₀ ht.ne']
  exact A.sub_shift h hX ..

omit hX in
/-- Refinement with extra bounds on transported charge optimizer. -/
structure Anchor (X : A.T) (a : F) (t : ℝ) where
  h' : A.Grade
  m : A.Move h h'
  z : (A.room h').Z
  opt : dist (A.Y h' X (m.tr a)) (m.tr (A.Y h X a)) ≤ t^2
  central : dist ((A.room h').embed z) (m.tr (A.Y h X a)) ≤ t^2
  dot (y) : m.tr (A.Y h X a) ⬝ m.tr y ≤ A.Y h X a ⬝ y + t^2 * ‖y‖
  sq : ‖A.Y h' X (m.tr a)‖^2 - ‖A.Y h X a‖^2 ≤ t^2

theorem anchor (a : F) {t : ℝ} (ht : 0 < t) :
    Nonempty (A.Anchor h X a t) := by
  let r := ‖A.Y h X a‖
  have ht' : 0 < t^2 := pow_pos ht 2
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htend : Tendsto (fun ε : ℝ => (ε + r)^2 - r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, sub_self] using
      (((h0.add_const r).pow 2).sub_const (r^(2:ℕ)))
  have he := (htend.eventually (ge_mem_nhds ht')).and (h0.eventually (ge_mem_nhds ht'))
  obtain ⟨ε,⟨herr,hle⟩,hε⟩ := (he.and self_mem_nhdsWithin).exists
  obtain ⟨h',m,z,ho,hc,hd⟩ := Valid.refine h hX 0 0 a (ε := ε) hε
  rw [m.tr_zero] at ho
  rw [dist_comm] at hc
  refine ⟨⟨h',m,z,ho.trans hle,hc.trans hle,fun y => (hd y).trans ?_,?_⟩⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (nn y))
  · have h : ‖A.Y h' X (m.tr a)‖ ≤ ε + r := by
      rw [show r = _ from (m.norm_tr (A.Y h X a)).symm]
      exact (tri _ _).trans (add_le_add ho le_rfl)
    exact (sub_le_sub_right (pow_le_pow_left₀ (nn _) h 2) _).trans herr

omit hX

namespace Anchor

variable {A h} {a : (A.room h).F} {t : ℝ}
  (p : A.Anchor h X a t)

local notation "E" => (A.room (Anchor.h' p))

/-- Charges for the centered problem. -/
def fst := p.m.tr a
def snd := (E).embed (-p.z)

/-- A velocity, from a variation of charge to b. -/
def V (b : F) :=
  A.velocity p.h' t p.z (p.m.tr (A.Y h X b))

include hX

/-- The centered problem has small slope. -/
theorem slope :
    ‖A.opt p.h' X p.fst p.snd 0‖ ≤ 2 * t^2 := by
  apply (A.slope_sub _ hX p.fst p.z).trans
  rw [two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add p.opt p.central)

/-- Later undoing the centering. -/
theorem undo {h'' : A.Grade} (n : A.Move p.h' h'') :
    ‖A.G h'' X‖ ≤ ‖A.opt h'' X (n.tr p.fst) (n.tr p.snd) 0‖ +
      (t ^ 2 + dist (A.Y h X a) a) := by
  rw [snd, n.tr_embed, map_neg]
  refine (A.undo_sub h'' hX _ (n.inc p.z)).trans (add_le_add le_rfl ?_)
  rw [← n.tr_embed]
  exact (n.dist_tr ..).trans ((dist_triangle ..).trans
    (add_le_add p.central (p.m.dist_tr ..)))

variable (ht : 0 < t) {b q : (A.room h).F} (hd : dist b a ≤ t * ‖q‖)
include ht hd

theorem norm_V : ‖p.V b‖ ≤ ‖q‖ + t := by
  rw [V, velocity, norm_scale (inv_nonneg.mpr ht.le), norm_unshift,
    inv_mul_le_iff₀ ht, mul_add, ← pow_two]
  exact (dist_triangle_right _ _ _).trans (add_le_add
    ((p.m.dist_tr ..).trans ((A.dist_Y h hX _ _).trans hd)) p.central)

/-- The velocity nearly maximizes in the sense of small centered score. -/
theorem score_V :
    -(2 * ‖q‖^2 + 1) * t ≤ 2 * A.score p.h' X p.fst p.snd 0 (p.V b) := by
  apply le_of_mul_le_mul_left _ ht
  have d := p.m.deficit_tr hX 0 0 a (A.Y h X b)
  rw [Move.tr_zero] at d
  have e := A.deficit_change h hX 0 0 a b
  rw [dist_comm] at e
  have d' := d.trans (add_le_add e p.sq)
  rw [mul_left_comm t 2]
  refine le_trans ?_ (A.sub_velocity p.h' hX ht (p.m.tr a) _ _)
  linear_combination d' + 2 * (pow_le_pow_left₀ dist_nonneg hd 2)

/-- Proximity to desired flag q. -/
theorem dist_V :
    dist (p.V b) (p.m.tr q) ^ 2 ≤
      2 * A.drop h X a b q t + t * (6 * ‖q‖ + t) := by
  have e := diff ((E).embed p.z) (p.m.tr (A.Y h X a)) (p.m.tr q)
  rw [dot_embed, Move.norm_tr] at e
  have e' := e.trans (mul_le_mul_of_nonneg_right p.central (nn q))
  have i : (A.Y h X b ⬝ q - A.Y h X a ⬝ q) / t ≤
      p.V b ⬝ p.m.tr q + 2 * t * ‖q‖ := by
    rw [div_le_iff₀ ht, V, velocity, dot_scale _ (inv_nonneg.mpr ht.le),
      add_mul, mul_comm _ t, mul_inv_cancel_left₀ ht.ne', dot_shift, inner_neg_left]
    linear_combination e' + p.dot q + p.m.dot_tr (A.Y h X b) q
  rw [sqdist, Move.norm_tr, drop]
  linear_combination 2*i + pow_le_pow_left₀ (nn _) (p.norm_V hX ht hd) 2

end Anchor

end OAI.NumberTheory.BSD.RADCOM.Frames.Arena
