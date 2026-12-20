module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Room

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Arena

open OAI.NumberTheory.BSD.RADCOM.Gauss

universe u v w

open Room
open Valid

variable {κ : Bool → ℝ} (A : Arena κ) (h : A.Grade) {X : A.T}

local notation "R" => (A.room h)
local notation "F" => Room.F (A.room h)

/-- Twice the gap (at candidate y). -/
def deficit (X : A.T) (a b c y : F) : ℝ :=
  ‖A.opt h X a b c‖^2 + ‖y‖^2 - 2 * A.score h X a b c y

@[simp] theorem score_zeros (X : A.T) (y : F) :
    A.score h X 0 0 0 y = A.d h y X := by simp [score]

theorem score_last (X : A.T) (a b c y : F) :
    A.score h X a b c y = A.score h X a b 0 y + c ⬝ y := by simp [score]

section

variable [A.Valid]

@[simp] theorem d_zero (X : A.T) : A.d h 0 X = 0 := by
  simpa only [scale_zero, zero_mul] using d_scale h le_rfl 0 X

@[simp] theorem d_embed (X : A.T) (z : (R).Z) :
    A.d h ((R).embed z) X = ⟪A.g h X, z⟫ := by
  simpa only [shift_zero, d_zero, zero_add] using d_shift h z 0 X

theorem score_scale (X : A.T) (a b c : F) {t : ℝ} (ht : 0 ≤ t) (y : F) :
    A.score h X a b c ((R).scale t y) = t * A.score h X a b c y := by
  simp only [score, d_scale _ ht, scaleR ht, mul_add]

variable (hX : A.good X)
include hX

theorem slope (a b c y : F) :
    A.score h X a b c y ≤ ‖A.opt h X a b c‖ * ‖y‖ :=
  (support h hX a b c y).trans (cs ..)

theorem bound_opt {a b c : (A.room h).F} {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ y : F, A.score h X a b c y ≤ t * ‖y‖) :
    ‖A.opt h X a b c‖ ≤ t :=
  cancel_sq ht (by rw [← score_opt h hX]; exact hs _)

theorem dist_le_deficit (a b c y : F) :
    dist (A.opt h X a b c) y ^ 2 ≤ A.deficit h X a b c y := by
  rw [sqdist, deficit]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (support h hX ..) zero_le_two) _

theorem deficit_nn (a b c y : F) : 0 ≤ A.deficit h X a b c y :=
  (sq_nonneg _).trans (A.dist_le_deficit h hX ..)

theorem deficit_opt (a b c : F) :
    A.deficit h X a b c (A.opt h X a b c) = 0 := by
  rw [deficit, score_opt h hX, two_mul, sub_self]

/-- Add two gap estimates at each other's optimizer. -/
theorem cross (a b c c' : F) :
    let y := A.opt h X a b c
    let y' := A.opt h X a b c'
    A.deficit h X a b c y' + A.deficit h X a b c' y ≤ 2 * (dist c c' * dist y y') := by
  intro y y'
  have e := A.deficit_opt h hX a b c
  have e' := A.deficit_opt h hX a b c'
  unfold deficit score at *
  linear_combination e + e' + 2 * ((R).cs4 c c' y y')

theorem dist_opt (a b c c' : F) :
    dist (A.opt h X a b c) (A.opt h X a b c') ≤ dist c c' := by
  apply cancel_sq dist_nonneg
  have h₁ := A.dist_le_deficit h hX a b c (A.opt h X a b c')
  have h₂ := A.dist_le_deficit h hX a b c' (A.opt h X a b c)
  rw [dist_comm] at h₂
  linear_combination (h₁ + h₂ + A.cross h hX a b c c') / 2

theorem deficit_change (a b c c' : F) :
    A.deficit h X a b c (A.opt h X a b c') ≤ 2 * dist c c' ^ 2 := by
  refine (le_add_of_nonneg_right (A.deficit_nn h hX ..)).trans
    ((A.cross h hX a b c c').trans ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.dist_opt h hX ..) dist_nonneg)
    zero_le_two

theorem norm_opt (a b c : F) :
    ‖A.opt h X a b c‖ ≤ ‖c‖ + ‖A.opt h X a b 0‖ :=
  (tri _ _).trans (add_le_add (A.dist_opt h hX a b c 0) le_rfl)

/-- Removing a charge costs distance to the optimizer when bounding slope. -/
theorem norm_uncharge (a b c : F) :
    ‖A.opt h X a b 0‖ ≤ dist (A.opt h X a b c) c := by
  refine A.bound_opt h hX dist_nonneg fun y => ?_
  refine le_trans ?_ (diff _ c y)
  rw [le_sub_iff_add_le, ← score_last]
  exact support h hX ..

/-! ## Uncharged optimizer -/

theorem d_G : A.d h (A.G h X) X = ‖A.G h X‖^2 := by
  simpa only [G, score_zeros] using score_opt h hX 0 0 0

theorem d_le (a : F) : A.d h a X ≤ A.G h X ⬝ a := by
  simpa only [G, score_zeros] using support h hX 0 0 0 a

theorem d_slope (a : F) : A.d h a X ≤ ‖A.G h X‖ * ‖a‖ :=
  (A.d_le h hX _).trans (cs ..)

theorem bound_G {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ y : F, A.d h y X ≤ t * ‖y‖) :
    ‖A.G h X‖ ≤ t :=
  cancel_sq ht (by rw [← A.d_G h hX]; exact hs _)

theorem proj_G : (R).proj (A.G h X) = A.g h X := by
  have ge z : ⟪A.g h X,z⟫ ≤ ⟪(R).proj (A.G h X),z⟫ := by
    rw [← d_embed, ← embedR]
    exact A.d_le h hX _
  exact ext_inner_right ℝ fun z => le_antisymm (by simpa using ge (-z)) (ge z)

theorem norm_g : ‖A.g h X‖ ≤ ‖A.G h X‖ :=
  A.proj_G h hX ▸ norm_proj _

theorem norm_G_add {Y : A.T} (hY : A.good Y) :
    ‖A.G h (X + Y)‖ ≤ ‖A.G h X‖ + ‖A.G h Y‖ := by
  refine A.bound_G h (good_add hX hY) (add_nonneg (nn _) (nn _)) fun y => ?_
  rw [map_add, add_mul]
  exact add_le_add (A.d_slope h hX _) (A.d_slope h hY _)

theorem G_smul {t : ℝ} (ht : 0 ≤ t) : A.G h (t • X) = (R).scale t (A.G h X) := by
  have hd := good_smul ht hX
  have h₁ := A.d_le h hd ((R).scale t (A.G h X))
  rw [d_scale _ ht, map_smul, smul_eq_mul, A.d_G h hX] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (A.d_le h hX (A.G h (t • X))) ht
  rw [← smul_eq_mul, ← map_smul, A.d_G h hd, ← dot_scale _ ht, Room.symm] at h₂
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [sqdist, norm_scale ht]
  linear_combination h₁ + h₂

theorem norm_G_smul {t : ℝ} (ht : 0 ≤ t) : ‖A.G h (t • X)‖ = t * ‖A.G h X‖ := by
  rw [A.G_smul h hX ht, norm_scale ht]

/-! ## A refinement -/

/-- For a candidate y with near-neutral score and slope, one step
towards simultaneous centralization. The error incurred depends on
the distance from the candidate to the additionally charged optimizer. -/
theorem one_more (a b y : F) {ε} (hε : 0 < ε) :
    ∃ (h' : A.Grade) (m : A.Move h h'),
      ‖A.opt h' X (m.tr a) (m.tr b) 0‖ ≤ dist (A.opt h X a b y) y + ε ∧
      (A.room h').off (m.tr y) ≤ dist (A.opt h X a b y) y + ε := by
  obtain ⟨h',m,z,h₁,h₂,-⟩ := Valid.refine h hX a b y hε
  refine ⟨h',m,?_,?_⟩
  · rw [add_comm]
    exact (A.norm_uncharge h' hX _ _ (m.tr y)).trans
      ((dist_triangle _ _ _).trans (add_le_add h₁ (m.dist_tr ..)))
  · apply (off_tri _ (m.tr (A.opt h X a b y))).trans
    rw [dist_comm]
    exact add_le_add (m.dist_tr ..) ((off_dist _ z).trans h₂)

/-- Estimate for this distance. -/
theorem dist_charge (a b y : F) :
    dist (A.opt h X a b y) y ^ 2 ≤ ‖A.opt h X a b 0‖^2 +
      2 * (‖A.opt h X a b 0‖ * ‖y‖ - A.score h X a b 0 y) := by
  apply (A.dist_le_deficit h hX ..).trans
  rw [deficit, score_last _ _ X a b y y, self]
  have z := pow_le_pow_left₀ (nn _) (A.norm_opt h hX a b y) 2
  linear_combination z

end

/-! ## Transport -/

namespace Move

variable {A h} {h' : A.Grade} (m : A.Move h h')

theorem score_tr (hX : A.good X) (a b c y : F) :
    A.score h X a b c y ≤ A.score h' X (m.tr a) (m.tr b) (m.tr c) (m.tr y) :=
  add_le_add (add_le_add (add_le_add (m.d_tr hX _) (m.dot_tr ..))
    (m.dot_tr ..)) (m.dot_tr ..)

theorem score_tr_zero (hX : A.good X) (a b y : F) :
    A.score h X a b 0 y ≤ A.score h' X (m.tr a) (m.tr b) 0 (m.tr y) := by
  simpa only [tr_zero] using m.score_tr hX a b 0 y

theorem deficit_tr (hX : A.good X) (a b c y : F) :
    A.deficit h' X (m.tr a) (m.tr b) (m.tr c) (m.tr y) ≤ A.deficit h X a b c y +
      (‖A.opt h' X (m.tr a) (m.tr b) (m.tr c)‖ ^ 2 - ‖A.opt h X a b c‖ ^ 2) := by
  rw [deficit, deficit, norm_tr]
  linear_combination 2 * (m.score_tr hX a b c y)

variable [A.Valid]

theorem inner_g (hX : A.good X) (z : (R).Z) :
    ⟪A.g h' X, m.inc z⟫ = ⟪A.g h X,z⟫ := by
  have ge w : ⟪A.g h X,w⟫ ≤ ⟪A.g h' X, m.inc w⟫ := by
    simpa using m.d_tr hX ((R).embed w)
  exact le_antisymm (by simpa using ge (-z)) (ge z)

theorem dist_g_sq (hX : A.good X) :
    dist (A.g h' X) (m.inc (A.g h X)) ^ 2 = ‖A.g h' X‖ ^ 2 - ‖A.g h X‖ ^ 2 := by
  rw [ip_dist_sq, m.inner_g hX, real_inner_self_eq_norm_sq, norm_inc]
  ring

theorem dist_G_sq (hX : A.good X) :
    dist (A.G h' X) (m.tr (A.G h X)) ^ 2 ≤ ‖A.G h' X‖ ^ 2 - ‖A.G h X‖ ^ 2 := by
  have h := m.deficit_tr hX 0 0 0 (A.opt h X 0 0 0)
  simp only [tr_zero, A.deficit_opt _ hX, zero_add] at h
  exact (A.dist_le_deficit _ hX ..).trans h

end Move

end OAI.NumberTheory.BSD.RADCOM.Frames.Arena
