module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
namespace BSD.H2

open CAT

variable {G : Rig} {X : Raw G} {A B C D : G}

theorem cross_comm (x x' : X.pt A) (y y' : X.pt B) :
    cross x x' y y' = cross y y' x x' := by
  rw [cross, cross, ← X.dist_act (β_ A B), Device.act_braid, Device.act_braid]
  ring

theorem cross_symm (x x' : X.pt A) (y y' : X.pt B) :
    cross x' x y' y = cross x x' y y' := by
  rw [cross, cross, dist_comm, dist_comm x' x, dist_comm y' y]

@[simp] theorem cross_self_left (x : X.pt A) (y y' : X.pt B) :
    cross x x y y' = 0 := by simp [cross]

@[simp] theorem cross_self_right (x x' : X.pt A) (y : X.pt B) :
    cross x x' y y = 0 := by simp [cross]

@[simp] theorem cross_act_left (e : A ≅ C) (x x' : X.pt A) (y y' : X.pt B) :
    cross (e ◃ x) (e ◃ x') y y' = cross x x' y y' := by
  rw [cross, cross, ← Device.act_whiskerRight, ← Device.act_whiskerRight,
    Device.dist_act, Device.dist_act]

@[simp] theorem cross_act_right (x x' : X.pt A) (e : B ≅ C) (y y' : X.pt B) :
    cross x x' (e ◃ y) (e ◃ y') = cross x x' y y' := by
  rw [cross_comm, cross_act_left, cross_comm]

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.hCross {I : Type*} [TopologicalSpace I]
    {x x' : I → X.pt A} {y y' : I → X.pt B}
    (hx : Continuous x) (hx' : Continuous x') (hy : Continuous y) (hy' : Continuous y') :
    Continuous (fun i => cross (x i) (x' i) (y i) (y' i)) := by
  unfold cross; fun_prop

theorem cross_shift (x x' : X.pt A) (t : ℝ) (y y' : X.pt B) :
    cross x (shift t x') y y' = cross x x' y y' + t * (vol y' - vol y) := by
  rw [cross_symm, cross_symm x' x, cross, cross, Raw.shift_ten,
    dist_sq_shift, dist_sq_shift, Raw.vol_ten, Raw.vol_ten, Raw.mass_eq, Raw.mass_eq]
  ring

theorem cross_blk_left (s : SumFrame A B C) (x : X.pt A) (y : X.pt B) (x' y')
    (z z' : X.pt D) :
    cross s⟬x, y⟭ s⟬x', y'⟭ z z' =
      share A B * cross x x' z z' + share B A * cross y y' z z' := by
  rw [cross, cross, cross, Raw.blk_ten, Raw.blk_ten, Raw.dist_blk_sq, Raw.dist_blk_sq,
    share_tensor_right, share_tensor_right]
  linarith only [congrArg (· * dist z z' ^ 2) (add_share A B)]

theorem cross_blk_right (x x' : X.pt A) (s : SumFrame B C D) (y : X.pt B) (z : X.pt C)
    (y' z') :
    cross x x' s⟬y, z⟭ s⟬y', z'⟭ =
      share B C * cross x x' y y' + share C B * cross x x' z z' := by
  rw [cross_comm, cross_blk_left, cross_comm y, cross_comm z]

theorem cross_nonneg {x x' : X.pt A} {y y' : X.pt B} (hx : x ≤ x') (hy : y ≤ y') :
    0 ≤ cross x x' y y' := by
  have h := dist_sq_sort (x ⊗ₛ y) (x ⊗ₛ y') (x' ⊗ₛ y') (x ⊗ₛ y')
  have h₁ : x ⊗ₛ y ≤ x ⊗ₛ y' := Raw.ten_mono le_rfl hy
  have h₂ : x ⊗ₛ y' ≤ x' ⊗ₛ y' := Raw.ten_mono hx le_rfl
  rw [inf_eq_left.mpr h₁, inf_eq_right.mpr h₂, sup_eq_right.mpr h₁, sup_eq_left.mpr h₂,
    Device.dist_ten_left, Device.dist_ten_right, dist_self, dist_ten_sq] at h
  linarith only [h]

variable [X.Geo]

theorem cross_flip_right (x x' : X.pt A) (y y' : X.pt B) :
    cross x x' y' y = -cross x x' y y' := by
  rw [cross, cross, dist_comm y' y]
  linarith only [Raw.diagonals x x' y y']

theorem cross_flip_left (x x' : X.pt A) (y y' : X.pt B) :
    cross x' x y y' = -cross x x' y y' := by
  rw [cross_symm, cross_flip_right]

private def residue (x x' : X.pt A) (y y' : X.pt B) (z z' : X.pt C) : ℝ :=
  cross (x ⊗ₛ y) (x' ⊗ₛ y') z z' - cross x x' z z' - cross y y' z z'

omit [X.Geo] in
private theorem residue_cycle (x x' : X.pt A) (y y' : X.pt B) (z z' : X.pt C) :
    residue x x' y y' z z' = residue y y' z z' x x' := by
  have h := dist_ten_sq (x ⊗ₛ y) (x' ⊗ₛ y') z z'
  rw [← X.dist_act (α_ _ _ _), Device.act_assoc, Device.act_assoc, dist_ten_sq,
    dist_ten_sq y, dist_ten_sq x] at h
  rw [residue, residue, cross_comm x, cross_comm (y ⊗ₛ z), cross_comm y y' x]
  linarith only [h]

private theorem residue_anti (x x' : X.pt A) (y y' : X.pt B) (z z' : X.pt C) :
    residue x x' y y' z z' = -residue y y' z z' x' x := by
  rw [residue_cycle, residue, residue]
  simp only [cross_flip_right _ _ x x']
  ring

/-- The three-axis box identity, by parity: the residual term is odd in
each movement separately, but unchanged reversing all three movements. -/
theorem cross_ten_left (x : X.pt A) (y : X.pt B) (x' y') (z z' : X.pt C) :
    cross (x ⊗ₛ y) (x' ⊗ₛ y') z z' = cross x x' z z' + cross y y' z z' := by
  have h : residue x x' y y' z z' = residue x' x y' y z' z := by
    rw [residue, residue, cross_symm, cross_symm x' x z' z, cross_symm y' y z' z]
  rw [residue_anti x' x, residue_anti y' y, residue_anti z' z, residue] at h
  linarith only [h]

theorem cross_ten_right (x x' : X.pt A) (y : X.pt B) (z : X.pt C) (y' z') :
    cross x x' (y ⊗ₛ z) (y' ⊗ₛ z') = cross x x' y y' + cross x x' z z' := by
  rw [cross_comm, cross_ten_left, cross_comm y, cross_comm z]

/-! Amplification: a functional on movements at least doubling under tensor
squaring cannot be bounded above if ever positive. -/
omit [X.Geo] in
private theorem amplify (f : ∀ {B : G}, X.pt B → X.pt B → ℝ)
    (double : ∀ {B : G} (y y' : X.pt B), 2 * f y y' ≤ f (y ⊗ₛ y) (y' ⊗ₛ y'))
    (M : ℝ) (bd : ∀ {B : G} (y y' : X.pt B), f y y' ≤ M)
    (y y' : X.pt B) : f y y' ≤ 0 := by
  have h (n : ℕ) : 2 ^ n * f y y' ≤ M := by
    induction n generalizing B with
    | zero => simpa using bd y y'
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (double ..) (by positivity)).trans (ih ..)
  by_contra! hp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / f y y') (show (1 : ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hp).mp hn).not_ge (h n)

private theorem concat (x w x' : X.pt A) (y y' : X.pt B) :
    cross x x' y y' - cross w x' y y' - cross x w y y' ≤ 0 := by
  refine amplify (fun a b => cross x x' a b - cross w x' a b - cross x w a b) ?_
    (2 * dist x w * dist x' w) ?_ y y'
  · intro B a b
    simp only [cross_ten_right]
    linarith only
  · intro B a b
    have h := quad (x ⊗ₛ a) (w ⊗ₛ a) (x' ⊗ₛ b) (w ⊗ₛ b)
    rw [Device.dist_ten_left, Device.dist_ten_right, Device.dist_ten_right,
      dist_ten_sq, dist_ten_sq, dist_ten_sq] at h
    have k := quad w x x' w
    rw [dist_self, dist_comm w x] at k
    linarith only [h, k]

theorem add_cross_left (x w x' : X.pt A) (y y' : X.pt B) :
    cross x w y y' + cross w x' y y' = cross x x' y y' := by
  have h := concat w x x' y y'
  rw [cross_flip_left x w] at h
  linarith only [h, concat x w x' y y']

theorem add_cross_right (x x' : X.pt A) (y w y' : X.pt B) :
    cross x x' y w + cross x x' w y' = cross x x' y y' := by
  rw [cross_comm x, cross_comm x x' w, add_cross_left, cross_comm]

private theorem cross_submod (x u v : X.pt A) (y y' : X.pt B) :
    cross x (u ⊓ v) y y' + cross x (u ⊔ v) y y' ≤ cross x u y y' + cross x v y y' := by
  apply sub_nonpos.mp
  refine amplify (fun a b => cross x (u ⊓ v) a b + cross x (u ⊔ v) a b -
    (cross x u a b + cross x v a b)) ?_ ((dist x u ^ 2 + dist x v ^ 2) / 2) ?_ y y'
  · intro B a b
    simp only [cross_ten_right]; linarith only
  · intro B a b
    have h := dist_sq_sort (x ⊗ₛ a) (x ⊗ₛ a) (u ⊗ₛ b) (v ⊗ₛ b)
    rw [inf_idem, sup_idem, ← Raw.inf_ten, ← Raw.sup_ten,
      dist_ten_sq, dist_ten_sq, dist_ten_sq, dist_ten_sq] at h
    linarith only [h, sq_nonneg (dist x (u ⊓ v)), sq_nonneg (dist x (u ⊔ v))]

theorem cross_modular (x u v : X.pt A) (y y' : X.pt B) :
    cross x (u ⊓ v) y y' + cross x (u ⊔ v) y y' = cross x u y y' + cross x v y y' := by
  have h := cross_submod x u v y' y
  simp only [cross_flip_right _ _ y y'] at h
  linarith only [h, cross_submod x u v y y']

theorem cross_grade (s : SumFrame A B C) (z : X.pt C) (y y' : X.pt D) :
    share A B * cross 0 (prj s z) y y' + share B A * cross 0 (rst s z) y y' =
      cross 0 z y y' := by
  have h := cross_modular (X.blk s 0 0) z s⟬rst s.swap z, prj s.swap z⟭ y y'
  obtain ⟨hs, hi⟩ := Raw.window s (X.lower_le s z) (X.le_upper s z)
  rw [hs, hi, cross_blk_left, cross_blk_left, cross_blk_left, Raw.blk_zero] at h
  linarith only [h]

private theorem cross_convex {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x u v : X.pt A) (y y' : X.pt B) :
    cross x (mix t u v) y y' ≤ (1 - t) * cross x u y y' + t * cross x v y y' := by
  apply sub_nonpos.mp
  refine amplify (fun a b => cross x (mix t u v) a b -
    ((1 - t) * cross x u a b + t * cross x v a b)) ?_
    (((1 - t) * dist x u ^ 2 + t * dist x v ^ 2 - t * (1 - t) * dist u v ^ 2) / 2) ?_ y y'
  · intro B a b
    simp only [cross_ten_right]; linarith only
  · intro B a b
    have h := dist_mix_sq_le ht (x ⊗ₛ a) (u ⊗ₛ b) (v ⊗ₛ b)
    rw [← Raw.ten_mix_right, Device.dist_ten_right,
      dist_ten_sq, dist_ten_sq, dist_ten_sq] at h
    linarith only [h, sq_nonneg (dist x (mix t u v))]

theorem cross_mix {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x u v : X.pt A) (y y' : X.pt B) :
    cross x (mix t u v) y y' = (1 - t) * cross x u y y' + t * cross x v y y' := by
  have h := cross_convex ht x u v y' y
  simp only [cross_flip_right _ _ y y'] at h
  linarith only [h, cross_convex ht x u v y y']

theorem cross_self_nonneg (x x' : X.pt A) : 0 ≤ cross x x' x x' := by
  have h (n : ℕ) : 0 ≤ dist x x' ^ 2 + (2 ^ n - 1) * cross x x' x x' := by
    induction n generalizing A with
    | zero => simp
    | succ n ih =>
      have k := ih (x ⊗ₛ x) (x' ⊗ₛ x')
      rw [dist_ten_sq, cross_ten_left, cross_ten_right] at k
      rw [pow_succ (2 : ℝ)]
      linarith only [k]
  by_contra! hp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + dist x x' ^ 2 / -cross x x' x x')
    (show (1 : ℝ) < 2 by norm_num)
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (neg_pos.mpr hp)] at hn
  linarith only [hn, h n]

theorem cross_self_le (x x' : X.pt A) : cross x x' x x' ≤ dist x x' ^ 2 := by
  have h := sq_nonneg (dist (x ⊗ₛ x') (x' ⊗ₛ x))
  rw [dist_ten_sq, dist_comm x' x, cross_flip_right] at h
  linarith only [h]

/-- In the mixed pairing, any movement can be scaled by any real:
use tensor square and interpolation. -/
theorem cross_scale_exists (t : ℝ) (x x' : X.pt A) :
    ∃ C : G, ∃ a b : X.pt C, ∀ {B : G} (y y' : X.pt B),
      cross a b y y' = t * cross x x' y y' := by
  have pow (n : ℕ) :
      ∃ C : G, ∃ a b : X.pt C, ∀ {B : G} (y y' : X.pt B),
        cross a b y y' = 2 ^ n * cross x x' y y' := by
    induction n with
    | zero => exact ⟨_, x, x', by simp⟩
    | succ n ih =>
      obtain ⟨C, a, b, h⟩ := ih
      refine ⟨_, a ⊗ₛ a, b ⊗ₛ b, ?_⟩
      intro D y y'
      rw [cross_ten_left, h, pow_succ]
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |t| (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨C, a, b, h⟩ := pow n
  have hab {B : G} (y y' : X.pt B) :
      cross a (mix (|t| / 2 ^ n) a b) y y' = |t| * cross x x' y y' := by
    rw [cross_mix ⟨by positivity, (div_le_one (by positivity)).mpr hn.le⟩,
      cross_self_left, mul_zero, zero_add, h, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rcases le_total 0 t with ht | ht
  · refine ⟨_, a, mix (|t| / 2 ^ n) a b, ?_⟩
    intro D y y'
    rw [hab, abs_of_nonneg ht]
  · refine ⟨_, mix (|t| / 2 ^ n) a b, a, ?_⟩
    intro D y y'
    rw [cross_flip_left, hab, abs_of_nonpos ht, neg_mul, neg_neg]

theorem cross_sq_le (x x' : X.pt A) (y y' : X.pt B) :
    cross x x' y y' ^ 2 ≤ cross x x' x x' * cross y y' y y' := by
  have h : discrim (cross x x' x x') (2 * cross x x' y y') (cross y y' y y') ≤ 0 := by
    apply discrim_le_zero
    intro t
    obtain ⟨C, a, b, h⟩ := cross_scale_exists t x x'
    have e := cross_self_nonneg (a ⊗ₛ y) (b ⊗ₛ y')
    rw [cross_ten_left, cross_ten_right, cross_ten_right, cross_comm y y' a,
      h, h, cross_comm x x' a, h] at e
    linarith only [e]
  unfold discrim at h
  linarith only [h]

theorem abs_cross_le (x x' : X.pt A) (y y' : X.pt B) :
    |cross x x' y y'| ≤ dist x x' * dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  exact (cross_sq_le ..).trans
    (mul_le_mul (cross_self_le ..) (cross_self_le ..) (cross_self_nonneg ..) (sq_nonneg _))

theorem cross_zero_of_self {x x' : X.pt A} (h : cross x x' x x' = 0)
    (y y' : X.pt B) : cross x x' y y' = 0 := by
  have k := cross_sq_le x x' y y'
  rw [h, zero_mul] at k
  exact sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _))

variable {x x' : X.pt A} {y y' : X.pt B}

theorem Centered.cross_zero (hx : Centered x) (y y' : X.pt B) :
    cross 0 x y y' = 0 := cross_zero_of_self hx ..

theorem Centered.cross_between (hx : Centered x) (hx' : Centered x') (y y' : X.pt B) :
    cross x x' y y' = 0 := by
  rw [← add_cross_left x 0, cross_flip_left, hx.cross_zero, hx'.cross_zero, neg_zero, zero_add]

theorem Centered.vol_eq_zero (hx : Centered x) : vol x = 0 := by
  have h := hx.cross_zero 0 (shift 1 (0 : X.pt A))
  rw [cross_comm, cross_shift] at h
  simpa using h

omit [X.Geo] in
@[simp] theorem centered_zero : Centered (0 : X.pt A) := cross_self_left ..

omit [X.Geo] in
theorem isClosed_centered : IsClosed {x : X.pt A | Centered x} := by
  unfold Centered
  exact isClosed_eq (by fun_prop) continuous_const

omit [X.Geo] in
@[simp] theorem centered_act (e : A ≅ B) (x : X.pt A) :
    Centered (e ◃ x) ↔ Centered x := by
  unfold Centered
  rw [← X.act_zero e, cross_act_left, cross_act_right]

omit [X.Geo] in
theorem Centered.act (hx : Centered x) (e : A ≅ B) : Centered (e ◃ x) :=
  (centered_act ..).2 hx

theorem Centered.mix (hx : Centered x) (hx' : Centered x') (t : ℝ) :
    Centered (mix t x x') := by
  rw [Centered, ← mix_clip, cross_mix (clip_mem _), hx.cross_zero, hx'.cross_zero]
  simp

theorem Centered.blk (hx : Centered x) (hy : Centered y) (s : SumFrame A B C) :
    Centered s⟬x, y⟭ := by
  rw [Centered, ← X.blk_zero s, cross_blk_left, hx.cross_zero, hy.cross_zero]
  simp

theorem Centered.ten (hx : Centered x) (hy : Centered y) :
    Centered (x ⊗ₛ y) := by
  rw [Centered, ← X.ten_zero_zero A B, cross_ten_left, hx.cross_zero, hy.cross_zero, zero_add]

@[simp] theorem centered_ten_self (x : X.pt A) :
    Centered (x ⊗ₛ x) ↔ Centered x := by
  refine ⟨fun h => ?_, fun h => h.ten h⟩
  rw [Centered, ← X.ten_zero_zero A A, cross_ten_left, cross_ten_right] at h
  unfold Centered
  linarith only [h]

theorem Centered.dist_ten (hx : Centered x) (hx' : Centered x') (y y' : X.pt B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_ten_sq, hx.cross_between hx', mul_zero, add_zero]

theorem Centered.norm_ten (hx : Centered x) (y : X.pt B) :
    dist 0 (x ⊗ₛ y) ^ 2 = dist 0 x ^ 2 + dist 0 y ^ 2 := by
  rw [norm_ten_sq, hx.cross_zero]; ring

/-- Mixed component is purely scalar. -/
def PureMean (x : X.pt A) : Prop := Centered (shift (-vol x) x)

theorem pureMean_iff (x : X.pt A) :
    PureMean x ↔ ∀ {B : G} (y y' : X.pt B), cross 0 x y y' = vol x * (vol y' - vol y) := by
  constructor
  · intro hx B y y'
    have k := Centered.cross_zero hx y y'
    rw [cross_shift] at k
    linarith only [k]
  · intro hx
    rw [PureMean, Centered, cross_shift, hx]
    ring

theorem PureMean.eq (hx : PureMean x) (y y' : X.pt B) :
    cross 0 x y y' = vol x * (vol y' - vol y) := (pureMean_iff x).mp hx ..

theorem PureMean.between (hx : PureMean x) (hx' : PureMean x') (y y' : X.pt B) :
    cross x x' y y' = (vol x' - vol x) * (vol y' - vol y) := by
  rw [← add_cross_left x 0, cross_flip_left, hx.eq, hx'.eq]
  ring

theorem Centered.pureMean (hx : Centered x) : PureMean x := by
  simpa [PureMean, hx.vol_eq_zero]

omit [X.Geo] in
theorem PureMean.act (hx : PureMean x) (e : A ≅ B) : PureMean (e ◃ x) := by
  rwa [PureMean, Raw.vol_act, ← Raw.act_shift, centered_act]

theorem PureMean.ten (hx : PureMean x) (hy : PureMean y) :
    PureMean (x ⊗ₛ y) := by
  rw [PureMean, Raw.vol_ten, neg_add, ← shift_shift, ← Raw.ten_shift, ← Raw.shift_ten]
  exact Centered.ten hx hy

theorem PureMean.blk (hx : PureMean x) (hy : PureMean y) (s : SumFrame A B C) :
    PureMean s⟬x, y⟭ := by
  rw [pureMean_iff]
  intro D z z'
  rw [Raw.vol_blk, ← X.blk_zero s, cross_blk_left, hx.eq, hy.eq]
  ring

omit [X.Geo] in
@[simp] theorem pureMean_shift (t : ℝ) (x : X.pt A) : PureMean (shift t x) ↔ PureMean x := by
  simp [PureMean]

omit [X.Geo] in
theorem pureMean_of_factor [X.Factor] (x : X.pt A) : PureMean x := by
  simp [PureMean, centered_iff]

theorem Raw.factor_of_center
    (h : ∀ {A : G} (x : X.pt A), vol x = 0 → Centered x) : X.Factor := by
  have k {A : G} (x : X.pt A) : PureMean x := h _ (by simp)
  exact ⟨fun x x' => (k x).between (k x')⟩

omit [X.Geo] in
@[simp] theorem System.pureMean_R {P : Places} (S : System P G) (v : P) (x : S.gen.pt A) :
    PureMean (S.R v x) := by
  rw [PureMean, System.vol_R, ← System.R_shift, System.centered_R]
  exact pureMean_of_factor _

theorem cross_scale [X.Conical] {t : ℝ} (ht : 0 ≤ t)
    (x : X.pt A) (y y' : X.pt B) :
    cross 0 (scale t x) y y' = t * cross 0 x y y' := by
  have small (s : ℝ) (hs : s ∈ Set.Icc 0 1) (z : X.pt A) :
      cross 0 (scale s z) y y' = s * cross 0 z y y' := by
    rw [← mix_zero_eq_scale hs, cross_mix hs, cross_self_left, mul_zero, zero_add]
  rcases le_total t 1 with h | h
  · exact small t ⟨ht, h⟩ x
  · have hp : 0 < t := zero_lt_one.trans_le h
    have k := small t⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ h⟩ (scale t x)
    rw [scale_scale (by positivity) ht, inv_mul_cancel₀ hp.ne', scale_one] at k
    rw [k, mul_inv_cancel_left₀ hp.ne']

theorem Centered.scale [X.Conical] (hx : Centered x) (t : ℝ) :
    Centered (scale t x) := by
  rw [← scale_max, Centered, cross_scale (le_max_right ..), hx.cross_zero, mul_zero]

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
