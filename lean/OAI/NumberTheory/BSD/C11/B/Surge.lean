module
public import OAI.NumberTheory.BSD.C11.B.RawBound
public import OAI.NumberTheory.BSD.C11.Word
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Spectator extension arithmetic

For `m : ℕ` set `t = (m+2)⁻¹` and append `(m+2)^6` spectator copies.
For a horizontal probe `x` use `tilt x z`: add `-t² z` on each copy,
where `z` will be a noisy version of `x`. For a vertical test `y`
use `plus y`: add `t^4 y` on each copy. This makes their total mean
tensor residual vanish if `z = x`, uniformly small for small noise.

Here we prove the exact arithmetic of raw error bounds for these
extensions, norm identities and coordinate bookkeeping.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Filter

namespace OAI.NumberTheory.BSD.C11.Surge

open C10 QHerm

def t (m : ℕ) : ℝ := (m+2 : ℝ)⁻¹
def count (m : ℕ) : ℕ := (m+2)^6

variable {axis pos row : Type} (m : ℕ)

lemma t_pos : 0 < t m := by unfold t; positivity
lemma t_lt_one : t m < 1 := by unfold t; cash

lemma t_tendsto : Tendsto t atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

instance : NeZero (count m) := ⟨by unfold count; positivity⟩

lemma count_t : count m * t m ^ 6 = (1:ℝ) := by
  unfold t count
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]

abbrev extra (m : ℕ) (axis : Type) := Fin (count m) × axis
abbrev big (m : ℕ) (axis : Type) := axis ⊕ extra m axis

def copies : QCol axis →ₗ[ℝ] QCol (extra m axis) where
  toFun x := x.submatrix Prod.snd id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def attach (x z : QCol axis) : QCol (big m axis) :=
  Matrix.fromRows x (copies m z)

@[simp] lemma attach_left (x z : QCol axis) (i : axis) (j) :
    attach m x z (Sum.inl i) j = x i j := rfl

@[simp] lemma attach_right (x z : QCol axis) (i) (j) :
    attach m x z (Sum.inr i) j = z i.2 j := rfl

@[simp] lemma sub_left (x z : QCol axis) :
    (attach m x z).submatrix Sum.inl id = x := rfl

@[simp] lemma sub_right (x z : QCol axis) :
    (attach m x z).submatrix Sum.inr id = copies m z := rfl

lemma attach_add (x z y w : QCol axis) :
    attach m x z + attach m y w = attach m (x+y) (z+w) := by
  ext (_|_) j : 1 <;> rfl

lemma attach_smul (c : ℝ) (x z : QCol axis) :
    c • attach m x z = attach m (c • x) (c • z) := by
  ext (_|_) j : 1 <;> rfl

def tilt (x z : QCol axis) := attach m x ((-(t m^2)) • z)
def plus (x : QCol axis) := attach m x ((t m^4) • x)
def tail (x : QCol axis) := attach m (0:QCol axis) ((t m^3) • x)

lemma plus_tail (x : QCol axis) :
    plus m x = attach m x 0 + t m • tail m x := by
  unfold plus tail
  rw [attach_smul, attach_add, smul_zero, add_zero, zero_add, smul_smul, ← pow_succ']

lemma tail_tilt (x : QCol axis) :
    tail m x = tilt m 0 ((-t m) • x) := by
  unfold tail tilt
  rw [smul_smul, neg_mul_neg, ← pow_succ]

lemma tilt_add (x z y w : QCol axis) :
    tilt m x z + tilt m y w = tilt m (x+y) (z+w) := by simp [tilt,attach_add]

lemma tilt_smul (c : ℝ) (x z : QCol axis) :
    c • tilt m x z = tilt m (c • x) (c • z) := by
  unfold tilt; rw [attach_smul, smul_comm c _ z]

lemma plus_tilt (x : QCol axis) :
    plus m x = tilt m x ((-(t m^2)) • x) := by
  unfold plus tilt
  rw [smul_smul, neg_mul_neg, ← pow_add]

section
variable [Fintype axis]

lemma norm_attach_sq (x z : QCol axis) :
    ‖attach m x z‖ ^ 2 = ‖x‖^2 + count m * ‖z‖^2 := by
  simp [Matrix.frobenius_norm_sq, Fintype.sum_prod_type]

@[simp] lemma norm_attach (x : QCol axis) : ‖attach m x 0‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_attach_sq]
  simp

@[simp] lemma norm_tail (x : QCol axis) : ‖tail m x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), tail, norm_attach_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, ← mul_assoc, count_t]
  simp

lemma attach_dot (x z v : QCol axis) :
    (attach m x z)ᴴ * attach m v 0 = xᴴ * v := by
  ext i j : 1
  simp [Matrix.mul_apply]

lemma plus_multiply (x v : QCol axis) :
    (rankOne (plus m x)).m * attach m v 0 =
      plus m ((rankOne x).m * v) := by
  rw [rankOne_m, rankOne_m, Matrix.mul_assoc, plus, attach_dot, Matrix.mul_assoc]
  ext (_|_) j : 1 <;> simp [Matrix.mul_apply,plus]

end

variable (s : Shape pos)

abbrev extras := s.bind (.of _ (Fin (count m)))
abbrev inflate := s.add (extras m s)

open Schedule

lemma sum_extras (f : QCol pos → ℝ) (x : QCol s.axis) :
    ∑ i, f ((extras m s).localize (copies m x) i) =
      count m * ∑ i, f (s.localize x i) := by
  rw [Fintype.sum_prod_type]
  change ∑ _ : Fin (count m), ∑ i, f (s.localize x i) = _
  simp

lemma sum_inflate (f : QCol pos → QCol pos → ℝ) (x z y w : QCol s.axis) :
    ∑ i, f (cut (inflate m s).coord i (attach m x z))
           (cut (inflate m s).coord i (attach m y w)) =
      (∑ i, f (cut s.coord i x) (cut s.coord i y)) +
        count m * ∑ i, f (cut s.coord i z) (cut s.coord i w) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  change ∑ _ : Fin (count m), ∑ i, f (cut s.coord i z) (cut s.coord i w) = _
  simp

set_option backward.isDefEq.respectTransparency false in
lemma blocks_rank (e : Biform pos) (x y : QCol s.axis) :
    Biform.blocks s.coord (fun _ => e) (rankOne x) (rankOne y) =
      ∑ i, e (rankOne (cut s.coord i x)) (rankOne (cut s.coord i y)) := by
  simp [Biform.blocks_apply, submatrix_rankOne, cut]

lemma blocks_tilt (e : Biform pos) (x z y : QCol s.axis) :
    Biform.blocks (inflate m s).coord (fun _ => e)
        (rankOne (tilt m x z)) (rankOne (plus m y)) =
      Biform.blocks s.coord (fun _ => e) (rankOne x) (rankOne y) +
      t m ^ 6 * Biform.blocks s.coord (fun _ => e) (rankOne z) (rankOne y) := by
  rw [blocks_rank, blocks_rank, blocks_rank, tilt, plus,
    sum_inflate m s (fun x y => e (rankOne x) (rankOne y))]
  simp only [map_smul, rankOne_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  cash [count_t m]

variable [Fintype pos] (S : Schedule pos row) (u : Shape (pos × Bool))

lemma residual_tilt (x z y : QCol u.axis) :
    S.residual (inflate m u).coord (tilt m x z) (plus m y) =
      S.residual u.coord (x-z) y := by
  unfold Schedule.residual tilt plus
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [sum_inflate m u (fun x y => S.mean b c x y)]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  cash [count_t m]

lemma residual_smul (r : ℝ) (x y : QCol u.axis) :
    S.residual u.coord (r • x) y = r^2 * S.residual u.coord x y := by
  simp only [Schedule.residual, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_pow]

lemma continuous_residual (y : QCol u.axis) :
    Continuous (fun x => S.residual u.coord x y) := by
  unfold Schedule.residual
  simp only [← LinearMap.flip_apply (S.mean _ _)]
  fun_prop

section

variable {I : Type} [Fintype I]

def pile (y : I → QCol axis) : QHerm axis := ∑ i, rankOne (y i)

lemma pile_nonneg [Fintype axis] (y : I → QCol axis) : 0 ≤ pile y :=
  Finset.sum_nonneg fun _ _ => rankOne_nonneg _

variable (y : I → QCol axis)

def high := pile (fun i => plus m (y i))
def flat := pile (fun i => attach m (y i) 0)
def pureTail := pile (fun i => tail m (y i))
def tall := pile (fun i => attach m (y i) 0 + tail m (y i))

lemma balance :
    high m y + (t m * (1 - t m)) • pureTail m y =
      (1 - t m) • flat m y + t m • tall m y := by
  simp only [high, flat, pureTail, tall, pile, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [plus_tail]
  ext : 1
  simp [Matrix.add_mul, Matrix.mul_add]
  module

variable [Fintype axis]

lemma high_nonneg : 0 ≤ high m y := pile_nonneg _
lemma flat_nonneg : 0 ≤ flat m y := pile_nonneg _
lemma pureTail_nonneg : 0 ≤ pureTail m y := pile_nonneg _
lemma tall_nonneg : 0 ≤ tall m y := pile_nonneg _

lemma high_multiply (v : QCol axis) :
    (high m y).m * attach m v 0 = plus m ((pile y).m * v) := by
  have aux : plus m = ⇑(show QCol axis →ₗ[ℝ] _ from
    { toFun := plus m
      map_add' := fun _ _ => by simp [plus,attach_add]
      map_smul' := fun c x => by simp [plus,attach_smul,smul_comm c] }) := rfl
  simp only [high, pile, sum_m, Matrix.sum_mul, plus_multiply]
  rw [aux, map_sum]

lemma high_eval (v : QCol axis) :
    (high m y).eval (attach m v 0) = (pile y).eval v := by
  rw [eval_eq_inner, high_multiply, eval_eq_inner, Matrix.inner_eq_qtr, Matrix.inner_eq_qtr,
    Matrix.qtr_mul_comm, plus, attach_dot, Matrix.qtr_mul_comm]

end

variable {I : Type} [Fintype I] [DecidableEq pos] {P : Patch} {a ε : ℝ}

def bill (P : Patch) (a ε : ℝ) (S : Schedule pos row)
    (u : Shape (pos × Bool)) : Biform u.axis :=
  Biform.blocks u.coord (fun _ => S.correct a (10^9 * ε) P.q)

def refund (y : I → QCol u.axis) (x : QCol u.axis) :=
  ∑ i, S.residual u.coord x (y i)

omit [DecidableEq pos] in
lemma continuous_refund (y : I → QCol u.axis) : Continuous (refund S u y) :=
  continuous_finsetSum _ (fun _ _ => continuous_residual ..)

omit [DecidableEq pos] in
lemma refund_smul (y : I → QCol u.axis) (r : ℝ) (x : QCol u.axis) :
    refund S u y (r • x) = r^2 * refund S u y x := by
  simp only [refund, residual_smul, Finset.mul_sum]

lemma raw_tilt (hp : P.Pin a ε) (y : I → QCol u.axis) (x z : QCol u.axis) :
    bill P a ε S u (rankOne x) (pile y) +
      t m ^ 6 * bill P a ε S u (rankOne z) (pile y) -
      (10^9 * ε) * refund S u y (x-z) ≤
    P.raw a S (inflate m u).coord (rankOne (tilt m x z)) (high m y) := by
  simp only [high, pile, map_sum, refund, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [bill, ← blocks_tilt, ← residual_tilt m]
  exact hp.raw_bound ..

lemma raw_tail (hp : P.Pin a ε) (y : I → QCol u.axis) :
    ∃ C : ℝ, ∀ m : ℕ, -C ≤ P.raw a S (inflate m u).coord (high m y) (pureTail m y) := by
  let e (i : I) := bill P a ε S u (rankOne (y i)) (pile y)
  let r (i : I) := (10^9 * ε) * refund S u y (y i)
  refine ⟨∑ i, (|e i| + |r i|), fun m => ?_⟩
  rw [← Finset.sum_neg_distrib, pureTail, pile, map_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [P.raw_symm, tail_tilt]
  apply le_trans _ (raw_tilt m S u hp y 0 _)
  rw [rankOne_zero, map_zero, LinearMap.zero_apply, zero_add,
    rankOne_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    zero_sub, neg_smul, neg_neg, refund_smul, neg_sq, mul_left_comm (10^9 * ε)]
  rw [← mul_assoc, ← pow_add]
  change -(|e i| + |r i|) ≤ t m ^ 8 * e i - t m ^ 2 * r i
  have h (n : ℕ) : t m ^ n ≤ 1 := pow_le_one₀ (t_pos m).le (t_lt_one m).le
  cash [t_pos m, h 8, h 2]

end OAI.NumberTheory.BSD.C11.Surge
