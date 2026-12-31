module

import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Outgoing
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Admissible

/-!
# Infinite volume of normal escapes

Conclusion of Paper I §2.6. After constructing the prototypes and verifying the joint rank,
there is an alternative to integrating over the parameters as in the paper. Just one regular
launch suffices. Indeed, a whole neighborhood is outgoing, has positive volume, and can be
flowed forward arbitrarily far from the origin, keeping the same volume.

For three bodies this gives an infinite-volume open set of launches normal at the positive
end. With four or more bodies they are also normal at the negative end.

We also handle nonemptiness for admissible levels with two bodies.
-/

noncomputable section

/-!
## Layout of sites

Algebra for constructing the normal escapes in §2.6 of Paper I.

* `Plane`: an orthonormal two-frame. We construct states with positions along the first
  direction and velocities with both components. Given target angular momentum we can
  always choose the frame so that the angular constraint becomes scalar.
* Scalar patterns with the mass inner product `dot`. Contrast `pair` for the binary.
* `exists_layout`: two orthogonal patterns on the external sites, separated
  (with only two sites, separation just for the first pattern).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Layout

open scoped RealInnerProductSpace

variable {d : ℕ}

structure Plane (d : ℕ) where
  e : V d
  f : V d
  he : ‖e‖ = 1
  hf : ‖f‖ = 1
  orth : ⟪e, f⟫ = 0

namespace Plane

variable (P : Plane d)

def dir := wedge P.e P.f

def pt (x y : ℝ) := x • P.e + y • P.f

lemma norm_dir : ‖P.dir‖ = 1 := by
  have h : ‖P.dir‖ ^ 2 = 1 := by
    rw [dir, norm_wedge_sq, P.he, P.hf, P.orth]
    norm_num
  est [h]

lemma pt_sub (x y x' y' : ℝ) : P.pt x y - P.pt x' y' = P.pt (x - x') (y - y') := by
  rw [pt, pt, pt, sub_smul, sub_smul, add_sub_add_comm]

lemma norm_pt_sq (x y : ℝ) : ‖P.pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [pt, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, P.orth,
    norm_smul, norm_smul, P.he, P.hf]
  est

lemma x_le (x y : ℝ) : |x| ≤ ‖P.pt x y‖ := by est [P.norm_pt_sq x y]

lemma y_le (x y : ℝ) : |y| ≤ ‖P.pt x y‖ := by est [P.norm_pt_sq x y]

lemma wedge_pt (u x y : ℝ) : wedge (u • P.e) (P.pt x y) = (u * y) • P.dir := by
  rw [pt, map_smul, smul_apply, map_add, map_smul, map_smul, wedge_self,
    smul_zero, zero_add, smul_smul]
  rfl

end Plane

open EuclideanSpace

lemma orth_unit (x : V 3) : ∃ y : V 3, ‖y‖ = 1 ∧ ⟪x, y⟫ = 0 := by
  have h : ¬Function.Injective (innerₛₗ ℝ x) := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [V] at hh
  obtain ⟨y, hy, he⟩ : ∃ y : V 3, y ≠ 0 ∧ ⟪x, y⟫ = 0 := by
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    exact h.imp fun y hy => ⟨hy.2, hy.1⟩
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · est [norm_pos_iff.mpr hy]
  · rw [real_inner_smul_right, he, mul_zero]

lemma exists_plane (hd : d = 2 ∨ d = 3) (J : Biv d) : ∃ (P : Plane d) (j : ℝ), J = j • P.dir := by
  rcases hd with rfl | rfl
  · refine ⟨⟨single 0 1, single 1 1, by simp, by simp, by simp [inner_single_left]⟩, J 0, ?_⟩
    have h : wedge (d := 2) (single 0 1) (single 1 1) = single 0 1 :=
      wedge_single (d := 2) 0
    exact (biv_two J).trans (congrArg (J 0 • ·) h.symm)
  obtain ⟨w, hw, hj⟩ : ∃ w : V 3, ‖w‖ = 1 ∧ J = ‖J‖ • w := by
    rcases eq_or_ne J 0 with rfl | h
    · exact ⟨single 0 1, by simp, by simp⟩
    exact ⟨‖J‖⁻¹ • J, by est [norm_pos_iff.mpr h],
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) J).symm⟩
  obtain ⟨e, he, ho⟩ := orth_unit w
  have hf : ‖wedge w e‖ = 1 := by est [norm_wedge_sq w e, hw, he, ho]
  refine ⟨⟨e, wedge w e, he, hf, inner_wedge_right ..⟩, ‖J‖, ?_⟩
  have h : wedge e (wedge w e) = w := by
    rw [wedge_wedge', real_inner_self_eq_norm_sq, he, real_inner_comm, ho, zero_smul,
      sub_zero, one_pow, one_smul]
  exact hj.trans (congrArg (‖J‖ • ·) h.symm)

/-! ### Scalar patterns -/

variable {ι : Type} [Fintype ι] (m : Mass ι)

def dot (A B : ι → ℝ) : ℝ := ∑ k, m k * (A k * B k)

lemma dot_comm (A B : ι → ℝ) : dot m A B = dot m B A :=
  Finset.sum_congr rfl fun k _ => by rw [mul_comm (A k)]

lemma dot_add (A B C : ι → ℝ) : dot m A (B + C) = dot m A B + dot m A C := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub (A B C : ι → ℝ) : dot m A (B - C) = dot m A B - dot m A C := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul (A B : ι → ℝ) (r : ℝ) : dot m A (r • B) = r * dot m A B := by
  rw [dot, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; est

lemma dot_zero (A : ι → ℝ) : dot m A 0 = 0 := by simp [dot]

lemma dot_one (A : ι → ℝ) : dot m A 1 = ∑ k, m k * A k := by simp [dot]

lemma dot_nonneg {m : Mass ι} (hm : m.Pos) (A : ι → ℝ) : 0 ≤ dot m A A :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hm k).le (mul_self_nonneg _)

lemma dot_single [DecidableEq ι] (A : ι → ℝ) (k : ι) (x : ℝ) :
    dot m A (Pi.single k x) = m k * (A k * x) := by
  simp [dot, Pi.single_apply]

namespace Plane

variable (P : Plane d)

def line (A : ι → ℝ) : Config ι d := fun k => A k • P.e

def state (A B C : ι → ℝ) : Phase ι d :=
  (P.line A, fun k => P.pt (B k) (C k))

lemma com_state {A B C : ι → ℝ} (ha : dot m 1 A = 0) (hb : dot m 1 B = 0) (hc : dot m 1 C = 0) :
    m.com (P.state A B C) = 0 := by
  rw [dot_comm, dot_one] at ha hb hc
  rw [com_apply, cm_apply, cm_apply]
  simp only [state, line, pt, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    ha, hb, hc, zero_smul, add_zero, smul_zero]
  rfl

lemma J_state (A B C : ι → ℝ) :
    m.J (P.state A B C) = dot m A C • P.dir := by
  rw [J, form_apply]
  simp only [state, line, wedge_pt, smul_smul, ← Finset.sum_smul, dot]

lemma K_state (A B C : ι → ℝ) :
    2 * m.K (P.state A B C).2 = dot m B B + dot m C C := by
  rw [two_mul_K, inertia_apply]
  simp only [state, norm_pt_sq]
  simp only [sq, mul_add, Finset.sum_add_distrib, dot]

end Plane

def red (i j : ι) := m i * m j / (m i + m j)

variable [DecidableEq ι]

def pair (i j : ι) : ι → ℝ :=
  Pi.single j (m i / (m i + m j)) - Pi.single i (m j / (m i + m j))

lemma dot_pair (A : ι → ℝ) (i j : ι) :
    dot m A (pair m i j) = red m i j * (A j - A i) := by
  rw [pair, dot_sub, dot_single, dot_single, red]
  est

omit [Fintype ι] in
lemma pair_single {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) : pair m i j k = 0 := by
  simp [pair, hi, hj]

omit [Fintype ι] in
lemma pair_sum {i j : ι} (hij : i ≠ j) :
    m i * pair m i j i + m j * pair m i j j = 0 := by
  simp [pair, hij, hij.symm]
  est

variable {m} {i j : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma red_pos (hm : m.Pos) (i j : ι) : 0 < red m i j :=
  div_pos (mul_pos (hm i) (hm j)) (add_pos (hm i) (hm j))

omit [Fintype ι] in
lemma pair_sub (hm : m.Pos) (hij : i ≠ j) : pair m i j j - pair m i j i = 1 := by
  simp [pair, hij, hij.symm]
  est [hm i, hm j]

lemma pair_quad (hm : m.Pos) (hij : i ≠ j) : dot m (pair m i j) (pair m i j) = red m i j := by
  rw [dot_pair, pair_sub hm hij, mul_one]

/-! ### Exterior patterns -/

def Apart (i j k l : ι) : Prop :=
  k ≠ l ∧ (k ∉ ({i, j} : Finset ι) ∨ l ∉ ({i, j} : Finset ι))

def Separates (i j : ι) (A : ι → ℝ) : Prop :=
  ∀ ⦃k l⦄, Apart i j k l → A k ≠ A l

structure Good (m : Mass ι) (i j : ι) (A B : ι → ℝ) : Prop where
  pairA : A j = A i
  pairB : B j = B i
  meanA : dot m 1 A = 0
  meanB : dot m 1 B = 0
  orth : dot m A B = 0
  pos : 0 < dot m A A
  sepA : Separates i j A
  sepB : 4 ≤ Fintype.card ι → Separates i j B

open Finset

omit [DecidableEq ι] in
lemma positive_injective : ∃ f : ι → ℝ, Function.Injective f ∧ ∀ k, 0 < f k := by
  let e := Fintype.equivFin ι
  refine ⟨fun k => (e k).val + 1, fun _ _ h => ?_, fun _ => by est⟩
  exact e.injective (Fin.ext (Nat.cast_inj.mp (add_right_cancel h)))

lemma first_axis (hm : m.Pos) (hij : i ≠ j) :
    ∃ A : ι → ℝ, A j = A i ∧ dot m 1 A = 0 ∧ Separates i j A ∧ A i ≤ 0 ∧
      ∀ k ∉ ({i, j} : Finset ι), 0 < A k := by
  obtain ⟨f, hf, hpos⟩ := positive_injective (ι := ι)
  let s : Finset ι := {i, j}
  let b := ∑ k ∈ sᶜ, m k * f k
  let p := -b / (m i + m j)
  have hb : 0 ≤ b := sum_nonneg fun k _ => mul_nonneg (hm k).le (hpos k).le
  have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb) (add_pos (hm i) (hm j)).le
  let A (k) := if k ∈ s then p else f k
  have hi : A i = p := ite_eq_left (by simp [s])
  have hj : A j = p := ite_eq_left (by simp [s])
  refine ⟨A, hj.trans hi.symm, ?_, ?_, hi.trans_le hp, fun k hk => ?_⟩
  · have he : ∑ k ∈ sᶜ, m k * A k = b :=
      sum_congr rfl fun _ hk => congrArg _ (ite_eq_right (mem_compl.mp hk))
    rw [dot_comm, dot_one, ← sum_add_sum_compl s, he, sum_pair hij, hi, hj]
    dsimp [p]
    est [hm i, hm j]
  · intro k l h
    dsimp [A]
    split_ifs with hk hl hl
    · exact (h.2.elim (· hk) (· hl)).elim
    · exact (hp.trans_lt (hpos l)).ne
    · exact (hp.trans_lt (hpos k)).ne'
    · exact fun he => h.1 (hf he)
  · simpa only [A, ite_eq_right (show k ∉ s from hk)] using hpos k

/-- Choose positions positive distinct on the singles, with the binary to the left.
Make a second orthogonal pattern by displacing one single far enough left to cancel
the dot product (then recentering). With two or more singles, the displaced single
must strictly pass the pair in order to cancel: otherwise every single contributes
nonnegatively, some strictly, if the second pattern is measured from the pair. -/
lemma exists_layout (hm : m.Pos) (hn : 3 ≤ Fintype.card ι) (hij : i ≠ j) :
    ∃ A B, Good m i j A B := by
  obtain ⟨A, hpair, hmean, hsep, hi, hpos⟩ := first_axis hm hij
  let s : Finset ι := {i, j}
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card
    (show #s < #univ by rw [card_pair hij, card_univ]; exact hn)
  let r := dot m A A / (m k * A k)
  let B := A - Pi.single k r
  have hoff {l} (hl : l ≠ k) : B l = A l := by simp [B, hl]
  have hs {l} (hl : l ∈ s) : A l = A i ∧ B l = A i := by
    rw [hoff (ne_of_mem_of_not_mem hl hk)]
    simp only [s, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨hpair, hpair⟩
  have hort : dot m A B = 0 := by
    rw [dot_sub, dot_single]
    dsimp [r]
    est [hm k, hpos k hk]
  have : Nonempty ι := ⟨i⟩
  have htot : 0 < dot m 1 1 := by
    rw [dot_one]
    exact sum_pos (fun l _ => mul_pos (hm l) zero_lt_one) univ_nonempty
  refine ⟨A, B - (dot m 1 B / dot m 1 1) • 1,
    hpair, ?_, hmean, ?_, ?_, ?_, hsep, fun hn4 => ?_⟩
  · apply sub_left_inj.mpr
    exact (hs (by simp [s])).2.trans (hs (by simp [s])).2.symm
  · rw [dot_sub, dot_smul]
    est [htot]
  · rw [dot_sub, dot_smul, hort, dot_comm m A 1, hmean, mul_zero, sub_zero]
  · exact sum_pos' (fun l _ => mul_nonneg (hm l).le (mul_self_nonneg _))
      ⟨k, mem_univ _, mul_pos (hm k) (mul_pos (hpos k hk) (hpos k hk))⟩
  · have hmin (l) (hl : l ≠ k) : A i ≤ B l := by
      by_cases h : l ∈ s
      · exact (hs h).2.ge
      rw [hoff hl]
      exact hi.trans (hpos l h).le
    have hpass : B k < A i := by
      obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card
        (show #(insert k s) < #univ by
          rw [card_insert_of_notMem hk, card_pair hij, card_univ]
          exact hn4)
      rw [mem_insert, not_or] at hl
      by_contra! hk'
      suffices 0 < dot m A (B - A i • 1) by
        rw [dot_sub, dot_smul, hort, dot_comm m A 1, hmean, mul_zero, sub_zero] at this
        exact lt_irrefl _ this
      simp only [dot, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      refine sum_pos' (fun u _ => mul_nonneg (hm u).le ?_) ⟨l, mem_univ _, ?_⟩
      · by_cases hu : u ∈ s
        · rw [(hs hu).2, sub_self, mul_zero]
        apply mul_nonneg (hpos u hu).le
        apply sub_nonneg.mpr
        exact if he : u = k then he.symm ▸ hk' else hmin u he
      · rw [hoff hl.1]
        est [hm l, hi, hpos l hl.2]
    intro u v huv he
    have he' : B u = B v := sub_left_inj.mp he
    by_cases hu : u = k
    · subst u; exact (hpass.trans_le (hmin v huv.1.symm)).ne he'
    by_cases hv : v = k
    · subst v; exact (hpass.trans_le (hmin u hu)).ne he'.symm
    rw [hoff hu, hoff hv] at he'
    exact hsep huv he'

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Layout

/-!
## Normal escape: a prototype on every centered joint

As in Paper I §2.6, use a bound binary and free site trajectories that miss by large
distances both ways (for three bodies, just forwards). The leading site angular contribution
has to vanish; use two orthogonal patterns on site labels.

Here is a variant of the construction that lets us hit the exact integrals by explicit
formulas, without implicit functions. Use just one spatial direction `e` for all positions,
including the binary. Transverse velocity uses another direction `f`, so angular momentum is
effectively scalar. Site positions use pattern A; transverse velocities use pattern B
(orthogonal in the mass metric). With ≥4 bodies both patterns have pairwise distinct values
on sites; for three bodies we drop that requirement on B. A small correction of the transverse
velocities along pattern A hits the prescribed angular momentum; then we can use
longitudinal site velocities (pattern A again) to fix the energy.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Layout Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {m : Mass ι} {i j : ι}

structure Scene (m : Mass ι) (i j : ι) (d : ℕ) where
  hm : m.Pos
  ne : i ≠ j
  P : Plane d
  A : ι → ℝ
  B : ι → ℝ
  g : Good m i j A B

namespace Scene

variable (S : Scene m i j d)

def X (r L : ℝ) := L • S.A + r • pair m i j
def Q (r L : ℝ) := S.P.line (S.X r L)
def T (p : ℝ) := S.B + p • S.A
def Y (p : ℝ) := S.T p + pair m i j
def start (r L p v : ℝ) := S.P.state (S.X r L) (v • S.A) (S.Y p)

variable (r L p v : ℝ)

local notation "AA" => dot m S.A S.A
local notation "BB" => dot m S.B S.B
local notation "D" => pair m i j
local notation "μ" => red m i j

lemma T_pair : S.T p j = S.T p i := by
  simp only [T, Pi.add_apply, Pi.smul_apply, S.g.pairA, S.g.pairB]

lemma com_start : m.com (S.start r L p v) = 0 := by
  refine S.P.com_state m ?_ ?_ ?_
  · rw [X, dot_add, dot_smul, S.g.meanA, dot_smul, dot_pair]
    simp
  · rw [dot_smul, S.g.meanA, mul_zero]
  · rw [Y, T, dot_add, dot_add, S.g.meanB, dot_smul, S.g.meanA, dot_pair]
    simp

lemma A_Y : dot m S.A (S.Y p) = p * AA := by
  rw [Y, T, dot_add, dot_add, S.g.orth, dot_smul, dot_pair, S.g.pairA, sub_self, mul_zero,
    zero_add, add_zero]

lemma Y_pair : S.Y p j - S.Y p i = 1 := by
  rw [Y, Pi.add_apply, Pi.add_apply, S.T_pair, add_sub_add_left_eq_sub, pair_sub S.hm S.ne]

lemma J_start : m.J (S.start r L p v) = (L * (p * AA) + r * μ) • S.P.dir := by
  rw [start, S.P.J_state, X, dot_comm, dot_add, dot_smul, dot_comm, S.A_Y, dot_smul,
    dot_pair, S.Y_pair, mul_one]

lemma YY : dot m (S.Y p) (S.Y p) = (BB + p ^ 2 * AA) + μ := by
  have hb : dot m S.B (S.Y p) = BB := by
    rw [Y, T, dot_add, dot_add, dot_smul, dot_comm m S.B S.A, S.g.orth, dot_pair, S.g.pairB]
    est
  conv_lhs => rhs; rw [Y, T]
  rw [dot_add, dot_add, dot_smul, dot_pair, S.Y_pair, dot_comm, hb, dot_comm m _ S.A,
    S.A_Y]
  est

lemma K_start :
    2 * m.K (S.start r L p v).2 = v ^ 2 * AA + dot m (S.Y p) (S.Y p) := by
  rw [start, S.P.K_state, dot_smul, dot_comm, dot_smul, sq, mul_assoc]

lemma Q_pair : S.Q r L j - S.Q r L i = r • S.P.e := by
  simp only [Q, Plane.line, X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [S.g.pairA, ← sub_smul, add_sub_add_left_eq_sub, ← mul_sub, pair_sub S.hm S.ne, mul_one]

lemma vel_pair : (S.start r L p v).2 j - (S.start r L p v).2 i = S.P.f := by
  simp only [start, Plane.state, Pi.smul_apply]
  rw [S.P.pt_sub, S.g.pairA, S.Y_pair, sub_self, Plane.pt, zero_smul, zero_add, one_smul]

def tag (i j k : ι) : Finset ι := if k = i then {i, j} else {k}

omit [Fintype ι] in
lemma tag_exists (a : Finset ι) (ha : BinarySite i j a) (hij : i ≠ j) :
    ∃ k ≠ j, a = tag i j k := by
  rcases ha with rfl | ⟨k, h1, h2, rfl⟩
  · exact ⟨i, hij, by simp [tag]⟩
  · exact ⟨k, h2, by simp [tag, h1]⟩

omit [Fintype ι] in
lemma center_tag (hm : m.Pos) (hij : i ≠ j)
    (q : Config ι d) {u : Config ι d} (w : V d) (hu : u j = u i)
    (hq : ∀ k, q k = u k + D k • w) {k} (hk : k ≠ j) :
    m.center (tag i j k) q = u k := by
  unfold tag
  split
  · subst k
    rw [m.center_pair hij, hq, hq, hu, smul_add (m i), smul_add (m j), add_add_add_comm,
      smul_smul (m i), smul_smul (m j), ← add_smul, ← add_smul, pair_sum m hij,
      zero_smul, add_zero, inv_smul_smul₀ (add_pos (hm i) (hm j)).ne']
  next hi => rw [hm.center_singleton, hq, pair_single m hi hk, zero_smul, add_zero]

lemma free_tag (t : ℝ) {k} (hk : k ≠ j) :
    m.free (tag i j k) (S.start r L p v) t =
      S.P.pt ((L + t * v) * S.A k) (t * S.T p k) := by
  have hq : m.center (tag i j k) (S.start r L p v).1 = (L * S.A k) • S.P.e := by
    refine center_tag S.hm S.ne _ (u := fun l => (L * S.A l) • S.P.e)
      (r • S.P.e) ?_ ?_ hk
    · rw [S.g.pairA]
    · intro l
      simp only [start, Plane.state, Plane.line, X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_smul, smul_smul, mul_comm r]
  have hu : m.center (tag i j k) (S.start r L p v).2 = S.P.pt (v * S.A k) (S.T p k) := by
    refine center_tag S.hm S.ne _ (u := fun l => S.P.pt (v * S.A l) (S.T p l))
      S.P.f ?_ ?_ hk
    · rw [S.g.pairA, S.T_pair]
    · intro l
      simp only [start, Plane.state, Plane.pt, Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_smul, add_assoc]
  rw [free, hq, hu, Plane.pt, Plane.pt, smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul, ← mul_assoc, ← add_mul]

/-! ### Separation estimates -/

def Gap (i j : ι) (A : ι → ℝ) (u : ℝ) : Prop :=
  ∀ k l, Apart i j k l → u ≤ |A k - A l|

lemma exists_gap :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ Gap i j S.A u ∧
      (4 ≤ Fintype.card ι → Gap i j S.B (2 * u)) := by
  have ha : ∀ᶠ u in 𝓝[>] (0 : ℝ), Gap i j S.A u := by
    unfold Gap
    simp only [eventually_all]
    intro k l h
    exact mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (S.g.sepA h))))
  have hb : ∀ᶠ u in 𝓝[>] (0 : ℝ), 4 ≤ Fintype.card ι → Gap i j S.B (2 * u) := by
    unfold Gap
    simp only [eventually_all]
    intro hn k l h
    have hh := half_pos (abs_pos.mpr (sub_ne_zero.mpr (S.g.sepB hn h)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hh)] with u hu
    rw [Set.mem_Iic] at hu
    est [hu]
  have hlo : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hhi : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  exact (hlo.and (hhi.and (ha.and hb))).exists

lemma gap_T {u : ℝ} (hu : 0 < u)
    (hb : 4 ≤ Fintype.card ι → Gap i j S.B (2 * u)) :
    ∀ᶠ p in 𝓝 (0 : ℝ), 4 ≤ Fintype.card ι → Gap i j (S.T p) u := by
  unfold Gap
  simp only [eventually_all]
  intro hn k l h
  have hc : ContinuousAt (fun p => |S.T p k - S.T p l|) 0 := by
    simp only [T, Pi.add_apply, Pi.smul_apply]
    fun_prop
  apply hc (Ici_mem_nhds _)
  simpa [T] using (show u < 2 * u by est [hu]).trans_le (hb hn k l h)

lemma pt_bound {P : Plane d} {L v u M a b t : ℝ}
    (hu : 0 < u) (hv : 1 ≤ v) (hM : v ≤ M) (hL : 0 ≤ L)
    (ha : u ≤ |a|) (hb : t < 0 → u ≤ |b|) :
    u / (M + 2) * (L + |t|) ≤ ‖P.pt ((L + t * v) * a) (t * b)‖ := by
  set R := ‖P.pt ((L + t * v) * a) (t * b)‖
  have hx : |L + t * v| * u ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ?_
    rw [← abs_mul]
    exact P.x_le _ _
  rcases lt_or_ge t 0 with ht | ht
  · have hy : |t| * u ≤ R := by
      refine le_trans (mul_le_mul_of_nonneg_left (hb ht) (abs_nonneg _)) ?_
      rw [← abs_mul]
      exact P.y_le _ _
    est [hx, hy, hu, hv, hM]
  · est [hx, ht, hu, hv, hM, hL]

variable {r L p v} {u M : ℝ}

lemma free_sep (r : ℝ)
    (hu : 0 < u) (hv : 1 ≤ v) (hM : v ≤ M) (hL : 0 ≤ L)
    (hA : Gap i j S.A u) {t : ℝ} (hT : t < 0 → Gap i j (S.T p) u)
    (a b : Finset ι) (ha : BinarySite i j a) (hb : BinarySite i j b) (hne : a ≠ b) :
    u / (M + 2) * (L + |t|) ≤ ‖m.free a (S.start r L p v) t - m.free b (S.start r L p v) t‖ := by
  obtain ⟨k, hk, rfl⟩ := tag_exists a ha S.ne
  obtain ⟨l, hl, rfl⟩ := tag_exists b hb S.ne
  have hkl : k ≠ l := by rintro rfl; exact hne rfl
  have hap : Apart i j k l := by
    refine ⟨hkl, ?_⟩
    rcases eq_or_ne k i with rfl | h
    · exact .inr (by simp [hl, hkl.symm])
    · exact .inl (by simp [hk, h])
  rw [S.free_tag _ _ _ _ _ hk, S.free_tag _ _ _ _ _ hl, S.P.pt_sub, ← mul_sub, ← mul_sub]
  exact pt_bound hu hv hM hL (hA k l hap) (fun ht => hT ht k l hap)

lemma distance_eventually (hr : 0 < r) :
    ∀ᶠ L in atTop, ∀ k l, k ≠ l → r ≤ ‖S.Q r L k - S.Q r L l‖ := by
  simp only [eventually_all]
  intro k l hkl
  by_cases hap : Apart i j k l
  · have ha := abs_pos.mpr (sub_ne_zero.mpr (S.g.sepA hap))
    filter_upwards [eventually_ge_atTop 0,
      eventually_ge_atTop ((r + |r * (D k - D l)|) / |S.A k - S.A l|)] with L hL h
    simp only [Q, Plane.line, X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_smul, norm_smul, S.P.he, mul_one, Real.norm_eq_abs, add_sub_add_comm,
      ← mul_sub, ← mul_sub]
    replace h := (div_le_iff₀ ha).mp h
    rw [← abs_of_nonneg hL, ← abs_mul] at h
    est [h]
  · have hh (L) : ‖S.Q r L j - S.Q r L i‖ = r := by
      rw [S.Q_pair, norm_smul, S.P.he, mul_one, Real.norm_of_nonneg hr.le]
    apply Eventually.of_forall
    intro L
    have : k ∈ ({i, j} : Finset ι) ∧ l ∈ ({i, j} : Finset ι) :=
      ⟨of_not_not (fun h => hap ⟨hkl, .inl h⟩), of_not_not (fun h => hap ⟨hkl, .inr h⟩)⟩
    simp only [mem_insert, mem_singleton] at this
    rcases this with ⟨rfl | rfl, rfl | rfl⟩
    · contradiction
    · rw [norm_sub_rev, hh]
    · rw [hh]
    · contradiction

lemma potential (hr : 0 < r) :
    ∀ᶠ L in atTop, S.Q r L ∈ regularConfig ∧
      m i * m j / r ≤ m.U (S.Q r L) ∧ m.U (S.Q r L) ≤ m.total ^ 2 / (2 * r) := by
  have : Nontrivial ι := ⟨i, j, S.ne⟩
  filter_upwards [S.distance_eventually hr] with L h
  have hm : r ≤ minSep (S.Q r L) := by
    obtain ⟨k, l, hkl, he⟩ := exists_minSep (S.Q r L)
    exact (h k l hkl).trans_eq he.symm
  have ho := minSep_pos_iff.mp (hr.trans_le hm)
  refine ⟨ho, ?_, (S.hm.U_le ho).trans ?_⟩
  · have he := S.hm.le_U (S.Q r L) i j
    rw [norm_sub_rev, S.Q_pair, norm_smul, S.P.he, mul_one, Real.norm_of_nonneg hr.le] at he
    exact he
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by est [hr]) (by est [hm])

/-! ### Imposing the integrals -/

lemma small (E : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ‖S.P.f‖ ^ 2 / 2 - (m i + m j) / r ≤ -r ∧
      0 < 2 * E + m i * m j / r ∧
      AA + (BB + AA + μ) ≤ 2 * (E + m i * m j / r) := by
  have ht (x : ℝ) (hx : 0 < x) :
      Tendsto (fun r => x / r) (𝓝[>] (0 : ℝ)) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have hs := ht _ (add_pos (S.hm i) (S.hm j))
  have hp := ht _ (mul_pos (S.hm i) (S.hm j))
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one),
    hs.eventually (eventually_ge_atTop 2), hp.eventually (eventually_gt_atTop (-2 * E)),
    hp.eventually (eventually_ge_atTop ((AA + (BB + AA + μ)) / 2 - E))]
    with r hr hle hsum hpos hbig
  rw [Set.mem_Iic] at hle
  rw [S.P.hf]
  exact ⟨hr, by est [hle, hsum], by est [hpos], by est [hbig]⟩

lemma tune_speed {E lo hi a b : ℝ} (ha : 0 < a)
    (he : a + b ≤ 2 * (E + lo)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ U y : ℝ, lo ≤ U → U ≤ hi → 0 ≤ y → y ≤ b →
      ∃ v : ℝ, 1 ≤ v ∧ v ≤ M ∧ v ^ 2 * a + y = 2 * (E + U) := by
  refine ⟨_, le_max_left 1 (Real.sqrt (2 * (E + hi) / a)), ?_⟩
  intro U y hlo hhi hy hy'
  let w := (2 * (E + U) - y) / a
  have hw : 1 ≤ w := (le_div_iff₀ ha).mpr (by est [he, hlo, hy'])
  refine ⟨Real.sqrt w, by est [hw], le_max_of_le_right ?_, ?_⟩
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by est [hhi, hy]) ha.le)
  rw [Real.sq_sqrt (zero_le_one.trans hw)]
  est +zeta [ha]

lemma launches (hr : 0 < r) (hL : 0 ≤ L)
    (hsmall : ‖S.P.f‖ ^ 2 / 2 - (m i + m j) / r ≤ -r) (hq : S.Q r L ∈ regularConfig)
    (hu : 0 < u) (hv : 1 ≤ v) (hM : v ≤ M)
    (hA : Gap i j S.A u) (hT : 4 ≤ Fintype.card ι → Gap i j (S.T p) u) :
    m.Outgoing i j r (u / (M + 2)) L (S.start r L p v) ∧
      (4 ≤ Fintype.card ι →
        m.Outgoing i j r (u / (M + 2)) L (reversePhase (S.start r L p v))) := by
  let z := S.start r L p v
  have hx : z.1 j - z.1 i = r • S.P.e := S.Q_pair r L
  have hy : z.2 j - z.2 i = S.P.f := S.vel_pair r L p v
  have he : m.pairEnergy i j z ≤ -r := by
    rw [pairEnergy, Kepler.energy, hx, hy, norm_smul, S.P.he, mul_one,
        Real.norm_of_nonneg hr.le]
    exact hsmall
  have hs : r ≤ ‖pairSpin i j z‖ := by
    rw [pairSpin, hx, hy, map_smul, smul_apply, norm_smul, ← Plane.dir, S.P.norm_dir,
      mul_one, Real.norm_of_nonneg hr.le]
  refine ⟨⟨hq, he, hs, fun t ht a b ha hb hn => ?_⟩, fun hn => ⟨hq, ?_, ?_, ?_⟩⟩
  · simpa only [abs_of_nonneg ht] using
      S.free_sep r hu hv hM hL hA (p := p) (t := t) (fun h => (h.not_ge ht).elim) a b ha hb hn
  · rw [pairEnergy, reversePhase_fst, reversePhase_snd, Pi.neg_apply, Pi.neg_apply,
      ← neg_sub', Kepler.energy, norm_neg]
    exact he
  · rw [pairSpin, reversePhase_fst, reversePhase_snd, Pi.neg_apply, Pi.neg_apply,
      ← neg_sub', map_neg, norm_neg]
    exact hs
  · intro t ht a b ha hb hab
    have hf (c) : m.free c (reversePhase (S.start r L p v)) t =
        m.free c (S.start r L p v) (-t) := by
      rw [free, reversePhase_fst, reversePhase_snd, map_neg, smul_neg, free, neg_smul]
    rw [hf, hf]
    simpa only [abs_neg, abs_of_nonneg ht] using
      S.free_sep r hu hv hM hL hA (t := -t) (fun _ => hT hn) a b ha hb hab

def Goal (m : Mass ι) (i j : ι) (E : ℝ) (J : Biv d) : Prop :=
  ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ h ≤ 1 ∧
    ∀ᶠ L in atTop, ∃ z : Phase ι d, m.com z = 0 ∧ m.H z = E ∧ m.J z = J ∧
      2 * m.H z + m.U z.1 ≠ 0 ∧ m.Outgoing i j c h L z ∧
      (4 ≤ Fintype.card ι → m.Outgoing i j c h L (reversePhase z))

lemma achieve (E s : ℝ) : Goal m i j E (s • S.P.dir) := by
  obtain ⟨r, hr, hsmall, hpos, he⟩ := S.small E
  obtain ⟨u, hu, hu1, hA, hB⟩ := S.exists_gap
  obtain ⟨M, hM, htune⟩ :=
    tune_speed (hi := m.total ^ 2 / (2 * r)) S.g.pos he
  refine ⟨r, u / (M + 2), hr, by est [hu, hM], by est [hu1, hM], ?_⟩
  have ht : Tendsto (fun L => ((s - r * μ) / AA) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [S.potential hr, eventually_gt_atTop 0, ht.eventually (S.gap_T hu hB),
    ht (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)]
    with L hlo hL hT hp1
  obtain ⟨ho, hlo, hhi⟩ := hlo
  let p := ((s - r * μ) / AA) / L
  have hp : |p| ≤ 1 := by
    change dist p 0 ≤ 1 at hp1
    rwa [dist_zero_right] at hp1
  have hyy : dot m (S.Y p) (S.Y p) ≤ BB + AA + μ := by
    rw [S.YY]
    est [hp, S.g.pos]
  obtain ⟨v, hv, hv', hvE⟩ := htune _ _ hlo hhi (dot_nonneg S.hm _) hyy
  have hE : m.H (S.start r L p v) = E := by
    change m.K _ - m.U (S.Q r L) = E
    est [(S.K_start r L p v).trans hvE]
  refine ⟨S.start r L p v, S.com_start .., hE, ?_, ?_,
    S.launches hr hL.le hsmall ho hu hv hv' hA hT⟩
  · rw [S.J_start]
    congr 1
    est +zeta [S.g.pos, hL]
  · rw [hE]
    exact (hpos.trans_le (add_le_add_right hlo _)).ne'

end Scene

/-- A prototype for joint energy-angular level `(E, J)`, with no center drift. -/
theorem Pos.prototype (hm : m.Pos) (hn : 3 ≤ Fintype.card ι) (hij : i ≠ j)
    (hd : d = 2 ∨ d = 3) (E : ℝ) (J : Biv d) :
    ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ h ≤ 1 ∧
      ∀ᶠ L in atTop, ∃ z : Phase ι d, m.com z = 0 ∧ m.H z = E ∧ m.J z = J ∧
        2 * m.H z + m.U z.1 ≠ 0 ∧ m.Outgoing i j c h L z ∧
        (4 ≤ Fintype.card ι → m.Outgoing i j c h L (reversePhase z)) := by
  obtain ⟨P, s, rfl⟩ := exists_plane hd J
  obtain ⟨A, B, h⟩ := exists_layout hm hn hij
  exact Scene.achieve ⟨hm, hij, P, A, B, h⟩ E s

end OAI.MathematicalPhysics.NewtonianGravity.Mass

/-! ## The volume conclusions -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos

open MeasureTheory Filter Set Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}

/-! ### Bounding volume from below by moving a neighborhood -/

def desired (m : Mass ι) (d : ℕ) : Set (Phase ι d) :=
  {z | m.Normal .future z ∧ (4 ≤ Fintype.card ι → m.Normal .past z)}

lemma desired_flow {x : Phase ι d} (hx : x ∈ interior (desired m d)) {t : ℝ}
    (ht : t ∈ (m.vf d).times x) :
    (m.vf d).flow t x ∈ interior (desired m d) := by
  obtain ⟨ht', he⟩ := (m.vf d).neg_pair ht
  rw [← he, mem_interior_iff_mem_nhds] at hx
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [((m.vf d).isOpen_source (-t)).mem_nhds ht',
    ((m.vf d).continuousAt_flow_const ht') hx] with y hy hy'
  exact ⟨(normal_flow hy).mp hy'.1, fun h => (normal_flow hy).mp (hy'.2 h)⟩

lemma infinite_of_escape (hm : m.Pos) {l : Level d} {z : Phase ι d}
    (hz : z ∈ m.locus l) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ x in 𝓝 z, x ∈ desired m d ∧
      ∀ t : ℝ, 0 ≤ t → a * t ≤ diameter ((m.vf d).flow t x).1) :
    m.vol l (interior (desired m d)) = ⊤ := by
  let W := interior (desired m d)
  let V (t : ℝ) := W ∩ {x | a * t ≤ diameter x.1}
  have hmono : Antitone V := fun _ _ hst _ hx =>
    ⟨hx.1, (mul_le_mul_of_nonneg_left hst ha.le).trans hx.2⟩
  have hempty : ⋂ t, V t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨t, ht⟩ := exists_gt (diameter x.1 / a)
    exact ((div_lt_iff₀' ha).mp ht).not_ge (mem_iInter.mp hx t).2
  have hvm (t) : MeasurableSet (V t) :=
    isOpen_interior.measurableSet.inter
      (measurableSet_le measurable_const (continuous_diameter.comp continuous_fst).measurable)
  by_contra hfin
  have hlim := tendsto_measure_iInter_atTop (μ := m.vol l) (fun t => (hvm t).nullMeasurableSet)
    hmono ⟨0, ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨U, hU, hopen, hzu⟩ := mem_nhds_iff.mp h
  have hsub : U ⊆ W := interior_maximal (fun x hx => (hU hx).1) hopen
  apply (hm.vol_pos hz (hopen.mem_nhds hzu)).not_ge
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs : U ⊆ (m.vf d).source t := fun x hx =>
    (m.vf d).life_top_iff.mp (hU hx).1.1.2.1 t ht
  rw [← (hm.carries_flow l t).measure_image_of_subset hs]
  apply measure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨desired_flow (hsub hx) (hs hx), (hU hx).2 t ht⟩

/-! ### Three or more bodies -/

lemma level_values (l : Level d) : ∃ E J, l.proj (0, E, J) = l.value := by
  cases l with
  | lab | centered => exact ⟨0, 0, rfl⟩
  | labEnergy E | energy E => exact ⟨E, 0, rfl⟩
  | labJoint E J | joint E J => exact ⟨E, J, rfl⟩

lemma locus_of_center {z : Phase ι d} (hg : z ∈ m.goodCenter d)
    {l : Level d} (hv : l.proj (0, m.H z, m.J z) = l.value) : z ∈ m.locus l := by
  obtain ⟨ho, hc, -, hr⟩ := hg
  rw [mem_locus]
  refine ⟨ho, ?_, ?_⟩
  · rw [← hc] at hv
    exact hv
  intro a
  obtain ⟨w, hw⟩ := (l.surjective_proj.comp hr) a
  exact ⟨w, (m.fderiv_integrals_apply l ho w).trans hw⟩

public lemma infinite_interior_escape (hm : m.Pos) (hn : 3 ≤ Fintype.card ι)
    (hd : d = 2 ∨ d = 3) (l : Level d) :
    m.vol l (interior {z | m.Normal .future z ∧ (4 ≤ Fintype.card ι → m.Normal .past z)}) =
      ⊤ := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨E, J, hv⟩ := level_values l
  obtain ⟨c, h, hc, hh, hle, hp⟩ := hm.prototype hn hij hd E J
  obtain ⟨L, hL, hp, he⟩ := ((eventually_ge_atTop 0).and
    (hp.and (hm.outgoing_escape (d := d) hn hij hc hh hle))).exists
  obtain ⟨z, hc0, rfl, rfl, hvrl, hout, hrev⟩ := hp
  have hspin : pairSpin i j z ≠ 0 := norm_pos_iff.mp (hc.trans_le hout.spin)
  have hg := hm.goodCenter_of_pair hd hout.mem hc0 hvrl hspin
  have hpast : ∀ᶠ x in 𝓝 z, 4 ≤ Fintype.card ι → m.Normal .past x := by
    rw [eventually_all]
    intro hn4
    filter_upwards [(reversePhase.continuous.tendsto z).eventually
      (he (reversePhase z) (hrev hn4))] with x hx
    exact (m.normal_reversePhase .future x).mp hx.1
  have ha : 0 < h / 4 := by est [hh]
  apply infinite_of_escape hm (locus_of_center hg hv) ha
  filter_upwards [he z hout, hpast] with x hx hx'
  exact ⟨⟨hx.1, hx'⟩, fun t ht => le_trans (by est [ha, hL]) (hx.2 t ht)⟩

/-! ### Two bodies: nonempty regular levels -/

open Layout

lemma binary_center (hm : m.Pos) (hn : Fintype.card ι = 2)
    (hd : d = 2 ∨ d = 3) (P : Plane d) (E : ℝ) :
    ∃ z ∈ m.goodCenter d, m.H z = E ∧ ∃ s : ℝ, m.J z = s • P.dir := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hmij := mul_pos (hm i) (hm j)
  let r := m i * m j / (2 * |E| + 1)
  have hr : 0 < r := div_pos hmij (by est)
  have hμ := red_pos hm i j
  let v := Real.sqrt (2 * (E + (2 * |E| + 1)) / red m i j)
  have hv : 0 < v := Real.sqrt_pos.mpr (by est [hμ])
  let z := P.state (r • pair m i j) 0 (v • pair m i j)
  have hc : m.com z = 0 := by
    refine P.com_state m ?_ (dot_zero ..) ?_
    all_goals rw [dot_smul, dot_pair]; simp
  have hx : z.1 j - z.1 i = r • P.e := by
    simp only [z, Plane.state, Plane.line, Pi.smul_apply, smul_eq_mul]
    rw [← sub_smul, ← mul_sub, pair_sub hm hij, mul_one]
  have hU : m.U z.1 = 2 * |E| + 1 := by
    rw [m.U_binary hn hij, hx, norm_smul, P.he, mul_one, Real.norm_of_nonneg hr.le]
    dsimp [r]
    est [hmij]
  have ho : z ∈ ordinary := by
    intro k l he
    by_contra hkl
    rw [m.U_binary hn hkl, he, sub_self, norm_zero, div_zero] at hU
    est [hU]
  have hK : 2 * m.K z.2 = v * (v * red m i j) := by
    rw [P.K_state, dot_zero, zero_add, dot_smul, dot_comm, dot_smul, pair_quad hm hij]
  have hE : m.H z = E := by
    rw [H, hU]
    dsimp [v] at hK
    est [hK, hμ]
  have hJ : m.J z = (v * (r * red m i j)) • P.dir := by
    rw [P.J_state, dot_smul, dot_comm, dot_smul, pair_quad hm hij]
  refine ⟨z, hm.goodCenter_of_mem hd ho hc (.inl ?_) ?_, hE, _, hJ⟩
  · rw [hE, hU]
    est
  · rw [hJ]
    exact smul_ne_zero (mul_pos hv (mul_pos hr hμ)).ne'
      (norm_ne_zero_iff.mp (by rw [P.norm_dir]; exact one_ne_zero))

lemma binary_lab (hm : m.Pos) (hn : Fintype.card ι = 2)
    (hd : d = 2 ∨ d = 3) (E : ℝ) (J : Biv d) :
    (m.locus (.labJoint E J)).Nonempty := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P, s, rfl⟩ := exists_plane hd J
  obtain ⟨z, hg, he, s', hj⟩ := binary_center hm hn hd P (E - 1 / 2)
  let a : Trunk d := (((s - s') • P.e, P.f), E, s • P.dir)
  refine ⟨_, hm.mem_locus_galilean _ (a := a) (z := z) rfl (locus_of_center hg ?_)⟩
  have ha : a.energy = m.H z := by
    rw [he]
    change E - ‖P.f‖ ^ 2 / 2 = _
    rw [P.hf, one_pow]
  have hb : a.angular = m.J z := by
    rw [hj]
    change s • P.dir - wedge ((s - s') • P.e) P.f = _
    rw [map_smul, smul_apply, ← Plane.dir, ← sub_smul, sub_sub_cancel]
  rw [ha, hb]
  rfl

public lemma binary_nonempty (hm : m.Pos) (hn : Fintype.card ι = 2)
    (hd : d = 2 ∨ d = 3) {l : Level d} (hl : m.Admissible l) :
    (m.locus l).Nonempty := by
  have h (l : Level d) (E : ℝ) (hv : ∀ J, l.proj (0, E, J) = l.value) :
      (m.locus l).Nonempty := by
    obtain ⟨P, _⟩ := exists_plane hd 0
    obtain ⟨z, hg, rfl, _⟩ := binary_center hm hn hd P E
    exact ⟨_, locus_of_center hg (hv _)⟩
  cases l with
  | lab | centered => exact h _ 0 (fun _ => rfl)
  | labEnergy E | energy E => exact h _ E (fun _ => rfl)
  | labJoint => exact binary_lab hm hn hd _ _
  | joint =>
    rcases hl with h3 | h2
    · omega
    · exact h2.2

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos
