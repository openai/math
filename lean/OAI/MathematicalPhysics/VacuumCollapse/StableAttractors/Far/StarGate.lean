module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Sampler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-! # Star gate kinematics (Beam.4)

The star-of-copies construction,
with singleton as a special case (`Trial`).
Both null tests and two-plane tests are quadratic in null rotation
parameters (`Bench`). We analyze identically-vanishing tests through
their constant terms and certain leading coefficients seen on bit
vectors (`not_mixed`, `in_pair`); this exact algebra is then sufficient
for the quantitative proof by a finite palette argument and the
general quadratic sampler.

Also detector kinematics (disjoint rows).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.StarGate

set_option autoImplicit false

open Finset Topology
open scoped Dominance Entries Est Price
local notation "B" => (Mat.bil (mink 3))

variable {n : ℕ}

/-! ## Decode a word

A row code uses integers on *signed* legs; constant codes
correspond to multiples of the row relation.
-/

abbrev Code (n : ℕ) := RayId n → ℤ

def pack (s : StarGate n) (i : Addr) : Code n →+ Word :=
  .mk' (fun c => ∑ j, single (s.port i j) (c j * sgn j))
    fun x y => by simp only [Pi.add_apply, add_mul, Finsupp.single_add, sum_add_distrib]

variable {s : StarGate n} {i : Addr} {P : Collision n} {h : RayId n} {w : Word}

def one (j : RayId n) (a : ℤ) : Code n := fun k => if k = j then a else 0

lemma pack_one (j : RayId n) (a : ℤ) :
    s.pack i (one j a) = single (s.port i j) (a * sgn j) := by
  change ∑ k, single (s.port i k) (one j a k * sgn k) = _
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp [one]
  · intro k _ ne; simp [one, ne]

lemma pack_const (a : ℤ) :
    s.pack i (fun _ => a) = a • (s.recipe.row i).rel := by
  change ∑ j, single (s.port i j) (a * _) =
    a • ((∑ j, single (s.leaf i j) (sign j)) - single (s.out i) 1)
  rw [Fintype.sum_option, smul_sub, smul_sum]
  simp only [port, sgn, Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg, Finsupp.single_neg]
  abel

lemma momentum_pack (L : Addr → Label) (c : Code n) :
    momentum L (s.pack i c) = (s.collision L i).comb c := by
  change eval _ (∑ _, _) = ∑ _, _
  simp only [eval_sum, eval_single, Collision.leg, collision_atLeg, mul_smul]

/-! Every supported word is a sum of row words, with bounded coefficients. -/

abbrev slots (s : StarGate n) := s.ins ∪ s.outs

def owner (s : StarGate n) (a : Addr) : Addr × RayId n :=
  Classical.epsilon fun ij => ij.1 ∈ s.keys ∧ s.port ij.1 ij.2 = a

lemma owner_spec {a : Addr} (ha : a ∈ s.slots) :
    (s.owner a).1 ∈ s.keys ∧ s.port (s.owner a).1 (s.owner a).2 = a := by
  obtain ⟨i, hi, j, e⟩ := s.mem_union_iff.mp ha
  exact Classical.epsilon_spec
    (p := fun ij : Addr × RayId n => ij.1 ∈ s.keys ∧ s.port ij.1 ij.2 = a) ⟨⟨i, j⟩, hi, e⟩

def decode (s : StarGate n) (w : Word) (i : Addr) : Code n :=
  ∑ a ∈ w.support, if i = (s.owner a).1
    then one (s.owner a).2 (w a * sgn (s.owner a).2)
    else 0

lemma decode_eq (hw : w.support ⊆ s.slots) :
    (∑ i ∈ s.keys, s.pack i (s.decode w i)) = w := by
  simp only [decode, map_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl ?_) w.sum_single
  intro a ha
  obtain ⟨hi, e⟩ := owner_spec (hw ha)
  rw [sum_eq_single_of_mem _ hi]
  · rw [ite_eq_left rfl, pack_one, e]
    rcases sgn_cases (s.owner a).2 with h | h <;> simp [h]
  · intro k _ ne; simp [ne]

lemma momentum_decode (hw : w.support ⊆ s.slots) (L : Addr → Label) :
    momentum L w = ∑ i ∈ s.keys, (s.collision L i).comb (s.decode w i) := by
  conv_lhs => rw [← decode_eq hw]
  exact (eval_sum ..).trans (sum_congr rfl fun _ _ => momentum_pack ..)

def box (n m : ℕ) : Set (Code n) :=
  Set.Icc (fun _ => -(m : ℤ)) (fun _ => m)

lemma finite_box (n m : ℕ) : (box n m).Finite :=
  (Set.Finite.pi fun _ => Set.finite_Icc (-(m : ℤ)) (m : ℤ)).subset
    (fun _ h i _ => ⟨h.1 i, h.2 i⟩)

lemma inbox (s : StarGate n) {m} (hm : mass w ≤ m) (T) : ∑ i ∈ T, s.decode w i ∈ box n m := by
  suffices ∀ j, |(∑ i ∈ T, s.decode w i) j| ≤ (m : ℤ) from
    ⟨fun j => (abs_le.mp (this j)).1, fun j => (abs_le.mp (this j)).2⟩
  intro j
  unfold decode
  rw [sum_comm, Finset.sum_apply]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (Int.ofNat_le.mpr hm)
  rw [mass, Finsupp.sum, Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_ite_eq']
  split
  · simp only [one]
    rcases sgn_cases (s.owner a).2 with h | h <;> split <;> simp [h]
  · simp

/-- Ports `h` of all rows are the same slot. Vacuous for singleton. -/
def Shared (s : StarGate n) (h : RayId n) :=
  ∀ i ∈ s.keys, ∀ k ∈ s.keys, s.port i h = s.port k h

/-! ## Projecting to harmonics -/

lemma off_eq {c : Code n} {a} (e : ∀ j ≠ h, c j = a) :
    c = one h (c h - a) + fun _ => a := by
  ext j
  simp only [one, Pi.add_apply]
  split <;> simp [*]

lemma proj_const (hn : n = 3 ∨ n = 4) (hi : i ∈ s.keys) (a : ℤ) :
    s.recipe.proj (s.pack i fun _ => a) = 0 := by
  rw [pack_const, Recipe.proj_zsmul, (s.wf hn).proj_rel hi, smul_zero]

lemma proj_off (hn : n = 3 ∨ n = 4) (hi : i ∈ s.keys) {c : Code n} {a}
    (e : ∀ j ≠ h, c j = a) :
    s.recipe.proj (s.pack i c) =
      s.recipe.proj (single (s.port i h) ((c h - a) * sgn h)) := by
  nth_rw 1 [off_eq e]
  rw [map_add, Recipe.proj_add, proj_const hn hi, add_zero, pack_one]

lemma proj_null (hp : P.Generic) (hi : i ∈ s.keys) {c : Code n}
    (h : B (P.comb c) (P.comb c) = 0) :
    ∃ a z, s.recipe.proj (s.pack i c) = s.recipe.proj (single a z) := by
  obtain ⟨_, _, he⟩ := hp.sq _ h
  exact ⟨_, _, proj_off hp.arity hi he⟩

/-- Rows orthogonal to the shared leg S reduce, modulo row relations,
to S-multiples by genericity. So if all but row i are like this, the
aggregate row code can be packed in row i. -/
lemma collapse (hp : P.Generic) (f : s.Shared h) (hw : w.support ⊆ s.slots)
    (hi : i ∈ s.keys)
    (hz : ∀ k ∈ s.keys, k ≠ i → B (P.leg h) (P.comb (s.decode w k)) = 0) :
    s.recipe.proj w = s.recipe.proj (s.pack i (∑ k ∈ s.keys, s.decode w k)) := by
  conv_lhs => rw [← decode_eq hw]
  rw [map_sum, Recipe.proj_sum, Recipe.proj_sum]
  apply sum_congr rfl
  intro k hk
  by_cases e : k = i
  · rw [e]
  obtain ⟨_, hh⟩ := hp.orth _ _ (hz k hk e)
  rw [proj_off hp.arity hi hh, proj_off hp.arity hk hh, f _ hk _ hi]

def combine (P : Collision n) : Code n →+ X 4 :=
  .mk' P.comb fun x y => by simp only [Collision.comb, Pi.add_apply, add_smul, sum_add_distrib]

lemma comb_add (P : Collision n) (b c) :
    P.comb (b + c) = P.comb b + P.comb c := map_add (combine P) b c

lemma comb_const (hp : P.Ok) (a : ℤ) : P.comb (fun _ => a) = 0 := by
  rw [Collision.comb, ← smul_sum, hp.sum_leg, smul_zero]

lemma comb_one (P : Collision n) (j) (a : ℤ) :
    P.comb (one j a) = (a : ℝ) • P.leg j := by
  rw [Collision.comb, sum_eq_single_of_mem j (mem_univ j)]
  · rw [Int.cast_smul_eq_zsmul]; simp [one]
  · intro k _ ne; simp [one, ne]

/-! ## The Gram obstruction -/

def gram (S A W : X 4) := B S A * B W W - 2 * B S W * B A W

local macro "bil" : tactic =>
  `(tactic| simp only [gram, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
    Mat.bil_smul_right, smul_eq_mul, mink_comm] at *)

section
variable {S A : X 4}

lemma gram_left (hs : B S S = 0) (t : ℝ) (W : X 4) :
    gram S A (t • S + W) = gram S A W := by
  bil
  price +ideal

lemma gram_right (ha : B A A = 0) (t : ℝ) (W : X 4) :
    gram S A (t • A + W) = gram S A W := by
  bil
  price +ideal

lemma gram_third {D : X 4} (hd : B D D = 0) (h : B S D ≠ 0) (g : B A D ≠ 0)
    {t : ℤ} (e : gram S A ((t : ℝ) • D) = 0) : t = 0 := by
  bil
  price

end

lemma two_more (j : RayId 3) (h : RayId 3) (ne : j ≠ h) :
    ∃ d : RayId 3, d ≠ j ∧ d ≠ h ∧ ∃ r : RayId 3,
      r ≠ j ∧ r ≠ h ∧ r ≠ d ∧ ∀ k : RayId 3, k = j ∨ k = h ∨ k = d ∨ k = r := by
  revert j h; decide

/-- Vanishing Gram in the target cubic row: subtract off a constant
code to eliminate the fourth leg, then test against the third. -/
lemma proj_gram {s : StarGate 3} {P : Collision 3} (hp : P.Ok)
    (hi : i ∈ s.keys) {h j : RayId 3} (ne : j ≠ h) {c : Code 3}
    (hz : gram (P.leg h) (P.leg j) (P.comb c) = 0) :
    s.recipe.InPair (s.port i j) (s.port i h) (s.pack i c) := by
  obtain ⟨d, dj, dh, r, rj, rh, rd, exh⟩ := two_more _ _ ne
  let a := c r
  let b := fun k => c k - a
  have dec : c = one j (b j) + (one h (b h) + one d (b d)) + fun _ => a := by
    ext k
    rcases exh k with rfl | rfl | rfl | rfl <;>
      simp [one, *, dj.symm, dh.symm, ne.symm, a, b]
  rw [dec, comb_add, comb_const hp, add_zero, comb_add, comb_add,
    comb_one, comb_one, comb_one, gram_right (hp.leg_null _), gram_left (hp.leg_null _)] at hz
  have ed := gram_third (hp.leg_null _) (hp.leg_pair dh.symm) (hp.leg_pair dj.symm) hz
  refine ⟨b j * sgn j, b h * sgn h, ?_⟩
  rw [dec, map_add, Recipe.proj_add, proj_const hp.arity hi, add_zero, map_add, map_add,
    pack_one, pack_one, pack_one, ed, zero_mul, Finsupp.single_zero, add_zero]

/-! ## One-parameter null rotation fixing a shared leg -/

structure Axis where
  S : X 4
  e : X 4

namespace Axis

structure Good (a : Axis) : Prop where
  null : B a.S a.S = 0
  orth : B a.S a.e = 0
  unit : B a.e a.e = 1

def R (a : Axis) (t : ℝ) : X 4 →+ X 4 :=
  .mk' (fun x => (- t * B a.e x - t ^ 2 / 2 * B a.S x) • a.S + (t * B a.S x) • a.e + x)
    fun x y => by
      rw [Mat.bil_add_right, Mat.bil_add_right]
      entries (stop := [Mat.bil])

lemma R_eq (a : Axis) (t : ℝ) (x : X 4) :
    a.R t x = (- t * B a.e x - t ^ 2 / 2 * B a.S x) • a.S + (t * B a.S x) • a.e + x := rfl

lemma R_zero (a : Axis) (x : X 4) : a.R 0 x = x := by simp [R_eq]

namespace Good
variable {a : Axis} (ha : a.Good)
include ha

lemma fix (t : ℝ) : a.R t a.S = a.S := by
  simp [R_eq, ha.null, (mink_comm _ _).trans ha.orth]

lemma fix_pair (t : ℝ) (x : X 4) : B a.S (a.R t x) = B a.S x := by
  simp [R_eq, Mat.bil_add_right, Mat.bil_smul_right, ha.null, ha.orth]

lemma diff_pair (t u : ℝ) (x y : X 4) :
    B (a.R t x) (a.R u y) = B (a.R (t - u) x) y := by
  simp only [R_eq]
  cases ha
  bil
  price +ideal

lemma pair (t : ℝ) (x y : X 4) :
    B (a.R t x) (a.R t y) = B x y := by rw [ha.diff_pair, sub_self, R_zero]

end Good
end Axis

def axis (P : Collision n) (h : RayId n) : Axis :=
  ⟨P.leg h, X.cons 0 (P.atLeg h).e₁⟩

lemma good (hp : P.Ok) (h : RayId n) : (axis P h).Good := by
  let hl := hp.atLeg h
  refine ⟨hp.leg_null h, ?_, ?_⟩
  · cases sgn_cases h <;>
      simp only [axis, Collision.leg, *, one_smul, neg_smul] <;>
      entries (defs := [mink, Label.cov]) [hl.dir_dot_e₁]
  · simp only [axis]
    entries (defs := [mink, Label.cov]) [hl.e₁_dot_e₁]

/-! ## A batch of quadratic tests -/

open Sampler

abbrev Params := Box Addr

lemma leading_sum {S : Finset Addr} {f : Addr → Params → ℝ} {lead : Addr → ℝ} {y z}
    (h : ∀ i, Leading (f i) y (lead i))
    (e : z = ∑ i ∈ S, lead i) :
    Leading (fun p => ∑ i ∈ S, f i p) y z := by
  intro x t
  simp only [h _ x t, sum_add_distrib, e, mul_sum]

/-- Slots and hub, radius of perturbation, anchor to be held fixed. -/
structure Bench (P : Collision n) where
  s : StarGate n
  h : RayId n
  r : ℝ
  anchor : Addr

namespace Bench

variable (b : Bench P)

abbrev a := axis P b.h

def angle (p : Params) (i : Addr) := b.r * (p i - p b.anchor)
def move (p : Params) (i : Addr) := b.a.R (b.angle p i)

-- Row source, total momentum, square test, Gram test.

def src (w : Word) (i : Addr) := P.comb (b.s.decode w i)

def W (w : Word) (p : Params) := ∑ i ∈ b.s.keys, b.move p i (b.src w i)

def Q (w : Word) (p : Params) := B (b.W w p) (b.W w p)

def G (w : Word) (i : Addr) (j : RayId n) (p : Params) :=
  gram b.a.S (b.move p i (P.leg j)) (b.W w p)

def test : Batch Addr := fun w x =>
  x.elim (b.Q w) (fun x => b.G w (b.s.owner x).1 (b.s.owner x).2)

def chosen := pick b.s.slots b.test

def weights (w : Word) : Weights := ⟨b.s.keys, fun i => B b.a.S (b.src w i)⟩

lemma move_zero (i x) : b.move 0 i x = x := by simp [move, angle, Axis.R_zero]

lemma W_zero (w) : b.W w 0 = P.comb (∑ i ∈ b.s.keys, b.s.decode w i) := by
  simp only [W, move_zero]
  exact (map_sum (combine P) ..).symm

lemma sum_left (S : Finset Addr) (x : Addr → X 4) (y : X 4) :
    B (∑ i ∈ S, x i) y = ∑ i ∈ S, B (x i) y := by
  simp only [Mat.bil_eq_dot, sum_dotProduct]

lemma sum_right (S : Finset Addr) (x : X 4) (y : Addr → X 4) :
    B x (∑ i ∈ S, y i) = ∑ i ∈ S, B x (y i) := by
  rw [mink_comm, sum_left]
  exact sum_congr rfl fun _ _ => mink_comm ..

lemma weights_sum (w U) :
    ∑ i ∈ U, (b.weights w).p i = B b.a.S (P.comb (∑ i ∈ U, b.s.decode w i)) := by
  have e : P.comb (∑ i ∈ U, b.s.decode w i) = ∑ i ∈ U, b.src w i :=
    map_sum (combine P) ..
  rw [e, sum_right]; rfl

/-! ### Leading coefficients

Along direction y, pairing two moved vectors (rows i,k)
gives leading coefficient proportional to `(y i − y k)²` times
the two S-components. To sum in k at fixed i we'll use
a moment polynomial (`spill`). For W paired with W we end up
with the same score (signed-weight variance, up to sign)
as in Grid.
-/

lemma moment2 (w : Weights) (y : Params) (f : ℝ → ℝ) (a b c : ℝ)
    (h : ∀ t, f t = a - b * t + c * t ^ 2) :
    ∑ i ∈ w.s, w.p i * f (y i) =
      a * w.total - b * w.mean y + c * w.mean (y * y) := by
  change _ = a * (∑ _ ∈ _, _) - b * (∑ _ ∈ _, _) + c * (∑ _ ∈ _, _)
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h, Pi.mul_apply]
  price only

def spill (w : Weights) (y : Params) (u : ℝ) :=
  u ^ 2 * w.total - 2 * u * w.mean y + w.mean (y * y)

lemma spill_eq (w : Weights) (y : Params) (u : ℝ) :
    spill w y u = ∑ i ∈ w.s, w.p i * (u - y i) ^ 2 := by
  rw [moment2 w y (fun t => (u - t) ^ 2) (u ^ 2) (2 * u) 1 (fun _ => by price only), one_mul]
  rfl

lemma spill_sum (w : Weights) (y : Params) :
    ∑ i ∈ w.s, w.p i * spill w y (y i) = -2 * w.score y := by
  rw [moment2 w y _ (w.mean (y * y)) (2 * w.mean y) w.total
    (fun _ => by unfold spill; price only)]
  unfold Weights.score
  ring

variable (hp : P.Ok)
include hp

lemma fixed (p i x) : B b.a.S (b.move p i x) = B b.a.S x :=
  (good hp b.h).fix_pair ..

lemma fixed_W (w p) : B b.a.S (b.W w p) = (b.weights w).total := by
  simp_rw [W, sum_right, b.fixed hp]; rfl

lemma leading_move (i k A D y) :
    Leading (fun p => B (b.move p i A) (b.move p k D)) y
      (-(b.r ^ 2 / 2) * B b.a.S A * (B b.a.S D * (y i - y k) ^ 2)) := by
  have g : b.a.Good := good hp b.h
  intro x t
  simp only [move, g.diff_pair]
  simp only [Axis.R_eq, Mat.bil_add_left, Mat.bil_smul_left, smul_eq_mul,
    angle, Pi.add_apply, Pi.smul_apply]
  price only

lemma leading_W (w i A y) :
    Leading (fun p => B (b.move p i A) (b.W w p)) y
      (-(b.r ^ 2 / 2) * B b.a.S A * spill (b.weights w) y (y i)) := by
  simp_rw [W, sum_right]
  refine leading_sum (fun _ => b.leading_move hp _ _ _ _ _) ?_
  rw [spill_eq, mul_sum]; rfl

lemma leading_Q (w y) :
    Leading (b.Q w) y (b.r ^ 2 * (b.weights w).score y) := by
  change Leading (fun p => B (∑ i ∈ b.s.keys, b.move p i (b.src w i)) (b.W w p)) _ _
  simp_rw [sum_left]
  refine leading_sum (fun _ => b.leading_W hp _ _ _ _) ?_
  simp_rw [mul_assoc, ← mul_sum]
  change _ = _ * ∑ i ∈ (b.weights w).s, (b.weights w).p i * spill _ y (y i)
  rw [spill_sum]
  price only

lemma leading_G (w i j y) :
    Leading (b.G w i j) y (b.r ^ 2 * (B b.a.S (P.leg j) *
      ((b.weights w).mean y - (b.weights w).total * y i) ^ 2)) := by
  -- G is a linear combination of Q and a pairing with W. Leading
  -- coefficient thus involves score + total * spill(y i), a square.
  intro x t
  simp only [G, gram, b.fixed hp, b.fixed_W hp, ← Q.eq_def,
    b.leading_W hp _ _ _ y x t, b.leading_Q hp _ y x t, spill, Weights.score]
  ring

lemma quad (w t) : Quad (b.test w t) := by
  have cm (i A) : Continuous fun p => b.move p i A := by
    simp only [move, Axis.R_eq, angle]
    fun_prop
  have cw : Continuous (b.W w) :=
    continuous_finsetSum _ fun _ _ => cm _ _
  cases t
  · exact ⟨continuous_mink cw cw, fun y => ⟨_, b.leading_Q hp w y⟩⟩
  · change Quad (b.G w _ _)
    refine ⟨?_, fun y => ⟨_, b.leading_G hp w _ _ y⟩⟩
    unfold G gram
    fun_prop

end Bench

/-! ## Quiet ⇒ exact identities for bit tests

At fixed word length, all constants and the relevant leading
coefficients (after factoring out r²) range over a fixed finite palette:
values given by the box element(s) in the quantifiers below. `Palette`
labels each candidate value `z` as `Muted` for the test function:
if obtained as a constant term or (normalized) leading coefficient then
it must be zero. We use one palette for both (square and Gram) kinds
of test; each deduction uses only the corresponding fields.
-/

variable {K : Scale} {m : ℕ}

@[mk_iff]
structure Palette (P : Collision n) (m : ℕ) (f : Params → ℝ) (r : ℝ) : Prop where
  sq : ∀ c ∈ box n m, Muted f r (B (P.comb c) (P.comb c))
  score (h : RayId n) : ∀ u ∈ box n m, ∀ c ∈ box n m, Muted f r
    (B (P.leg h) (P.comb u) * (B (P.leg h) (P.comb u) - B (P.leg h) (P.comb c)))
  gram (h j : RayId n) : ∀ c ∈ box n m, Muted f r (gram (P.leg h) (P.leg j) (P.comb c))
  lead (h j : RayId n) : ∀ u ∈ box n m,
    Muted f r (B (P.leg h) (P.leg j) * B (P.leg h) (P.comb u) ^ 2)

lemma palette (P : Collision n) (m : ℕ) {f : ℋ (Params → ℝ)} {r : ℋ ℝ}
    (h : Quiet K f) (hr : K.Lo 0 r) : Ev (Palette P m f r) := by
  simp only [palette_iff, Ev.and_iff, Ev.forall_mem_finite (finite_box n m), Ev.forall_finite,
    h.muted hr, implies_true, and_self]

lemma Bench.not_mixed {b : Bench P} (hp : P.Generic) (f : b.s.Shared b.h)
    (hw : w.support ⊆ b.s.slots) (hm : mass w ≤ m)
    (h : Palette P m (b.Q w) b.r) :
    ¬ b.s.recipe.Mixed w := by
  intro mix
  -- Base test: the aggregate code has null momentum.
  have z := (h.sq _ (b.s.inbox hm b.s.keys)).1 (by rw [Q, W_zero])
  -- Scores vanish at all bits: leading tests.
  have vanish (U) (hu : U ⊆ b.s.keys) : (b.weights w).score (bit U) = 0 := by
    have muted : Muted (b.Q w) b.r ((b.weights w).score (bit U)) := by
      rw [Weights.score_bit _ hu, Weights.total, weights_sum, weights_sum]
      exact h.score _ _ (b.s.inbox hm U) _ (b.s.inbox hm _)
    exact muted.2 _ (bit_mem U) (b.leading_Q hp.toOk w _)
  -- Concentrate weights in one row; collapse projected word.
  obtain ⟨_, _, hx, _, _⟩ := mix.two
  obtain ⟨i, hi, _, hz⟩ := (b.weights w).delta ⟨_, (owner_spec (hw hx)).1⟩ vanish
  obtain ⟨a, t, e⟩ := proj_null hp hi z
  exact mix a t ((collapse hp f hw hi hz).trans e)

lemma Bench.in_pair {P : Collision 3} {b : Bench P} (hp : P.Generic) (f : b.s.Shared b.h)
    (hi : i ∈ b.s.keys) {j} (ne : j ≠ b.h)
    (hw : w.support ⊆ b.s.slots) (hm : mass w ≤ m)
    (h : Palette P m (b.G w i j) b.r) :
    b.s.recipe.InPair (b.s.port i j) (b.s.port i b.h) w := by
  have z := (h.gram b.h j _ (b.s.inbox hm b.s.keys)).1 (by rw [G, move_zero, W_zero]; rfl)
  -- Other rows have zero weight: leading tests.
  have hz k (hk : k ∈ b.s.keys) (ki : k ≠ i) : B b.a.S (b.src w k) = 0 := by
    have lead := b.leading_G hp.toOk w i j (bit {k})
    rw [Weights.mean_bit _ (singleton_subset_iff.mpr hk), sum_singleton,
      show bit {k} i = 0 by simp [bit, ki.symm], mul_zero, sub_zero] at lead
    have mem : b.s.decode w k ∈ box 3 m := by simpa using b.s.inbox hm {k}
    have e := (h.lead b.h j _ mem).2 _ (bit_mem _) lead
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (hp.toOk.leg_pair ne.symm))
  obtain ⟨u, v, e⟩ := proj_gram hp.toOk hi ne z
  exact ⟨u, v, (collapse hp f hw hi hz).trans e⟩

/-! ## Connecting to actual labels

Subtracting arbitrary multiples of the two marked legs leaves
Gram unchanged; so in the pair case a test lower bound really does
control distance to the span, provided the legs themselves are bounded.

We call the quadratic sampler and palette lemma once, in `Trial.lo`;
this gives both gaps for labels realizing the sampled rotations
from generic input with a sufficiently generous parameter radius.
Producing such labels is postponed to the next section.
-/

lemma as_leg (P : Collision n) (j) (u : ℝ) :
    ∃ t : ℝ, u • (P.atLeg j).cov = t • P.leg j := by
  rcases sgn_cases j with e | e
  · exact ⟨u, by simp [Collision.leg, e]⟩
  · exact ⟨-u, by simp [Collision.leg, e]⟩

lemma gram_subtract (hp : P.Ok) (h j : RayId n) (u v : ℝ) (W : X 4) :
    gram (P.leg h) (P.leg j) (W - u • (P.atLeg j).cov - v • (P.atLeg h).cov) =
      gram (P.leg h) (P.leg j) W := by
  obtain ⟨s, hs⟩ := as_leg P j u
  obtain ⟨t, ht⟩ := as_leg P h v
  rw [hs, ht, sub_eq_neg_add, sub_eq_neg_add, ← neg_smul, ← neg_smul,
      gram_left (hp.leg_null _), gram_right (hp.leg_null _)]

lemma lo_gram {S A W : ℋ (X 4)} (s : K.Bd 0 S) (a : K.Bd 0 A)
    (g : K.Lo 0 (gram S A W)) : K.Lo 0 W := by
  by_contra m
  obtain ⟨d, hd, hw⟩ := Scale.not_lo_iff.mp m
  have : K.Bd (2 * d) (gram S A W) := by unfold gram; est; price
  dominance

structure Near (P Q : Collision n) : Prop where
  ok : Q.Ok
  freq j : (Q.atLeg j).freq ∈ Set.Icc ((P.atLeg j).freq / 2) (2 * (P.atLeg j).freq)

namespace Bench

abbrev row (b : Bench P) L i := b.s.collision L i

/-- Labels realize sampled rotation angles; with frequency control. -/
structure Lab (b : Bench P) (L : Addr → Label) : Prop where
  shared : b.s.Shared b.h
  near i : i ∈ b.s.keys → Near P (b.row L i)
  rotate i : i ∈ b.s.keys → ∀ j, (b.row L i).leg j = b.move b.chosen i (P.leg j)

variable {b : Bench P} {L : Addr → Label}

lemma Lab.momentum (lab : b.Lab L) (hw : w.support ⊆ b.s.slots) :
    momentum L w = b.W w b.chosen := by
  rw [momentum_decode hw, W]
  refine sum_congr rfl fun i hi => ?_
  rw [Collision.comb, src, Collision.comb, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_zsmul, ← lab.rotate i hi]

lemma Lab.hub (lab : b.Lab L) (hp : P.Ok) (hi : i ∈ b.s.keys) :
    (b.row L i).leg b.h = b.a.S :=
  (lab.rotate i hi _).trans ((good hp _).fix _)

end Bench

lemma slots_ok {L : Addr → Label} (ok : ∀ i ∈ s.keys, (s.collision L i).Ok) :
    ∀ x ∈ s.slots, (L x).Ok := by
  intro x hx
  obtain ⟨i, hi, j, rfl⟩ := s.mem_union_iff.mp hx
  rw [← s.collision_atLeg L]
  exact (ok i hi).atLeg _

/-- We'll apply this both to perturbed copies and to a singleton
(one rotation with angle zero). Row count has subpower growth,
perturbation radius isn't power-small. -/
structure Trial (K : Scale) (b : ℋ (Bench P)) (L : ℋ (Addr → Label)) : Prop where
  hp : P.Generic
  lab : Ev (b.Lab L)
  card : K.Bd 0 (Nat.cast (R := ℝ) b.s.keys.card)
  rad : K.Lo 0 b.r

namespace Trial

variable {b : ℋ (Bench P)} {L : ℋ (Addr → Label)}
variable (tr : Trial K b L)
include tr

lemma slots : K.Bd 0 (Nat.cast (R := ℝ) b.s.slots.card) := by
  have le : Ev (|(b.s.slots.card : ℝ)| ≤ b.s.keys.card * (n + 1 : ℝ)) := by
    evt []
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast b.s.card_union_bound
  dominance only [le, tr.card]

lemma reg {i : ℋ Addr} {j : ℋ (RayId n)} (hi : Ev (i ∈ b.s.keys)) :
    Label.Reg K ((b.row L i).atLeg j) := by
  have near : Ev (Near P (b.row L i)) := by
    evt [hi, tr.lab] with hi lab
    exact lab.near i hi
  constructor
  · evt [near]; exact near.ok.atLeg _
  · obtain ⟨k, hk⟩ := Ev.exists_const j
    have le : Ev ((P.atLeg k).freq / 2 ≤ ((b.row L i).atLeg j).freq ∧
        ((b.row L i).atLeg j).freq ≤ 2 * (P.atLeg k).freq) := by
      evt [near, hk]
      rw [hk]
      exact near.freq k
    dominance only [(tr.hp.toOk.atLeg k).freq_pos, (Ev.and_iff.mp le).1, (Ev.and_iff.mp le).2]

lemma bd {i : ℋ Addr} {j : ℋ (RayId n)} (hi : Ev (i ∈ b.s.keys)) :
    K.Bd 0 ((b.row L i).leg j) := by
  have ee : Ev (‖(b.row L i).leg j‖ = ‖((b.row L i).atLeg j).cov‖) := by
    evt []
    rcases sgn_cases j with e | e <;> simp [Collision.leg, e]
  dominance only [ee, (tr.reg (j := j) hi).cov]

lemma lo {w : ℋ Word} {x : ℋ (Option Addr)} (hx : Ev (∀ i ∈ x, i ∈ b.s.slots))
    (hw : Ev (w.support ⊆ b.s.slots ∧ mass w ≤ m))
    (hit : Ev (¬ Palette P m (b.test w x) b.r)) :
    K.Lo 0 (b.test w x b.chosen) := by
  by_contra bad
  apply Ev.not_iff.mp hit
  exact palette _ _ (small tr.slots (Ev.all (b.quad tr.hp.toOk)) _ _ hw hx bad) tr.rad

lemma nullGap : NullGap K b.s.recipe b.s.slots L := by
  intro m w hw
  have g : K.Lo 0 (b.test w none b.chosen) := by
    apply tr.lo (m := m)
    · evt []; simp
    · evt [hw]; exact ⟨hw.1, hw.2.2⟩
    · evt [hw, tr.lab] with hw lab
      intro h
      exact Bench.not_mixed tr.hp lab.shared hw.1 hw.2.2 h hw.2.1
  apply g.congr
  evt [tr.lab, hw] with lab hw
  rw [nullTest, lab.momentum hw.1]; rfl

lemma clear : Clear K b.s.recipe b.s.ins b.s.outs L := by
  have ok : Ev (∀ i ∈ b.s.keys, (b.row L i).Ok) := by
    evt [tr.lab] with lab
    exact fun i hi => (lab.near i hi).ok
  refine clear_of_gap (Ev.all b.s.uniform) (Ev.all (b.s.wf tr.hp.arity))
    (ok.mono fun h => slots_ok h) ?_ (ok.mono fun h => b.s.resonant h) tr.nullGap
  intro x hx
  obtain ⟨hi, e⟩ := Ev.and_iff.mp (hx.mono fun hx => owner_spec hx)
  apply (tr.reg (j := (b.s.owner x).2) hi).freq.congr
  evt [e]
  rw [Bench.row, b.s.collision_atLeg, e]

end Trial

lemma Trial.pair {P : Collision 3} {b : ℋ (Bench P)} {L : ℋ (Addr → Label)}
    (tr : Trial K b L) (hub : Ev (b.h = none)) {a z : ℋ Addr}
    (ha : Ev (a ∈ b.s.ins)) (hz : Ev (z ∈ b.s.outs)) :
    PairGap K b.s.recipe b.s.slots L a z := by
  let i : ℋ Addr := (b.s.owner a).1
  let j : ℋ (RayId 3) := (b.s.owner a).2
  have mem : Ev (a ∈ b.s.slots) := ha.mono fun h => mem_union_left _ h
  have hi : Ev (i ∈ b.s.keys) := mem.mono fun h => (owner_spec h).1
  have ea : Ev (b.s.port i j = a) := mem.mono fun h => (owner_spec h).2
  have ez : Ev (b.s.port i b.h = z) := by
    evt [tr.lab, hub, hi, hz] with lab hub hi hz
    obtain ⟨k, hk, e⟩ := b.s.mem_outs.mp hz
    rw [lab.shared _ hi _ hk, hub]; exact e
  intro m w hw u v
  have lo : K.Lo 0 (b.test w (some a) b.chosen) := by
    apply tr.lo (m := m)
    · evt [mem]; simpa using mem
    · evt [hw]; exact ⟨hw.1, hw.2.2⟩
    · evt [tr.lab, hi, ea, ez, ha, hz, hw] with lab hi ea ez ha hz hw
      have ne : j ≠ b.h := by
        rw [← ea] at ha
        rw [← ez] at hz
        exact fun e => disjoint_left.mp b.s.disjoint (e ▸ ha) hz
      intro h
      apply hw.2.1
      rw [← ea, ← ez]
      exact Bench.in_pair tr.hp lab.shared hi ne hw.1 hw.2.2 h
  apply lo_gram (tr.bd (j := b.h) hi) (tr.bd (j := j) hi)
  apply lo.congr
  evt [tr.lab, hi, ea, ez, hw] with lab hi ea ez hw
  change b.G w i j b.chosen = _
  rw [← ea, ← ez, ← b.s.collision_atLeg L, ← b.s.collision_atLeg L,
    gram_subtract (lab.near i hi).ok, lab.hub tr.hp.toOk hi, lab.rotate i hi,
    lab.momentum hw.1, Bench.G]

/-! ## Singleton and copies -/

lemma near_self (hp : P.Ok) : Near P P := by
  refine ⟨hp, fun j => ?_⟩
  rw [Set.mem_Icc]
  price [(hp.atLeg j).freq_pos]

lemma one_lab {b : Bench P} (hp : P.Ok) {L}
    (he : b.s.keys = {b.anchor}) (eq : b.row L b.anchor = P) : b.Lab L where
  shared := by simp [Shared, he]
  near := by simpa [he, eq] using near_self hp
  rotate := by simp [he, eq, Bench.move, Bench.angle, Axis.R_zero]

lemma single_result {s : ℋ (StarGate 3)} {P : Collision 3} (hp : P.Generic)
    {L : ℋ (Addr → Label)}
    (one : Ev (∃ i, s.keys = {i} ∧ s.collision L i = P)) :
    Clear K s.recipe s.ins s.outs L ∧
      ∀ a b : ℋ Addr, Ev (a ∈ s.ins) → Ev (b ∈ s.outs) →
      PairGap K s.recipe (s.ins ∪ s.outs) L a b := by
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp one
  let b : ℋ (Bench P) := ⟨s, none, 1, i⟩
  suffices tr : Trial K b L from ⟨tr.clear, fun _ _ => tr.pair (Ev.all rfl)⟩
  refine ⟨hp, hi.mono (fun h => one_lab hp.toOk h.1 h.2), ?_, (K.const_mag one_ne_zero).lo⟩
  apply (K.const_bd (1 : ℝ)).congr
  evt [hi]
  simp [b, hi.1]

/-! ### Producing the copies

Extend nearby rotations of legs to perturbations of collisions
(via collision `adjust`). Control distance and frequencies; then
paint slot labels (`paint`) by assembling these perturbations.

By differentiability of adjustment, to reach tolerance t we can
permit angles up to a constant times `min t 1`; use this as radius.
Though we need the construction only for a regular base collision,
we have promised the distance and anchor guarantees even on bad input.
So we fall back to constant labels by column (`draw`).

The perturbed collision is defined from the rotated legs; that
the lifted labels indeed realize those legs follows from local
adjustment applied to balanced null input legs.
-/

def turn (P : Collision n) (h : RayId n) (t : ℝ) (j) := (axis P h).R t (P.leg j)

def spin (P : Collision n) (h : RayId n) (t : ℝ) := P.adjust (turn P h t)

lemma turn_zero : turn P h 0 = P.leg := funext fun _ => Axis.R_zero ..

lemma spin_zero (hp : P.Ok) : spin P h 0 = P := by rw [spin, turn_zero, hp.adjust_leg]

lemma spin_fix (hp : P.Ok) (t : ℝ) :
    (spin P h t).atLeg h = P.atLeg h := by
  trans (P.adjust P.leg).atLeg h
  · rw [spin, Collision.adjust, Collision.adjust, Collision.atLeg_ofLegs, Collision.atLeg_ofLegs]
    rw [show turn P h t h = P.leg h from (good hp h).fix t]
  rw [hp.adjust_leg]

def Suitable (P : Collision n) (h : RayId n) (d : ℝ) :=
  0 < d ∧ ∀ tol t, |t| ≤ rad d tol →
    Near P (spin P h t) ∧ (spin P h t).leg = turn P h t ∧ dist (spin P h t) P ≤ max 0 tol

def smallD (P : Collision n) (h : RayId n) := Classical.epsilon (Suitable P h)

open Filter in
lemma suitable (hp : P.Ok) (h : RayId n) : Suitable P h (smallD P h) := by
  have dt : DifferentiableAt ℝ (turn P h) 0 := by
    apply differentiableAt_pi.mpr
    intro j
    simp only [turn, Axis.R_eq]
    fun_prop
  have ct : Tendsto (turn P h) (𝓝 0) (𝓝 P.leg) := by
    simpa [turn_zero] using dt.continuousAt.tendsto
  have ds : DifferentiableAt ℝ (spin P h) 0 :=
    DifferentiableAt.comp (g := P.adjust) _ (by rw [turn_zero]; exact hp.adjust_diff) dt
  have freq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, ((spin P h t).atLeg j).freq ∈
      Set.Icc ((P.atLeg j).freq / 2) (2 * (P.atLeg j).freq) := by
    apply eventually_all.mpr
    intro j
    apply ((Label.continuous_freq.comp (Collision.continuous_atLeg j)).continuousAt.comp
      ds.continuousAt).tendsto.eventually
    simp only [Function.comp_apply, spin_zero hp]
    exact Icc_mem_nhds (by price [(hp.atLeg j).freq_pos]) (by price [(hp.atLeg j).freq_pos])
  obtain ⟨d, pos, key⟩ := perturb ds (freq.and (ct.eventually hp.adjust_ok))
  apply Classical.epsilon_spec
  refine ⟨d, pos, ?_⟩
  intro tol t ht
  obtain ⟨⟨freq, ok⟩, dist⟩ := key tol t (by simpa using ht)
  rw [spin_zero hp] at dist
  have sum : ∑ j, turn P h t j = 0 := by
    unfold turn
    rw [← map_sum, hp.sum_leg, map_zero]
  obtain ⟨yes, eq⟩ := ok (fun j => ((good hp h).pair ..).trans (hp.leg_null j)) sum
  exact ⟨⟨yes, freq⟩, eq, dist⟩

def hub (s : StarGate n) : RayId n := s.share.getD none

section
variable (s P) (x : Addr) (t : ℝ)

def setup : Bench P := ⟨s, s.hub, rad (smallD P s.hub) t, x⟩

open Classical in
def draw (i : Addr) :=
  let b := s.setup P x t
  if P.Ok then spin P s.hub (b.angle b.chosen i) else P

def paint := s.assemble fun i => (s.draw P x t i).atLeg

lemma row_paint (hi : i ∈ s.keys) :
    s.collision (s.paint P x t) i = s.draw P x t i := by
  apply Collision.ext_leg
  intro j
  rw [collision_atLeg, paint]
  apply s.assemble_spec _ hi
  intro h e i _ k _
  have he : h = s.hub := by simp [hub, e]
  subst h
  by_cases hp : P.Ok
  · simp [draw, hp, spin_fix hp]
  · simp [draw, hp]

variable {s P}

lemma paint_good (hp : P.Ok) (hi : i ∈ s.keys) :
    let b := s.setup P x t
    let q := s.collision (s.paint P x t) i
    Near P q ∧ q.leg = (fun j => b.move b.chosen i (P.leg j)) ∧ dist q P ≤ max 0 t := by
  intro b
  obtain ⟨p, k⟩ := suitable hp s.hub
  have r : 0 ≤ b.r := (rad_bounds p t).1
  have m : b.chosen ∈ cube := pick_mem ..
  have bd u : 0 ≤ b.chosen u ∧ b.chosen u ≤ 1 := ⟨m.1 u, m.2 u⟩
  rw [s.row_paint P x t hi]
  simp only [draw, ite_eq_left hp]
  apply k
  change |b.r * (b.chosen i - b.chosen b.anchor)| ≤ b.r
  price only [r, bd i, bd b.anchor]

lemma lab_paint (hp : P.Ok) (hs : s.share ≠ none) :
    (s.setup P x t).Lab (s.paint P x t) where
  shared i _ k _ := by
    obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.mp hs
    exact s.port_eq.mpr ⟨rfl, Or.inr (by simp [setup, hub, e])⟩
  near _ hi := (paint_good x t hp hi).1
  rotate _ hi := congrFun (paint_good x t hp hi).2.1

end

lemma trial {s : ℋ (StarGate n)} (hp : P.Generic) (x : ℋ Addr) {t : ℋ ℝ}
    (ht : Ev (0 < t)) (hl : K.Lo 0 t)
    (card : K.Bd 0 (Nat.cast (R := ℝ) s.keys.card)) (hs : Ev (s.share ≠ none)) :
    Trial K (s.setup P x t) (s.paint P x t) where
  hp := hp
  lab := hs.mono fun h => lab_paint x t hp.toOk h
  card := card
  rad := by
    obtain ⟨h, e⟩ := Ev.exists_const s.hub
    apply (rad_mag (suitable hp.toOk h).1 ht hl).lo.congr
    evt [e]
    rw [← e]
    rfl

lemma paint_spec : CopiesSpec (@paint) where
  dist_copies s P x _ ht i hi := by
    by_cases hp : P.Ok
    · exact (paint_good x _ hp hi).2.2.trans (max_le ht le_rfl)
    · rw [s.row_paint P x _ hi]
      simp [draw, hp, ht]
  copies_anchor s P _ i hi := by
    rw [s.row_paint P i _ hi]
    by_cases hp : P.Ok
    · simp [draw, hp, Bench.angle, setup, spin_zero hp]
    · simp [draw, hp]
  clear_copies hp x _ ht hl c sh := (trial hp x ht hl c sh).clear
  pairGap_copies hp x _ ht hl c sh _ _ ha hz :=
    (trial hp x ht hl c (by evt [sh]; simp [sh])).pair (by evt [sh]; simp [setup, hub, sh]) ha hz

theorem copies_result : CopiesSpec (@copies) :=
  copies_of_exists ⟨_, paint_spec⟩

/-! ## Detector: disjoint rows

The same genericity lemma as for one row handles this.
-/

namespace Detector

lemma clear_of_exact {L : Addr → Label} (hn : n = 3 ∨ n = 4)
    (ok : ∀ i ∈ s.keys, (s.collision L i).Ok)
    (g : ∀ w : Word, w.support ⊆ s.ins ∪ s.outs → s.recipe.Mixed w → nullTest L w ≠ 0)
    (K : Scale) :
    Clear K s.recipe s.ins s.outs L := by
  have val := slots_ok ok
  apply clear_of_gap (Ev.all s.uniform) (Ev.all (s.wf hn)) (Ev.all val) _ (Ev.all (s.resonant ok))
  · intro m w hw
    have mem : Ev (w ∈ words (s.ins ∪ s.outs) m) := by
      evt [hw]
      exact mem_words hw.1 hw.2.2
    obtain ⟨u, _, e⟩ := Ev.exists_mem_const (Finset.finite_toSet _) mem
    have z : nullTest L u ≠ 0 := by
      apply Ev.const_iff.mp
      evt [e, hw]
      rw [← e]
      exact g w hw.1 hw.2.1
    exact (K.const_mag z).lo.congr (by evt [e]; rw [e])
  · intro x hx
    obtain ⟨y, hy, e⟩ := Ev.exists_mem_const (Finset.finite_toSet _) hx
    exact (K.const_mag (val _ hy).freq_pos.ne').congr (by evt [e]; rw [e])

lemma disjoint [Nonempty ↥s.keys] (sh : s.share = none) (F : ↥s.keys → Density.Space n)
    (sep : ∀ k l, k ≠ l → ∀ i j, ((F k).val.atLeg i).dir ≠ ((F l).val.atLeg j).dir)
    {ε} (hε : 0 < ε) :
    ∃ L, (∀ i : ↥s.keys, dist (s.collision L i) (F i).val < ε) ∧
      ∀ K : Scale, Clear K s.recipe s.ins s.outs L := by
  obtain ⟨Q, g, d⟩ := Density.family F sep hε
  let labels i := if hi : i ∈ s.keys then (Q ⟨i, hi⟩).val.atLeg else 0
  let L := s.assemble labels
  have row i (hi : i ∈ s.keys) : s.collision L i = (Q ⟨i, hi⟩).val := by
    apply Collision.ext_leg
    intro j
    unfold L
    rw [collision_atLeg, s.assemble_spec (F := labels) (by simp [sh]) hi]
    simp [labels, hi]
  have ok i (hi : i ∈ s.keys) : (s.collision L i).Ok := by
    rw [row i hi]
    exact (Q _).property
  have hn : n = 3 ∨ n = 4 := (ok _ (Classical.arbitrary ↥s.keys).property).arity
  refine ⟨L, ?_, clear_of_exact hn ok ?_⟩
  · intro i
    rw [row _ i.property]
    exact d i
  -- Decode a putative null resonance. Genericity forces one exceptional
  -- leg; projecting then contradicts that w is mixed.
  intro w hw mix hz
  let c (k : ↥s.keys) := s.decode w k
  have e : momentum L w = Density.M Q c := by
    rw [momentum_decode hw, ← sum_attach, Density.M]
    refine sum_congr rfl fun k _ => ?_
    rw [row _ k.property]
  rw [nullTest, e] at hz
  obtain ⟨⟨i, j⟩, one⟩ := g.sq c hz
  obtain ⟨a, ha⟩ := one i
  apply mix (s.port i j) ((c i j - a) * sgn j)
  conv_lhs => rw [← decode_eq hw, Recipe.proj_sum]
  rw [sum_eq_single_of_mem _ i.property]
  · exact proj_off hn i.property (c := c i) (fun l ne => ha l (by simp [ne]))
  · intro k hk ne
    obtain ⟨b, hb⟩ := one ⟨k, hk⟩
    have : s.decode w k = fun _ => b :=
      funext fun l => hb l (fun t => ne (congrArg (fun u => u.1.val) t))
    rw [this, proj_const hn hk]

lemma result {P Q : Collision 3} (hp : P.Ok) (hq : Q.Ok)
    (sep : ∀ i j, (P.atLeg i).dir ≠ (Q.atLeg j).dir)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Addr → Label, dist (pair.collision L [0]) P < ε ∧
      dist (pair.collision L [1]) Q < ε ∧
      ∀ K : Scale, Clear K pair.recipe pair.ins pair.outs L := by
  let a : ↥pair.keys := ⟨[0], by simp [pair]⟩
  let b : ↥pair.keys := ⟨[1], by simp [pair]⟩
  have : Nonempty ↥pair.keys := ⟨a⟩
  let F (k : ↥pair.keys) : Density.Space 3 := if k.val = [0] then ⟨P, hp⟩ else ⟨Q, hq⟩
  have s (k l : ↥pair.keys) (ne : k ≠ l) (i j) :
      ((F k).val.atLeg i).dir ≠ ((F l).val.atLeg j).dir := by
    rcases k with ⟨k, hk⟩
    rcases l with ⟨l, hl⟩
    simp only [pair, mem_insert, mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · contradiction
    · exact sep i j
    · exact (sep j i).symm
    · contradiction
  obtain ⟨L, d, h⟩ := disjoint (s := pair) rfl F s hε
  exact ⟨L, d a, d b, h⟩

end Detector

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.StarGate
