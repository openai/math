module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Flights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.RGeometryGlideCounterPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PairLift

/-!
# Glider flights: estimate bookkeeping

Ordinary bounds (as distinct from price powers). As with the stability
estimates in Geod we keep track of both magnitude and variation.
Here it helps that the sparse-scale gaps are so big. We allow ourselves
a rapidly growing meter: the argument to the meter can count operation depth
rather than degree.

* `Meter.O ε n x`: size ≤ meter(n) times ε. `OK` takes ε = 1.
  `Box` is for two-sided bounds on positive scalars.
* `Both` packages a pair of quantities bounded by meter(n), with difference
  satisfying `O`. `Jet` propagates that to values with first derivatives.
  `Slope` allows unbounded values with controlled difference, with derivative
  estimates in every direction.
* `Depth` turns higher derivative bounds into such paired bounds, using the
  lifted MVT in zoom calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

variable [Zoom]

structure Meter where
  read : ℕ → K
  big (n : ℕ) : 100 ≤ read n
  jump (n : ℕ) : read n * read n ≤ read (n+1)

namespace Meter
open scoped KArith

instance : CoeFun Meter (fun _ => ℕ → K) := ⟨Meter.read⟩

variable (M : Meter) {n m : ℕ}

lemma pos (n : ℕ) : 0 < M n := by karith [M.big n]
lemma large (n : ℕ) : 1 ≤ M n := by karith [M.big n]
lemma next (n : ℕ) : M n + M n ≤ M (n+1) := by
  karith [M.jump n, M.pos n, M.big n * M.pos n]

lemma mono : Monotone M :=
  monotone_nat_of_le_succ fun n => by karith [M.next n, M.pos n]

lemma add (n m : ℕ) : M n + M m ≤ M (max n m + 1) :=
  (add_le_add (M.mono (le_max_left ..)) (M.mono (le_max_right ..))).trans (M.next _)

lemma mul (n m : ℕ) : M n * M m ≤ M (max n m + 1) :=
  (mul_le_mul (M.mono (le_max_left n m)) (M.mono (le_max_right ..))
    (M.pos _).le (M.pos _).le).trans (M.jump _)

lemma scale {ε : K} (n : ℕ) (he : 0 ≤ ε) : ε ≤ M n * ε :=
  le_mul_of_one_le_left he (M.large n)

/-! ## Operations and magnitude -/

variable [GenericTheory]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

def O (ε : K) (n : ℕ) (x : X) := size x ≤ M n * ε

abbrev OK (n : ℕ) (x : X) := M.O 1 n x

/-- Between the reciprocal and the current meter bound. -/
def Box (n : ℕ) (a : K) := Between (M n) a

variable {x y x' y' : X} {a b ε δ : K}

variable {M}
namespace O

theorem bd (h : M.O ε n x) : size x ≤ M n * ε := h
theorem abs (h : M.O ε n a) : |a| ≤ M n * ε := (size_k _).symm.trans_le h

theorem sz (h : M.OK n x) : size x ≤ M n :=
  h.bd.trans_eq (mul_one _)
theorem ab (h : M.OK n a) : |a| ≤ M n :=
  h.abs.trans_eq (mul_one _)

theorem nn (h : M.O ε n x) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_right ((size_nonneg _).trans h) (M.pos _)

theorem relax (h : M.O ε n x) (he : ε ≤ δ) : M.O δ n x :=
  h.bd.trans (mul_le_mul_of_nonneg_left he (M.pos _).le)

theorem weaker (h : M.O ε n x) {N : Meter} (hm : M n ≤ N m) :
    N.O ε m x :=
  h.bd.trans (mul_le_mul_of_nonneg_right hm h.nn)

theorem up (h : M.O ε n x) (hn : n ≤ m := by first | decide | omega) : M.O ε m x :=
  h.weaker (M.mono hn)

theorem pad (h : M.O ε n x) (m : ℕ) (hn : n ≤ m := by first | decide | omega) : M.O ε m x :=
  h.up hn

theorem cong (h : M.O ε n x) (e : x = y) : M.O ε n y := e ▸ h

theorem neg (h : M.O ε n x) : M.O ε n (-x) := (size_neg _).trans_le h

theorem symm (h : M.O ε n (x-y)) : M.O ε n (y-x) := (size_sub_comm ..).trans_le h

theorem add (h : M.O ε n x) (k : M.O ε m y) : M.O ε (max n m + 1) (x+y) :=
  (size_add_le ..).trans <| (add_le_add h.bd k.bd).trans <|
    (add_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right (M.add n m) h.nn)

theorem sub (h : M.O ε n x) (k : M.O ε m y) : M.O ε (max n m + 1) (x-y) :=
  by rw [sub_eq_add_neg]; exact h.add k.neg

theorem triangle (h : M.O ε n (x-y)) (k : M.O ε m (y-x')) :
    M.O ε (max n m + 1) (x-x') :=
  (h.add k).cong (sub_add_sub_cancel ..)

theorem plus_dist (h : M.O ε n x) (k : M.O ε m (y-x)) : M.O ε (max n m + 1) y :=
  (h.add k).cong (add_sub_cancel ..)

theorem smul (h : M.OK n a) (k : M.O ε m x) : M.O ε (max n m + 1) (a • x) :=
  (size_smul_bound h.sz k.bd).trans <| (mul_assoc ..).symm.trans_le <|
    mul_le_mul_of_nonneg_right (M.mul n m) k.nn

theorem mul (h : M.OK n a) (k : M.O ε m b) : M.O ε (max n m + 1) (a*b) :=
  h.smul k

theorem smulL (h : M.O ε n a) (k : M.OK m x) : M.O ε (max n m + 1) (a • x) :=
  (size_smul_bound h.bd k.sz).trans <| (mul_right_comm ..).trans_le <|
    mul_le_mul_of_nonneg_right (M.mul n m) h.nn

end O

theorem of_abs (h : |a| ≤ M n * ε) : M.O ε n a := (size_k _).trans_le h

section
variable (M)

theorem unit (h : size x ≤ ε) : M.O ε 0 x :=
  h.trans (M.scale _ ((size_nonneg x).trans h))

theorem unit_abs (h : |a| ≤ ε) : M.O ε 0 a :=
  M.unit ((size_k _).trans_le h)

theorem ok (n : ℕ) (h : size x ≤ M n) : M.OK n x := h.trans_eq (mul_one _).symm

theorem ok_abs (n : ℕ) (h : |a| ≤ M n) : M.OK n a :=
  M.ok n ((size_k _).trans_le h)

theorem small (h : size x ≤ 100) : M.OK 0 x := M.ok 0 (h.trans (M.big _))

theorem const (a : K) (h : |a| ≤ 100 := by norm_num) : M.OK 0 a :=
  M.ok_abs 0 (h.trans (M.big _))

theorem ok_meter (n : ℕ) : M.OK n (M n) :=
  M.ok_abs n (abs_of_pos (M.pos n)).le

theorem mod_zero (he : 0 ≤ ε) : M.O ε 0 (0 : X) := M.unit ((size_eq_zero.mpr rfl).trans_le he)

theorem ok_zero : M.OK 0 (0 : X) := M.mod_zero zero_le_one
theorem one : M.OK 0 (1 : K) := M.const 1

theorem box (n : ℕ) (h : Between (M n) a) : M.Box n a := h

end

theorem O.sized (h : M.O ε n x) : M.O ε n (size x) :=
  of_abs ((abs_of_nonneg (size_nonneg _)).trans_le h)

theorem O.mag (h : M.O ε n a) : M.O ε n |a| :=
  of_abs ((abs_abs _).trans_le h.abs)

theorem O.unmag (h : M.O ε n |a|) : M.O ε n a :=
  of_abs ((abs_abs _).symm.trans_le h.abs)

theorem O.capture (h : M.O ε n a) (k : size x ≤ a) : M.O ε n x :=
  k.trans ((le_abs_self a).trans h.abs)

theorem O.capAbs (h : M.O ε n a) (k : |b| ≤ a) : M.O ε n b :=
  h.capture ((size_k _).trans_le k)

theorem O.sq (h : M.OK n a) : M.OK (n+1) (a^2) := by
  rw [pow_two]; exact (h.mul h).up

namespace Box
theorem bt (h : M.Box n a) : Between (M n) a := h

theorem pos (h : M.Box n a) : 0 < a :=
  (one_div_pos.mpr (M.pos _)).trans_le h.1

theorem ok (h : M.Box n a) : M.OK n a :=
  M.ok_abs _ ((abs_of_pos h.pos).trans_le h.2)

theorem weaker (h : M.Box n a) {N : Meter} (h' : M n ≤ N m) : N.Box m a :=
  ⟨(one_div_le_one_div_of_le (M.pos _) h').trans h.1, h.2.trans h'⟩

theorem up (h : M.Box n a) (hn : n ≤ m := by first | decide | omega) : M.Box m a :=
  h.weaker (M.mono hn)

theorem pad (h : M.Box n a) (m : ℕ) (hn : n ≤ m := by first | decide | omega) : M.Box m a :=
  h.up hn

theorem cong (h : M.Box n a) (e : a = b) : M.Box n b := e ▸ h

theorem mag (h : M.Box n a) : M.Box n |a| := by rw [abs_of_pos h.pos]; exact h

theorem ne (h : M.Box n |a|) : a ≠ 0 := abs_pos.mp h.pos

theorem inv (h : M.Box n a) : M.Box n a⁻¹ := by
  refine ⟨by simpa only [one_div] using (one_div_le_one_div_of_le h.pos h.2), ?_⟩
  simpa using one_div_le_one_div_of_le (one_div_pos.mpr (M.pos n)) h.1

theorem ok_inv (h : M.Box n |a|) : M.OK n a⁻¹ := by
  apply O.unmag
  rw [abs_inv]
  exact h.inv.ok

theorem mul (h : M.Box n a) (k : M.Box m b) : M.Box (max n m + 1) (a*b) := by
  refine ⟨?_, (mul_le_mul h.2 k.2 k.pos.le (M.pos _).le).trans (M.mul _ _)⟩
  refine (one_div_le_one_div_of_le (mul_pos (M.pos _) (M.pos _)) (M.mul n m)).trans ?_
  rw [← one_div_mul_one_div]
  exact mul_le_mul h.1 k.1 (one_div_pos.mpr (M.pos _)).le h.pos.le

theorem sq (h : M.Box n a) : M.Box (n+1) (a^2) := by
  rw [pow_two]; exact (h.mul h).up

theorem div (h : M.Box n a) (k : M.Box m b) : M.Box (max n m + 1) (a/b) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem trap (h : M.Box n a) (k : M.OK m b) (e : a ≤ b) : M.Box (max n m) b :=
  ⟨(h.up (le_max_left n m)).1.trans e,
    (le_abs_self _).trans (k.up (le_max_right n m)).ab⟩
end Box

theorem O.floor (h : M.OK n a) (k : M.OK m b)
    (ha : 0 ≤ a) (e : 1 ≤ a * b) : M.Box (max n m) a :=
  ⟨(div_le_iff₀ (M.pos _)).mpr (e.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (k.up (le_max_right n m)).ab) ha)),
    (le_abs_self _).trans (h.up (le_max_left n m)).ab⟩

theorem box_const (M : Meter) (a : K) (h : 0.01 ≤ a ∧ a ≤ 100 := by norm_num) :
    M.Box 0 a :=
  ⟨(one_div_le_one_div_of_le (by norm_num) (M.big 0)).trans (by karith [h.1]),
    h.2.trans (M.big _)⟩

theorem Box.perturb (h : M.Box n a) (hd : |b-a| ≤ 1 / M (n+1)) : M.Box (n+1) b := by
  have h₁ : 1 / M (n+1) ≤ M n :=
    ((div_le_one (M.pos _)).mpr (M.large _)).trans (M.large _)
  have h₂ : 1 / M (n+1) + 1 / M (n+1) ≤ a := by
    refine le_trans ?_ h.1
    rw [← add_div, div_le_div_iff₀ (M.pos _) (M.pos _)]
    karith [M.next n]
  have ⟨hl,hu⟩ := abs_le.mp hd
  exact ⟨by karith [hl, h₂], by karith [hu, h₁, h.2, M.next n]⟩

/-! ## Arrays -/

variable {ι : Type} [Fintype ι] [Nonempty ι] {i : ι}

theorem size_pi {f : ι → X} : size f ≤ a ↔ ∀ i, size (f i) ≤ a := by
  simp only [size_le_iff]
  exact ⟨fun h i => ⟨h.1, fun j => h.2 ⟨i,j⟩⟩, fun h =>
    ⟨(h (Classical.ofNonempty)).1, fun i => (h i.1).2 i.2⟩⟩

namespace O

theorem pi {f : ι → X} (h : ∀ i, M.O ε n (f i)) : M.O ε n f :=
  size_pi.mpr h
theorem eval {f : ι → X} (h : M.O ε n f) (i : ι) : M.O ε n (f i) :=
  size_pi.mp h i

variable {A : Matrix ι ι K}

theorem matrix (h : ∀ i j, M.O ε n (A i j)) : M.O ε n A :=
  pi fun i => pi (h i)

theorem entry (h : M.O ε n A) (i j : ι) : M.O ε n (A i j) :=
  (eval (f := fun i => A i) h i).eval j

theorem pair {z : Y} (h : M.O ε n x) (k : M.O ε m z) :
    M.O ε (max n m) (x,z) :=
  size_pair_le.mpr ⟨h.up, k.up⟩

theorem fst {z : X × Y} (h : M.O ε n z) : M.O ε n z.1 :=
  (size_pair_le.mp h).1

theorem snd {z : X × Y} (h : M.O ε n z) : M.O ε n z.2 :=
  (size_pair_le.mp h).2

end O

/-! ## Paired estimates -/

structure Both (M : Meter) (ε : K) (n : ℕ) (x x' : X) : Prop where
  lft : M.OK n x
  rgt : M.OK n x'
  gap : M.O ε n (x-x')

theorem O.refl (h : M.OK n x) (he : 0 ≤ ε) : M.Both ε n x x :=
  ⟨h, h, by rw [sub_self]; exact (M.mod_zero he).up⟩

theorem O.self (h : M.OK n x) : M.Both 0 n x x := h.refl le_rfl

namespace Both

theorem nn (h : M.Both ε n x x') : 0 ≤ ε := h.gap.nn

theorem relax (h : M.Both ε n x x') (he : ε ≤ δ) : M.Both δ n x x' :=
  ⟨h.lft, h.rgt, h.gap.relax he⟩

theorem up (h : M.Both ε n x x') (hn : n ≤ m := by first | decide | omega) : M.Both ε m x x' :=
  ⟨h.lft.up hn, h.rgt.up hn, h.gap.up hn⟩

theorem pad (h : M.Both ε n x x') (m : ℕ) (hn : n ≤ m := by first | decide | omega) : M.Both ε m x x' :=
  h.up hn

theorem cong (h : M.Both ε n x x') (e : x = y) (e' : x' = y') : M.Both ε n y y' :=
  e ▸ e' ▸ h

theorem symm (h : M.Both ε n x x') : M.Both ε n x' x :=
  ⟨h.rgt, h.lft, h.gap.symm⟩

theorem of_gap (h : M.OK n x') (gap : M.O ε m (x-x')) (he : ε ≤ 1) :
    M.Both ε (max n m + 1) x x' :=
  ⟨h.plus_dist (gap.relax he), h.up, gap.up⟩

theorem fst {z z' : X × Y} (h : M.Both ε n z z') : M.Both ε n z.1 z'.1 :=
  ⟨h.lft.fst, h.rgt.fst, h.gap.fst⟩
theorem snd {z z' : X × Y} (h : M.Both ε n z z') : M.Both ε n z.2 z'.2 :=
  ⟨h.lft.snd, h.rgt.snd, h.gap.snd⟩
theorem pair {z z' : Y} (h : M.Both ε n x x') (k : M.Both ε m z z') :
    M.Both ε (max n m) (x,z) (x',z') :=
  ⟨h.lft.pair k.lft, h.rgt.pair k.rgt, h.gap.pair k.gap⟩

section

variable {f g : ι → X} {A B : Matrix ι ι K}

theorem eval (h : M.Both ε n f g) (i : ι) : M.Both ε n (f i) (g i) :=
  ⟨h.lft.eval i, h.rgt.eval i, h.gap.eval i⟩

theorem pi (h : ∀ i, M.Both ε n (f i) (g i)) : M.Both ε n f g :=
  ⟨O.pi fun i => (h i).lft, O.pi fun i => (h i).rgt, O.pi fun i => (h i).gap⟩

theorem entry (h : M.Both ε n A B) (i j : ι) : M.Both ε n (A i j) (B i j) :=
  ⟨h.lft.entry i j, h.rgt.entry i j, h.gap.entry i j⟩

theorem matrix (h : ∀ i j, M.Both ε n (A i j) (B i j)) : M.Both ε n A B :=
  pi fun i => pi (h i)

theorem transpose (h : M.Both ε n A B) : M.Both ε n Aᵀ Bᵀ :=
  matrix fun i j => h.entry j i

end

theorem neg (h : M.Both ε n x x') : M.Both ε n (-x) (-x') :=
  ⟨h.lft.neg, h.rgt.neg, by rw [neg_sub_neg]; exact h.gap.symm⟩

theorem add (h : M.Both ε n x x') (k : M.Both ε m y y') :
    M.Both ε (max n m + 1) (x+y) (x'+y') :=
  ⟨h.lft.add k.lft, h.rgt.add k.rgt, by rw [add_sub_add_comm]; exact h.gap.add k.gap⟩

theorem sub (h : M.Both ε n x x') (k : M.Both ε m y y') :
    M.Both ε (max n m + 1) (x-y) (x'-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

variable {a' b' : K}

theorem smul (h : M.Both ε n a a') (k : M.Both ε m x x') :
    M.Both ε (max n m + 2) (a • x) (a' • x') := by
  refine ⟨(h.lft.smul k.lft).up, (h.rgt.smul k.rgt).up, ?_⟩
  rw [← sub_add_sub_cancel _ (a' • x), ← sub_smul, ← smul_sub]
  exact ((h.gap.smulL k.lft).add (h.rgt.smul k.gap)).up

theorem mul (h : M.Both ε n a a') (k : M.Both ε m b b') :
    M.Both ε (max n m + 2) (a*b) (a'*b') :=
  h.smul k

theorem sq (h : M.Both ε n a a') : M.Both ε (n+2) (a^2) (a'^2) := by
  rw [pow_two, pow_two]
  exact (h.mul h).up

theorem mag (h : M.Both ε n a a') : M.Both ε n |a| |a'| :=
  ⟨h.lft.mag, h.rgt.mag, h.gap.mag.capAbs (abs_abs_sub_abs_le_abs_sub ..)⟩

theorem inv_abs {j} (h : M.Both ε n a a') (p : M.Box m |a|) (q : M.Box j |a'|) :
    M.Both ε (max n (max m j) + 2) a⁻¹ a'⁻¹ := by
  refine ⟨p.ok_inv.up, q.ok_inv.up, ?_⟩
  have e : a⁻¹ - a'⁻¹ = a⁻¹ * a'⁻¹ * (a'-a) := by
    field_simp [p.ne,q.ne]
  rw [e]
  exact ((p.ok_inv.mul q.ok_inv).mul h.gap.symm).up

theorem inv {j} (h : M.Both ε n a a') (p : M.Box m a) (q : M.Box j a') :
    M.Both ε (max n (max m j) + 2) a⁻¹ a'⁻¹ :=
  h.inv_abs p.mag q.mag

end Both

/-! Finite sums and determinants. Use cardinality, here on small finite types. -/

lemma O.sum {f : ι → X} (h : ∀ i, M.O ε n (f i)) :
    M.O ε (n + Fintype.card ι) (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, M.O ε (n + s.card) (∑ i ∈ s, f i) by exact this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (M.mod_zero (h Classical.ofNonempty).nn).up
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i).add ih).up

lemma Both.sum {f g : ι → X} (h : ∀ i, M.Both ε n (f i) (g i)) :
    M.Both ε (n + Fintype.card ι) (∑ i, f i) (∑ i, g i) :=
  ⟨.sum fun i => (h i).lft, .sum fun i => (h i).rgt, by
    rw [← Finset.sum_sub_distrib]
    exact O.sum fun i => (h i).gap⟩

lemma Both.prod {f g : ι → K} (h : ∀ i, M.Both ε n (f i) (g i)) :
    M.Both ε (n + 2 * Fintype.card ι) (∏ i, f i) (∏ i, g i) := by
  classical
  suffices ∀ s : Finset ι, M.Both ε (n + 2 * s.card)
    (∏ i ∈ s, f i) (∏ i ∈ s, g i) by exact this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact (M.one.refl (h Classical.ofNonempty).nn).up
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i).mul ih).up

variable {d : ℕ} [NeZero d]
variable {u v u' v' : Fin d → K} {A B A' B' : KMat d d}

namespace Both

lemma sum_fin {f g : Fin d → X} (h : ∀ i, M.Both ε n (f i) (g i)) :
    M.Both ε (n + d) (∑ i, f i) (∑ i, g i) := by
  simpa only [Fintype.card_fin] using Both.sum h

lemma dot (h : M.Both ε n u u') (k : M.Both ε m v v') :
    M.Both ε (max n m + 2 + d) (u ⬝ᵥ v) (u' ⬝ᵥ v') :=
  .sum_fin fun i => (h.eval i).mul (k.eval i)

lemma mv (h : M.Both ε n A A') (k : M.Both ε m v v') :
    M.Both ε (max n m + 2 + d) (A *ᵥ v) (A' *ᵥ v') :=
  .pi fun i => .sum_fin fun j => (h.entry i j).mul (k.eval j)

lemma mm (h : M.Both ε n A A') (k : M.Both ε m B B') :
    M.Both ε (max n m + 2 + d) (A * B) (A' * B') :=
  .matrix fun i j => .sum_fin fun l => (h.entry i l).mul (k.entry l j)

lemma det (h : M.Both ε n A A') :
    M.Both ε (n + 2*d + 2 + d.factorial) A.det A'.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  have hf : Fintype.card (Equiv.Perm (Fin d)) = d.factorial := by
    rw [Fintype.card_perm,Fintype.card_fin]
  rw [← hf]
  refine .sum fun σ => ?_
  have P := Both.prod fun i => h.entry (σ i) i
  rw [Fintype.card_fin] at P
  refine (((M.const _ ?_).refl h.nn).mul P).up
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> rw [e] <;> norm_num

lemma adj (h : M.Both ε n A A') :
    M.Both ε (n + 2*d + 2 + d.factorial) A.adjugate A'.adjugate := by
  refine .matrix fun i j => ?_
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine .det (.matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp only [ite_eq_left e, Pi.single_apply]
    split
    · exact (M.one.refl h.nn).up
    · exact (M.ok_zero.refl h.nn).up
  simp only [ite_eq_right e]
  exact h.entry k l

lemma mi {j} (h : M.Both ε n A A') (p : M.Box m |A.det|) (q : M.Box j |A'.det|) :
    M.Both ε (max (n + 2*d + 2 + d.factorial) (max m j) + 4) A⁻¹ A'⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((h.det.inv_abs p q).smul h.adj).up

end Both

namespace O

lemma sum_fin {f : Fin d → X} (h : ∀ i, M.O ε n (f i)) :
    M.O ε (n + d) (∑ i, f i) := by
  simpa only [Fintype.card_fin] using sum h

lemma dot (h : M.OK n u) (k : M.O ε m v) : M.O ε (max n m + 1 + d) (u ⬝ᵥ v) :=
  .sum_fin fun i => (h.eval i).mul (k.eval i)

lemma mv (h : M.OK n A) (k : M.O ε m v) : M.O ε (max n m + 1 + d) (A *ᵥ v) :=
  .pi fun i => .sum_fin fun j => (h.entry i j).mul (k.eval j)

lemma mvL (h : M.O ε n A) (k : M.OK m v) : M.O ε (max n m + 1 + d) (A *ᵥ v) :=
  .pi fun i => .sum_fin fun j => (h.entry i j).smulL (k.eval j)

lemma mm (h : M.OK n A) (k : M.O ε m B) : M.O ε (max n m + 1 + d) (A * B) :=
  .matrix fun i j => .sum_fin fun l => (h.entry i l).mul (k.entry l j)

lemma transpose (h : M.O ε n A) : M.O ε n Aᵀ :=
  .matrix fun i j => h.entry j i

lemma det (h : M.OK n A) : M.OK (n + 2*d + 2 + d.factorial) A.det :=
  h.self.det.lft

lemma mi (h : M.OK n A) (p : M.Box m |A.det|) :
    M.OK (max (n + 2*d + 2 + d.factorial) m + 4) A⁻¹ :=
  (h.self.mi p p).lft.up

lemma det_floor (h : M.OK n A) (k : M.OK m A⁻¹) (hd : A.det ≠ 0) :
    M.Box (max n m + 2*d + 2 + d.factorial) |A.det| :=
  (h.det.mag.floor k.det.mag (abs_nonneg _) (by
    rw [← abs_mul, ← Matrix.det_mul,
        Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.det_one, abs_one])).up

end O

theorem Box.sqrt (h : M.Box n a) : M.Box n a.sqrt := by
  refine ⟨?_, (K.sqrt_le_left (M.pos n).le).mpr (h.2.trans (le_self_pow₀ (M.large _) (by decide)))⟩
  have h1 : 1 / M n ≤ 1 := (div_le_one (M.pos _)).mpr (M.large _)
  apply nonneg_le_nonneg_of_sq_le_sq (K.sqrt_nonneg _)
  rw [← pow_two, ← pow_two, K.sq_sqrt h.pos.le]
  rw [pow_two]
  exact (mul_le_of_le_one_left (one_div_pos.mpr (M.pos _)).le h1).trans h.1

theorem Box.add (h : M.Box n a) (k : M.Box m b) :
    M.Box (max n m + 1) (a+b) :=
  (h.trap (h.ok.add k.ok) (le_add_of_nonneg_right k.pos.le)).up

theorem Both.sqrt {j} (h : M.Both ε n a b) (p : M.Box m a) (q : M.Box j b) :
    M.Both ε (max n (max m j) + 2) a.sqrt b.sqrt := by
  refine ⟨p.sqrt.ok.up, q.sqrt.ok.up, ?_⟩
  have r := p.sqrt.add q.sqrt
  have e : a.sqrt - b.sqrt = (a.sqrt + b.sqrt)⁻¹ * (a-b) := by
    rw [eq_inv_mul_iff_mul_eq₀ r.pos.ne', ← sq_sub_sq, K.sq_sqrt p.pos.le, K.sq_sqrt q.pos.le]
  rw [e]
  exact (r.inv.ok.mul h.gap).up

/-! ## Propagating a paired estimate to first order -/

structure Jet (M : Meter) (ε : K) (x y u v : X) (n : ℕ) (f g : X → Y) : Prop where
  hl : HolAt f x
  hr : HolAt g y
  val : M.Both ε n (f x) (g y)
  der : M.Both ε n (difZ f x u) (difZ g y v)

namespace Jet
open Filter

variable {u v : X} {f g f' g' : X → Y}

local notation "J" => Jet M ε x y u v

theorem up (h : J n f g) (hn : n ≤ m := by first | decide | omega) : J m f g :=
  ⟨h.hl, h.hr, h.val.up hn, h.der.up hn⟩
theorem pad (h : J n f g) (m : ℕ) (hn : n ≤ m := by first | decide | omega) : J m f g := h.up hn
theorem nn (h : J n f g) : 0 ≤ ε := h.val.nn

theorem congr (h : J n f g) (e : f =ᶠ[nhdsZ x] f') (e' : g =ᶠ[nhdsZ y] g') :
    J n f' g' :=
  ⟨h.hl.congr e, h.hr.congr e', h.val.cong (eq_of_eventuallyEq_nhdsZ e)
      (eq_of_eventuallyEq_nhdsZ e'),
    h.der.cong (difZ_congr e _) (difZ_congr e' _)⟩

theorem const {a b : Y} (h : M.Both ε n a b) : J n (fun _ => a) (fun _ => b) :=
  ⟨.const _, .const _, h, by rw [difZ_const, difZ_const]; exact (M.ok_zero.refl h.nn).up⟩

variable [ArcTheory]

theorem neg (h : J n f g) :
    J n (fun z => -f z) (fun z => -g z) :=
  ⟨h.hl.neg,h.hr.neg,h.val.neg, by rw [h.hl.difZ_neg,h.hr.difZ_neg]; exact h.der.neg⟩

theorem add (h : J n f g) (k : J m f' g') :
    J (max n m + 1) (fun z => f z + f' z) (fun z => g z + g' z) :=
  ⟨h.hl.add k.hl, h.hr.add k.hr, h.val.add k.val, by
    rw [h.hl.difZ_add k.hl,h.hr.difZ_add k.hr]
    exact h.der.add k.der⟩

theorem sub (h : J n f g) (k : J m f' g') :
    J (max n m + 1) (fun z => f z - f' z) (fun z => g z - g' z) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

variable {r s r' s' : X → K}

theorem smul (h : J n r s) (k : J m f g) :
    J (max n m + 3) (fun z => r z • f z) (fun z => s z • g z) := by
  refine ⟨h.hl.smul k.hl, h.hr.smul k.hr, (h.val.smul k.val).up, ?_⟩
  rw [h.hl.difZ_smul k.hl,h.hr.difZ_smul k.hr]
  exact ((h.der.smul k.val).add (h.val.smul k.der)).up

theorem mul (h : J n r s) (k : J m r' s') :
    J (max n m + 3) (fun z => r z * r' z) (fun z => s z * s' z) :=
  h.smul k

theorem sq (h : J n r s) :
    J (n+3) (fun z => r z ^ 2) (fun z => s z ^ 2) := by
  simp only [pow_two]
  exact (h.mul h).up

theorem inv {j} (h : J n r s) (p : M.Box m (r x)) (q : M.Box j (s y)) :
    J (max n (max m j) + 6) (fun z => (r z)⁻¹) (fun z => (s z)⁻¹) := by
  refine ⟨h.hl.inv p.pos.ne', h.hr.inv q.pos.ne', (h.val.inv p q).up, ?_⟩
  rw [h.hl.difZ_inv p.pos.ne', h.hr.difZ_inv q.pos.ne',
      div_eq_mul_inv, div_eq_mul_inv]
  exact (h.der.neg.mul (h.val.sq.inv p.sq q.sq)).up

theorem sqrt [ElemTheory] {j} (h : J n r s) (p : M.Box m (r x)) (q : M.Box j (s y)) :
    J (max n (max m j) + 8) (fun z => (r z).sqrt) (fun z => (s z).sqrt) := by
  have hol {k : K} (hk : 0 < k) : HolAt K.sqrt k := by
    obtain ⟨_,hp⟩ := exists_exact hk.ne'
    exact (hol_sqrt hp.low).at_disc mem_disc_self
  have H := h.val.sqrt p q
  refine ⟨(hol p.pos).comp h.hl, (hol q.pos).comp h.hr, H.up, ?_⟩
  rw [((h.hl.hasDifZ u).sqrt p.pos).difZ, ((h.hr.hasDifZ v).sqrt q.pos).difZ,
      div_eq_mul_inv, div_eq_mul_inv]
  have B := M.box_const 2
  exact (h.der.mul (((B.ok.refl h.nn).mul H).inv (B.mul p.sqrt) (B.mul q.sqrt))).up

variable {F G : X → ι → Y}

theorem eval (h : J n F G) (i : ι) : J n (fun z => F z i) (fun z => G z i) :=
  ⟨h.hl.apply i,h.hr.apply i,h.val.eval i, by
   rw [h.hl.difZ_apply,h.hr.difZ_apply]
   exact h.der.eval i⟩

theorem pi (h : ∀ i, J n (fun z => F z i) (fun z => G z i)) : J n F G := by
  have hl : HolAt F x := holAt_pi_iff.mpr fun i => (h i).hl
  have hr : HolAt G y := holAt_pi_iff.mpr fun i => (h i).hr
  refine ⟨hl,hr,.pi fun i => (h i).val,.pi fun i => ?_⟩
  rw [← hl.difZ_apply,← hr.difZ_apply]
  exact (h i).der

theorem sum_fin {F G : X → Fin d → Y}
    (h : ∀ i, J n (fun z => F z i) (fun z => G z i)) :
    J (n+d) (fun z => ∑ i, F z i) (fun z => ∑ i, G z i) := by
  refine ⟨.sum fun i _ => (h i).hl,.sum fun i _ => (h i).hr,.sum_fin fun i => (h i).val,?_⟩
  rw [HolAt.difZ_sum, HolAt.difZ_sum]
  · exact .sum_fin fun i => (h i).der
  · exact fun i _ => (h i).hr
  · exact fun i _ => (h i).hl

variable {A B A' B' : X → KMat d d} {f g f' g' : X → Fin d → K}

theorem entry (h : J n A A') (i j : Fin d) :
    J n (fun z => A z i j) (fun z => A' z i j) :=
  (eval (F := fun z i => A z i) (G := fun z i => A' z i) h i).eval j

theorem matrix (h : ∀ i j, J n (fun z => A z i j) (fun z => A' z i j)) :
    J n A A' :=
  pi fun i => pi (h i)

theorem transpose (h : J n A A') :
    J n (fun z => (A z)ᵀ) (fun z => (A' z)ᵀ) :=
  matrix fun i j => h.entry j i

theorem dot (h : J n f f') (k : J m g g') :
    J (max n m + 3 + d) (fun z => f z ⬝ᵥ g z) (fun z => f' z ⬝ᵥ g' z) :=
  sum_fin fun i => (h.eval i).mul (k.eval i)

theorem mv (h : J n A A') (k : J m f f') :
    J (max n m + 3 + d) (fun z => A z *ᵥ f z) (fun z => A' z *ᵥ f' z) :=
  pi fun i => sum_fin fun j => (h.entry i j).mul (k.eval j)

theorem mm (h : J n A A') (k : J m B B') :
    J (max n m + 3 + d) (fun z => A z * B z) (fun z => A' z * B' z) :=
  matrix fun i j => sum_fin fun l => (h.entry i l).mul (k.entry l j)

theorem mi {j} (h : J n A A') (p : M.Box m |(A x).det|) (q : M.Box j |(A' y).det|) :
    J (max n (max m j) + 4*d + d.factorial + 10)
      (fun z => (A z)⁻¹) (fun z => (A' z)⁻¹) := by
  have H := h.val.mi p q
  refine ⟨h.hl.matrix_invZ p.ne,h.hr.matrix_invZ q.ne,H.up,?_⟩
  rw [((h.hl.hasDifZ u).matrix_invZ p.ne).difZ,
      ((h.hr.hasDifZ v).matrix_invZ q.ne).difZ]
  exact ((H.mm h.der).mm H).neg.up

end Jet

/-! ## Local slope comparisons -/

variable {f g : X → Y}

/-- A comparison to first order allowing unbounded zeroth datum. -/
structure Slope (M : Meter) (ε : K) (n : ℕ) (x y : X) (f g : X → Y) : Prop where
  hl : HolAt f x
  hr : HolAt g y
  gap : M.O ε n (f x - g y)
  test (u : X) : size u ≤ 1 → M.Both ε n (difZ f x u) (difZ g y u)

namespace Slope

theorem up (h : M.Slope ε n x y f g) (hn : n ≤ m := by first | decide | omega) : M.Slope ε m x y f g :=
  ⟨h.hl,h.hr,h.gap.up hn,fun u hu => (h.test u hu).up hn⟩
theorem pad (h : M.Slope ε n x y f g) (m : ℕ) (hn : n ≤ m := by first | decide | omega) :
    M.Slope ε m x y f g := h.up hn

theorem trans {z r} (h : M.Slope ε n x y f g) (k : M.Slope ε m y z g r) :
    M.Slope ε (max n m + 1) x z f r :=
  ⟨h.hl,k.hr,h.gap.triangle k.gap,fun u hu =>
   ⟨(h.test u hu).lft.up,(k.test u hu).rgt.up,(h.test u hu).gap.triangle (k.test u hu).gap⟩⟩

end Slope

theorem ray (x : X) : ∃ v : X, size v ≤ 1 ∧ size x • v = x := by
  rcases (size_nonneg x).eq_or_lt with e|e
  · refine ⟨x,e ▸ zero_le_one,?_⟩
    rw [size_eq_zero.mp e.symm, smul_zero]
  refine ⟨(size x)⁻¹ • x,(size_inv_smul_le e).mpr (one_mul _).ge,?_⟩
  rw [smul_smul,mul_inv_cancel₀ e.ne',one_smul]

variable [ArcTheory] {u v : X}

theorem O.dif (hf : HolAt f x) (test : ∀ w, size w ≤ 1 → M.OK n (difZ f x w))
    (hu : M.O ε m u) :
    M.O ε (max m n + 1) (difZ f x u) := by
  obtain ⟨w,hw,e⟩ := ray u
  rw [← e,hf.difZ_dir_smul]
  exact hu.sized.smulL (test w hw)

theorem Slope.der (h : M.Slope ε n x y f g) (k : M.Both ε m u v) :
    M.Both ε (max n m + 2) (difZ f x u) (difZ g y v) := by
  have L := fun t ht => (h.test t ht).lft
  have R := fun t ht => (h.test t ht).rgt
  have a : M.O ε (max m n + 1) (difZ f x u - difZ g y u) := by
    obtain ⟨w,hw,e⟩ := ray u
    rw [← e,h.hl.difZ_dir_smul,h.hr.difZ_dir_smul, ← smul_sub]
    exact k.lft.sized.smul (h.test w hw).gap
  have b := k.gap.dif h.hr R
  rw [h.hr.difZ_dir_sub] at b
  exact ⟨(k.lft.dif h.hl L).up, (k.rgt.dif h.hr R).up, (a.triangle b).up⟩

variable {Z : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  {F G : Y → Z}

theorem Slope.comp (h : M.Slope ε n (f x) (g y) F G) (k : M.Slope ε m x y f g) :
    M.Slope ε (max n m + 2) x y (fun z => F (f z)) (fun z => G (g z)) := by
  refine ⟨h.hl.comp k.hl,h.hr.comp k.hr,h.gap.up,fun u hu => ?_⟩
  rw [h.hl.difZ_comp k.hl,h.hr.difZ_comp k.hr]
  exact h.der (k.test u hu)

theorem Slope.jet {j} (h : M.Slope ε n x y f g) (k : M.Both ε m u v)
    (size_g : M.OK j (g y)) (he : ε ≤ 1) :
    M.Jet ε x y u v (max (max n m) j + 2) f g :=
  ⟨h.hl,h.hr,(Both.of_gap size_g h.gap he).up,(h.der k).up⟩

/-! ## MVT -/

open Set

def Seg (U : Set X) (x y : X) : Prop :=
  ∀ t ∈ Icc (0 : K) 1, y + t • (x-y) ∈ U

variable {U : Set X}

theorem Seg.left (h : Seg U x y) : x ∈ U := by
  simpa using h 1 (right_mem_Icc.mpr zero_le_one)

theorem Seg.right (h : Seg U x y) : y ∈ U := by
  simpa using h 0 (left_mem_Icc.mpr zero_le_one)

variable [IntegrationTheory]
variable {S : Type} [AddCommGroup S] [Module ℝ S] [Reps Y S] [RepsCart Y S]

theorem mvt {f : K → Y} (hf : LiftsOn f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : K) 1, ∃ v, HasDifZ f t 1 v ∧ size v ≤ a) :
    size (f 1 - f 0) ≤ a := by
  have p (t : K) (ht : t ∈ Icc (0 : K) 1) :
      HasDifZ f t 1 (difZ f t 1) ∧ size (difZ f t 1) ≤ a := by
    obtain ⟨v,hv,hs⟩ := hd t ht
    rw [hv.difZ]
    exact ⟨hv,hs⟩
  refine size_le_iff.mpr ⟨(size_nonneg _).trans (p 0 ⟨le_rfl, zero_le_one⟩).2, fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := mean_valueZ (f' := fun t => coord (difZ f t 1) i)
    zero_lt_one (hf.coord.apply i)
    (fun t ht => ((p t (Ioo_subset_Icc_self ht)).1.linear coord.toLinearMap).apply i)
  rw [map_sub, Pi.sub_apply, e, sub_zero, mul_one]
  exact (size_le_iff.mp (p t (Ioo_subset_Icc_self ht)).2).2 i

variable {R : Type} [AddCommGroup R] [Module ℝ R] [Reps X R] [RepsCart X R]

theorem mvt_seg (hf : LiftsOn f U) (seg : Seg U x y)
    (hd : ∀ z ∈ U, ∃ v, HasDifZ f z (x-y) v ∧ size v ≤ a) :
    size (f x - f y) ≤ a := by
  let p := fun t : K => y + t • (x-y)
  have hp : LiftsOn p (Icc 0 1) := (.add (.const _) (.smul .id (.const _)))
  let g := fun z => f (p z)
  suffices h : size (g 1 - g 0) ≤ a by
    dsimp only [g] at h
    rw [show p 1 = x by simp [p], show p 0 = y by simp [p]] at h
    exact h
  refine mvt (f := g) (hf.comp hp seg) fun t ht => ?_
  obtain ⟨v,hv,hs⟩ := hd _ (seg t ht)
  exact ⟨v,hv.congr_line (Filter.Eventually.of_forall fun z => by
    simp only [g,p,smul_eq_mul,mul_one,add_smul,add_assoc]),hs⟩

structure Depth (M : Meter) (n k : ℕ) (U : Set X) (f : X → Y) : Prop where
  wide : WideZ U
  reg : ∃ w, Adapted w U f
  est : DerBound k (M n) U f

variable {k : ℕ}

namespace Depth

theorem hol (h : M.Depth n k U f) (hx : x ∈ U) : HolAt f x := by
  obtain ⟨w,a⟩ := h.reg
  exact (a.hol _ hx).at_disc mem_disc_self

theorem test (h : M.Depth n (k+1) U f) (hx : x ∈ U)
    (u : X) (hu : size u ≤ 1) :
    M.OK n (difZ f x u) := by
  apply M.ok
  simpa only [iterZ_succ, iterZ_zero] using
    h.est x hx 1 (by decide) (by omega) (fun _ => u) (fun _ => hu)

theorem gap (h : M.Depth n (k+1) U f) (seg : Seg U x y) (p : M.O ε m (x-y)) :
    M.O ε (max m n + 1) (f x - f y) := by
  obtain ⟨w,a⟩ := h.reg
  exact mvt_seg a.lifts seg fun z hz =>
    ⟨_,(h.hol hz).hasDifZ _,p.dif (h.hol hz) (h.test hz)⟩

variable [TransferTheory] [FilterTheory]

theorem dif (h : M.Depth n (k+1) U f) {u : X} (hu : size u ≤ 1) :
    M.Depth n k U (fun z => difZ f z u) := by
  obtain ⟨w,a⟩ := h.reg
  refine ⟨h.wide, ⟨_,a.difZ_along (.const u) h.wide⟩, fun z hz t _ ht v hv => ?_⟩
  let v' : Fin (t+1) → X := Fin.snoc v u
  have hv' (i) : size (v' i) ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [v'] using hu
    · simpa [v'] using hv j
  have e := h.est z hz (t+1) (by omega) (by omega) v' hv'
  rw [iterZ_succ'] at e
  simpa [v'] using e

theorem slope (h : M.Depth n (k+2) U f) (seg : Seg U x y) (p : M.O ε m (x-y)) :
    M.Slope ε (max m n + 1) x y f f :=
  ⟨h.hol seg.left, h.hol seg.right, h.gap seg p, fun u hu =>
    ⟨(h.test seg.left u hu).up,(h.test seg.right u hu).up,(h.dif hu).gap seg p⟩⟩

end Depth

end Meter

open Meter

/-- Thicken to a uniform width by taking a union of discs. -/
def bank {X : Type} [Sub X] [Prices X] (p : ℝ) (U : Set X) : Set X :=
  {y | ∃ x ∈ U, y ∈ disc p x}

variable {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
variable {U : Set X} {p : ℝ}

theorem into_bank : U ⊆ bank p U :=
  fun _ hx => ⟨_,hx,mem_disc_self⟩

theorem bank_disc {x} (hx : x ∈ bank p U) : disc p x ⊆ bank p U := by
  obtain ⟨x,hx,hy⟩ := hx
  rw [disc_eq hy]
  exact fun _ hz => ⟨_,hx,hz⟩

theorem bank_wide : WideZ (bank p U) := ⟨_,fun _ => bank_disc⟩

theorem basis_size [GenericTheory] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (i : ι) : size (Pi.single i (1 : K) : ι → K) ≤ 1 := by
  refine size_pi.mpr fun j => ?_
  rw [size_k,Pi.single_apply]
  split <;> simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
