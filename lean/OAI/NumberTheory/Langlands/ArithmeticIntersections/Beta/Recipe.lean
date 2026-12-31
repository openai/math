module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberBasic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Exact recipe

See construction after `mixed:blade-theorem`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Real Filter
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p}

/-- A compatible primitive system. -/
structure Spark (p : ℕ) [Fact p.Prime] where
  val : C p
  prim (n : ℕ) : IsPrimitiveRoot (val.val n) (p ^ n)

namespace Recipe

/-- Radius factor exp(-R₀), in the value group. -/
structure Gap (p : ℕ) [Fact p.Prime] where
  r : ℝ
  pos : 0 < r
  lt : r < 1
  value : ∃ z : C p, ‖z‖ = r

abbrev L (a : Params p) := a.m + 1

abbrev Heads (a : Params p) := Fin (p^(L a))

abbrev Tips (a : Params p) (N : ℕ+) := Heads a × Fin N

abbrev Ix (a : Params p) (N : ℕ+) := a.K × Tips a N

def target (a : Params p) (e : Spark p) (k : ℤ) (i : Heads a) : C p :=
  a.stone.fleck k * F p k (e.val ^ i.val)

/-- exp(-Dₖ) -/
def cut (a : Params p) (k : ℤ) : ℝ := (rad p k) ^ (3 * p ^ L a)

lemma cut_pos (a : Params p) (k : ℤ) : 0 < cut a k := pow_pos (rad_pos ..) _

lemma cut_value (a : Params p) (k : ℤ) : ∃ z : C p, ‖z‖ = cut a k :=
  ⟨beta p k ^ (3 * p ^ L a), by rw [norm_pow, norm_beta]; rfl⟩

structure Choices (a : Params p) (e : Spark p) (N : ℕ+) where
  z : Ix a N → C p
  near (i) : dist (z i) (target a e i.1 i.2.1) ≤ cut a i.1
  branch (k i j j') : j ≠ j' → dist (z (k,i,j)) (z (k,i,j')) = cut a k

variable {N : ℕ+} {e : Spark p} (b : Choices a e N)

/-- Hole (open disk). -/
def d (g : Gap p) (i : Ix a N) : Disk (C p) :=
  ⟨b.z i, cut a i.1 * g.r, mul_pos (cut_pos ..) g.pos, by
    obtain ⟨x,r⟩ := cut_value a i.1
    obtain ⟨y,s⟩ := g.value
    exact ⟨x*y, by rw [norm_mul,r,s]⟩⟩

/-- Contribution of the descendants over one index. -/
def mass (k : a.K) (x : BLine (C p)) : ℝ :=
  (𝔼 j : Tips a N, -log (x (b.z (k,j)))) - a.dval

/-- Harmonic height. Values at descendant poles themselves don't matter. -/
def h (x : BLine (C p)) := a.b * ∑ k, mass b k x

/-- Exactly the MS normalization (divide the sum over all branches by N p^L). -/
lemma formula (x) :
    h b x = a.b / ((N:ℕ) * (p:ℝ) ^ L a) * ∑ i, (-log (x (b.z i)) - a.dval) := by
  have one k : mass b k x = (𝔼 j : Tips a N, (-log (x (b.z (k,j))) - a.dval)) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]; rfl
  rw [Fintype.sum_prod_type]
  simp only [h, one, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_div]
  ring

structure Matches (g : Gap p) (D : Chamber a) : Prop where
  holes (u) : u ∈ D.box.holes ↔ ∃ i, d b g i = u
  index (i) : D.k (d b g i).g = i.1
  height (x) (hx : x ∈ D.box.set) : extend D.H x = h b x

/-- The upper terminal height test. We'll prove the recipe valid whenever
this holds (and that it's automatic for sufficiently large `N`). -/
def Fits (g : Gap p) : Prop :=
  ∀ i, h b (d b g i).g ≤ 30 * a.level i.1

/-- Optional smallness request. -/
def Fine (a : Params p) (g : Gap p) (ε : ℝ) : Prop :=
  ∀ k : a.K, cut a k * g.r < ε

structure Law (a : Params p) : Prop where
  spark : Nonempty (Spark p)
  choices (e : Spark p) (N : ℕ+) : Nonempty (Choices a e N)
  fine {ε : ℝ} (hε : 0 < ε) : ∃ g, Fine a g ε
  fits (g : Gap p) :
    ∀ᶠ N : ℕ+ in atTop, ∀ {e} (b : Choices a e N), Fits b g
  matches_fine {e N ε g} (b : Choices a e N) :
    Fits b g → Fine a g ε → ∃ D, Matches b g D ∧ ∀ v, D.r v < ε

lemma cut_inner (a : Params p) (k : ℤ) : cut a k < rad p k := by
  have : 0 < p ^ L a := pow_pos (Fact.out : p.Prime).pos _
  exact (pow_lt_pow_right_of_lt_one₀ (rad_pos ..) (rad_lt ..)
    (show 1 < 3 * p ^ L a by omega)).trans_eq (pow_one _)

lemma fine_of_le {g : Gap p} {ε : ℝ} (le : g.r ≤ ε) : Fine a g ε :=
  fun k ↦ (mul_lt_of_lt_one_left g.pos ((cut_inner a k).trans (rad_lt ..))).trans_le le

lemma Law.any (w : Law a) {g : Gap p} (fits : Fits b g) :
    ∃ D, Matches b g D :=
  (w.matches_fine b fits (fine_of_le le_rfl)).imp (fun _ u ↦ u.1)

lemma Law.some (w : Law a) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Chamber a, ∀ v, D.r v < ε := by
  obtain ⟨e⟩ := w.spark
  obtain ⟨g,small⟩ := w.fine hε
  obtain ⟨N,t⟩ := (w.fits g).exists
  obtain ⟨c⟩ := w.choices e N
  exact (w.matches_fine c (t _) small).imp (fun _ u ↦ u.2)

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
