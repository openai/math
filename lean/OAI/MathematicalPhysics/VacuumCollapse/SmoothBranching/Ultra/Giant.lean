module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# A supply of separated large parameters

`giant k` lives at level k (for k positive). Beyond all naturals of the
previous level; also divisible by every positive one of them.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

noncomputable section

open Filter

private def proto (k : ℕ) : Hy ℕ :=
  (fresh (k - 1) + 1).factorial

/- Put an opaque boundary before specializing to any concrete levels: even
when `proto` is hidden from downstream elaborators, full-environment replay
may unfold it during defeq and try to reduce digit recursion to level 9000. -/

private opaque packed : {f : ℕ → Hy ℕ // f = proto} := ⟨proto, rfl⟩

/-- A large number at level `k` (for `k` positive). -/
def giant (k : ℕ) : Hy ℕ := packed.val k

private theorem giant_eq : giant = proto := packed.property

lemma giant_pos (k : ℕ) [UIdx] : 0 < giant k := by
  rw [giant_eq]
  exact Nat.factorial_pos _

lemma std_giant {k : ℕ} (hk : 0 < k) : Std k (giant k) := by
  rw [giant_eq]
  have h : k - 1 < k := Nat.sub_lt hk (by decide)
  exact (std_fresh h).map (fun i => (i + 1).factorial)

lemma Std.lt_giant {n : Hy ℕ} {k l : ℕ} (hn : Std k n) (h : k < l) :
    Ev (n < giant l) := by
  rw [giant_eq]
  filter_upwards [not_std_iff.mp (not_std_fresh (k := l - 1)) n
    (hn.mono (Nat.le_sub_one_of_lt h))] with i hi
  exact lt_of_lt_of_le (Nat.lt_succ_of_lt hi) (Nat.self_le_factorial _)

lemma Std.lt_giant_real {x : Hy ℝ} {k l : ℕ} (hx : Std k x) (h : k < l) :
    Ev (x < giant l) := by
  filter_upwards [(hx.map (fun x => ⌈x⌉₊)).lt_giant h] with i hi
  exact lt_of_le_of_lt (Nat.le_ceil x) (Nat.cast_lt.mpr hi)

lemma not_std_giant {k l : ℕ} (h : k < l) : ¬ Std k (giant l) :=
  not_std_iff.mpr fun _ hn => hn.lt_giant h

lemma Std.dvd_giant {n : Hy ℕ} {k l : ℕ} (hn : Std k n) (h : k < l)
    (hp : Ev (0 < n)) : Ev (n ∣ giant l) := by
  rw [giant_eq]
  filter_upwards [hp, not_std_iff.mp (not_std_fresh (k := l - 1)) n
    (hn.mono (Nat.le_sub_one_of_lt h))] with i hp hi
  exact Nat.dvd_factorial hp ((Nat.lt_succ_of_lt hi).le)

/-! ## Backing arithmetic on a finite tower

For convenience, we give an ordinary predicate on finite lists of real
numbers that will let us use similar "dominant monomial" arithmetic on
the standard side too. It asks that each entry exceed a threshold as a
function of the tail. Precise numbers for that threshold are unimportant;
we use domination over a sufficiently large finite set.

The main interface for showing it in the ultrapower is
`TowerValid.ev_cons`. For its use see the `upar` tactic.
-/

namespace Tower
open Set

/-- Bounds on size of rational coefficients and exponents. -/
@[expose] def cap : ℕ := 2 ^ 4096

private def rats : Set ℝ :=
  (fun x : ℕ × ℕ × ℕ => ((x.1 : ℝ) - x.2.1) / ((x.2.2 + 1 : ℕ) : ℝ)) ''
  (Iic cap ×ˢ Iic cap ×ˢ Iic cap)

/-- Values of certain bounded-depth expressions (sparse Horner form). -/
def pool (xs : List ℝ) : ℕ → Set ℝ
  | 0 => rats
  | n+1 => pool xs n ∪
      (fun t : ℝ × ℕ × ℝ × ℝ => t.1 ^ t.2.1 * t.2.2.1 + t.2.2.2) ''
      ({x | x ∈ xs} ×ˢ Iic cap ×ˢ pool xs n ×ˢ pool xs n)

private lemma pool_finite (xs : List ℝ) (n : ℕ) : (pool xs n).Finite := by
  induction n with
  | zero =>
    exact ((Set.finite_le_nat _).prod ((Set.finite_le_nat _).prod (Set.finite_le_nat _))).image _
  | succ _ ih =>
    exact ih.union ((xs.finite_toSet.prod ((Set.finite_le_nat _).prod (ih.prod ih))).image _)

attribute [local irreducible] pool

lemma pool_mono (xs : List ℝ) : Monotone (pool xs) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pool.eq_2]
  exact subset_union_left

lemma pool_coeff (xs : List ℝ) (a b c : ℕ) (ha : a ≤ cap) (hb : b ≤ cap)
    (hc : c ≤ cap) (n : ℕ) :
    ((a : ℝ) - b) / ((c + 1 : ℕ) : ℝ) ∈ pool xs n := by
  apply pool_mono xs (Nat.zero_le _)
  rw [pool]
  exact ⟨(a,b,c), ⟨ha,hb,hc⟩, rfl⟩

lemma pool_node (xs : List ℝ) (x : ℝ) (k : ℕ) (p q : ℝ) (n : ℕ)
    (hx : x ∈ xs) (hk : k ≤ cap) (hp : p ∈ pool xs n) (hq : q ∈ pool xs n) :
    x ^ k * p + q ∈ pool xs (n+1) := by
  rw [pool]
  exact .inr ⟨(x,k,p,q), ⟨hx,hk,hp,hq⟩, rfl⟩

/-- More depth than we plan to use. -/
@[expose] def fuel := 1000000

private def hurdles (xs : List ℝ) : Set ℝ :=
  insert 1 ((fun t : ℝ × ℝ => (1 + |t.2|) / |t.1|) ''
    ((insert 1 (pool xs fuel)) ×ˢ pool xs fuel))

def threshold (xs : List ℝ) : ℝ := sSup (hurdles xs)

private lemma le_threshold (xs : List ℝ) {x : ℝ} (hx : x ∈ hurdles xs) :
    x ≤ threshold xs := by
  have hf := pool_finite xs fuel
  have hb : (hurdles xs).Finite := (((hf.insert _).prod hf).image _).insert _
  exact le_csSup hb.bddAbove hx

lemma one_le_threshold (xs : List ℝ) : 1 ≤ threshold xs :=
  le_threshold xs (.inl rfl)

lemma domination {xs : List ℝ} {p q x : ℝ} {k : ℕ}
    (hx : threshold xs < x) (hk : k ≠ 0) (hp : p ≠ 0)
    (hpm : p ∈ pool xs fuel ∨ 1 ≤ |p|) (hq : q ∈ pool xs fuel) :
    1 + |q| < x ^ k * |p| := by
  have hx1 := (one_le_threshold xs).trans hx.le
  obtain ⟨r, hr, hr0, hrp⟩ : ∃ r ∈ insert 1 (pool xs fuel), r ≠ 0 ∧ |r| ≤ |p| := by
    rcases hpm with h|h
    · exact ⟨p, .inr h, hp, le_rfl⟩
    · exact ⟨1, .inl rfl, one_ne_zero, by simpa⟩
  have ht := le_threshold xs (x := (1 + |q|) / |r|) (.inr ⟨(r,q), ⟨hr,hq⟩, rfl⟩)
  have hpow : x ≤ x ^ k := by
    simpa using pow_le_pow_right₀ hx1 (show 1 ≤ k from Nat.pos_of_ne_zero hk)
  exact ((div_lt_iff₀ (abs_pos.mpr hr0)).mp (lt_of_le_of_lt ht hx)).trans_le
    (mul_le_mul hpow hrp (abs_nonneg _) ((zero_le_one.trans hx1).trans hpow))

end Tower

/-- Parameters are large enough for finite tower arithmetic. -/
def TowerValid : List ℝ → Prop
  | [] => True
  | x::xs => Tower.threshold xs < x ∧ TowerValid xs

namespace TowerValid

lemma nil : TowerValid [] := trivial

lemma head {x : ℝ} {xs : List ℝ} (h : TowerValid (x :: xs)) : Tower.threshold xs < x := h.1

lemma tail {x : ℝ} {xs : List ℝ} (h : TowerValid (x :: xs)) : TowerValid xs := h.2

lemma ev_nil : Ev (TowerValid []) := .of_forall nil

lemma ev_cons {k : ℕ} {xs : Hy (List ℝ)} {x : Hy ℝ}
    (h : Ev (TowerValid xs)) (hs : Std k xs)
    (hx : ∀ a : Hy ℝ, Std k a → Ev (a < x)) :
    Ev (TowerValid (x :: xs)) :=
  (hx _ (hs.map Tower.threshold)).and h

end TowerValid

end

open Lean

scoped syntax (name := upar_def) &"upar_def" (ppSpace (prio <|> ident))? : attr
attribute [macro upar_def] Attributes.qualified

/-- Marks simple definitions of parameters using arithmetic and `giant`.
`upar` unfolds them during parsing; the definitions should be exposed. -/
meta initialize uparDefAttr : TagAttribute ←
  registerTagAttribute ``upar_def "unfold for upar tactic"

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
