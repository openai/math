module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Rules

/-! # Extract rules from the script equations -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike ED Spec Word

section
variable {ι α : Type} [Fintype ι]

theorem mem_listOf (f : ι → α) (x : α) :
    x ∈ listOf f ↔ ∃ i, f i = x := by simp [listOf]

theorem sum_listOf {β : Type} [AddCommMonoid β] (f : ι → α) (g : α → β) :
    ((listOf f).map g).sum = ∑ i, g (f i) := by simp [listOf, Function.comp_def]
end

variable {P V R : Type}

/-- A lens's width only uses the first denominator level. -/
theorem den_width (l : Lens V) : l.width.den = 1 := by
  unfold Lens.width
  split <;> decide

theorem eval_sniffWord {ι : Type} [Fintype ι] [Ring R] (r : Token P V → R)
    (i : ℕ) (v w z : V) (d e f : ℚ)
    (a b c : ι → Torsion.P → K0) :
    (sniffWord i v w z d e f a b c).eval r =
    ∑ j, r (.eval i v d (a j)) * r (.eval i w e (b j)) * r (.eval i z f (c j)) := by
  rw [sniffWord, eval_termsSum, sum_listOf]
  simp

variable [Division] [TorsionData]

theorem level_driver (i : ℕ) (p : P) (col : Option (Lens V)) (j : Block.Coord col) :
    (driver i p col j).level = i + 1 := by
  cases col
  · rfl
  · simp [driver, Token.level, den_width]

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] [AddCommGroup V]
  [CommRing R]

/-- Stage satisfaction. -/
@[expose] def Reads (s : Setup P V) (n : ℕ) (r : Token P V → R) : Prop :=
  ∀ {q}, s.Eqn q → (∀ t ∈ q.vars, t.level ≤ n) → q.eval r = 0

namespace Reads
variable {s : Setup P V} {n : ℕ} {r : Token P V → R}

theorem algebra (h : Reads s n r) :
    ∃ _ : Algebra K0 R, ∀ x : K0, r (.scalar x) = algebraMap K0 R x := by
  have ha (x y) : r (.scalar (x + y)) = r (.scalar x) + r (.scalar y) := by
    simpa [eval_diff_zero] using h (.driver (.add x y)) (by simp [vars_diff, Token.level])
  let g : K0 →+* R := {
    toFun := fun x => r (.scalar x)
    map_one' := by
      simpa [eval_diff_zero] using h (.driver .one) (by simp [vars_diff, Token.level])
    map_mul' := fun x y => by
      simpa [eval_diff_zero] using h (.driver (.mul x y)) (by simp [vars_diff, Token.level])
    map_zero' := by simpa using ha 0 0
    map_add' := ha
  }
  exact ⟨g.toAlgebra, fun _ => rfl⟩

private theorem driven (h : Reads s n r) {i : ℕ} (hi : i+1 ≤ n) (p : P)
    (col : Option (Lens V)) (j : Block.Coord col) :
    r (driver i p col j) = r (.move i p) * factor r i col j := by
  cases col with
  | none => exact (mul_one _).symm
  | some l =>
    simpa [driver, factor, theta, eval_diff_zero] using
      h (.driver (.tag i p l.v l.width (l.theta j)))
        (by simp [vars_diff, Token.level, den_width, hi])

private theorem solved [Algebra K0 R] (h : Reads s n r)
    (ha : ∀ x : K0, r (.scalar x) = algebraMap K0 R x)
    {e c} (he : ∀ b, e b ∈ Set.Iio n) (hc : s.Triggered e c) : Solved r e c := by
  have he' := (bound_le _ _).2 he
  have ok {q} (hq : ChampEq e c q) : q.eval r = 0 := by
    apply h (.champ hc hq)
    cases hq with
    | inverse => simp [vars_diff, Token.level, he']
    | linear =>
      intro t ht
      simp only [mem_vars_bilinear, mem_listOf] at ht
      rcases ht with ⟨_,⟨_,rfl⟩,rfl|rfl⟩ <;> simp [Token.level, he']
    | block =>
      simp [vars_bilinear, drive, level_driver]
      simp [Token.level, he']
      exact he _
  constructor
  · simpa [eval_diff_zero] using ok .inverse
  · intro i
    simpa [Algebra.smul_def, eval_bilinear, sum_listOf, ha] using ok (.linear i)
  · intro b j
    symm
    simpa [eval_bilinear, ha, drive, h.driven (he (c.block b).axis),
      ← sub_eq_add_neg, sub_eq_zero] using ok (.block b j)

theorem rules [Algebra K0 R] (h : Reads s n r)
    (ha : ∀ x : K0, r (.scalar x) = algebraMap K0 R x) :
    Rules s (Set.Iio n) r where
  scalar := ha
  move_zero {i} hi := by
    simpa [eval_diff_zero] using h (.driver (.identity i))
      (by simpa [vars_diff, Token.level] using (show i + 1 ≤ n from hi))
  move_offset {i} hi p := by
    simpa [eval_diff_zero] using h (.driver (.offset i p))
      (by simp [vars_diff, Token.level]; exact hi)
  move_inv {i} hi p := by
    simpa [eval_diff_zero] using h (.driver (.inverse i p))
      (by simp [vars_diff, Token.level]; exact hi)
  correction {i} hi p q := by
    simpa [eval_diff_zero] using h (.driver (.correction i p q))
      (by simp [vars_diff, Token.level]; exact hi)
  marker_inv {i j} hi hj x := by
    simpa [eval_diff_zero] using h (.marker i j x)
      (by simp [vars_diff, Token.level]; exact ⟨hi,hj⟩)
  solve := solved h ha
end Reads

variable {s : Setup P V} {r : Token P V → R}

theorem rules_at {n : ℕ} (h : ∀ q ∈ s.eqnAt n, q.eval r = 0) :
    ∃ _ : Algebra K0 R, Rules s (Set.Iio n) r := by
  have hh : Reads s n r := fun hq hn => h _ ⟨hq,hn⟩
  obtain ⟨a,ha⟩ := hh.algebra
  exact ⟨a,hh.rules ha⟩

theorem rules_global (h : ∀ q, s.Eqn q → q.eval r = 0) :
    ∃ _ : Algebra K0 R, Rules s Set.univ r := by
  have hh (n) : Reads s n r := fun hq _ => h _ hq
  obtain ⟨a,ha⟩ := Reads.algebra (hh 0)
  have hr (n) := Reads.rules (hh n) ha
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun {i} _ => (hr (i+1)).move_zero (Nat.lt_succ_self _)
  · exact fun {i} _ => (hr (i+1)).move_offset (Nat.lt_succ_self _)
  · exact fun {i} _ => (hr (i+1)).move_inv (Nat.lt_succ_self _)
  · exact fun {i} _ => (hr (i+1)).correction (Nat.lt_succ_self _)
  · exact fun {i j} _ _ => (hr (max i j + 1)).marker_inv
      (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..))
  · exact fun {e _} _ => (hr (bound e)).solve ((bound_le ..).1 le_rfl)
