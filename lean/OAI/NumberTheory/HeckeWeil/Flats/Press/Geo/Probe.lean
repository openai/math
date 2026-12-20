module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Bill

/-! # Refresh local windows and rates -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

/-- Roles: body (stay put), or exit (neighbor that way). -/
abbrev Role (D : Type) := Option (Port D)

/-- Instructions for a walk of at most `n` steps. -/
def H (D : Type) [Fintype D] : ℕ → Alphabet
  | 0 => alphabet Unit
  | n + 1 => alphabet (Role D × H D n)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

def here : (n : ℕ) → H D n
  | 0 => ()
  | n + 1 => (none, here n)

def path : {n : ℕ} → H D n → List (Port D)
  | 0, _ => []
  | _ + 1, (r, h) => r.toList ++ path h

lemma path_here n : path (D := D) (here n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

abbrev View (k : ℕ) (D : Type) [Fintype D] (n : ℕ) := Window k D (H D n)

/-- View at neighbor. -/
def child {n : ℕ} (w : View k D (n + 1)) (r : Role D) : View k D n where
  μ h := w.μ (r, h)
  shift h := w.shift (r, h)
  level := w.level

/-- Local forecast per slot relative to level. -/
def forecast {n : ℕ} (w : View k D n) (r : Role D) : ℝ :=
  r.elim (∑ p, w.μ (here n) p) (w.μ (here n)) / w.level

def back (r : Role D) := r.map rev

omit [Fintype D] in
lemma back_back (r : Role D) : back (back r) = r := by
  cases r <;> simp [back]

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

def nb (b : B) (r : Role D) : B := r.elim b (fun p => (f.graph.dart b p).1)

def win (n : ℕ) (b : B) : View k D n where
  μ h := f.mean (f.graph.walk (path h) (b, 0)).1
  shift h p := (f.graph.dart (f.graph.walk (path h) (b, 0)).1 p).2.2
  level := f.level

omit [Fintype D] [Fintype B] [Fintype Y] in
lemma walk_base l b y z :
    (f.graph.walk l (b, y)).1 = (f.graph.walk l (b, z)).1 := by
  induction l generalizing b y z with
  | nil => rfl
  | cons p l ih =>
    simp only [Frame.walk, Function.comp_apply, Frame.send]
    apply ih

lemma child_win n b r : child (win f (n + 1) b) r = win f n (nb f b r) := by
  cases r with
  | none => rfl
  | some p =>
    simp only [win, child, path, Option.toList_some, List.cons_append, List.nil_append,
      Frame.walk, Function.comp_apply, Frame.send]
    congr 1
    · funext h
      rw [walk_base f _ _ _ 0]; rfl
    · funext h _; rw [walk_base f _ _ _ 0]; rfl

/-- Relative forecast on the actual fabric. -/
def rel (b : B) (r : Role D) : ℝ := f.rate b r / f.level

lemma forecast_win n b r : forecast (win f n b) r = rel f b r := by
  simp only [forecast, win, path_here]
  cases r <;> rfl

section
omit [AddCommGroup Y]

lemma level_pos : 0 < (f.level : ℝ) := by unfold Fabric.level; positivity

lemma rel0 b r : 0 ≤ rel f b r := by rw [rel, f.rate_eq]; positivity

lemma rel_sum b : (∑ r, rel f b r) = 2 * rel f b none := by
  rw [Fintype.sum_option, two_mul]
  congr 1
  simp [rel, Fabric.rate, sum_div]

end

omit [Fintype D] [Fintype B] [Fintype Y] in
include good in
lemma nb_back b r : nb f (nb f b r) (back r) = b := by
  cases r with
  | none => rfl
  | some p => exact congrArg Prod.fst (good.1 p (b, 0))

omit [Fintype D] [Fintype Y] in
include good in
lemma nb_sum (r) (c : B → ℝ) : (∑ b, c (nb f b r)) = ∑ b, c b :=
  Equiv.sum_comp (Equiv.mk (nb f · r) (nb f · (back r)) (fun b => nb_back f good b r)
    (fun b => by simpa only [back_back] using nb_back f good b (back r))) c

include good in
/-- Forecast in port role agrees with mirrored forecast. -/
lemma rel_back b r : rel f (nb f b r) (back r) = rel f b r := by
  cases r with
  | none => rfl
  | some p =>
    simp only [rel, back, Option.map_some, Fabric.rate, Fabric.mean]
    have h : f.total (nb f b (some p)) (rev p) = f.total b p := by
      symm
      exact (sum_congr rfl (fun x _ => good.2 (b, x) p)).trans
        (Equiv.sum_comp (Equiv.addLeft (f.graph.dart b p).2)
          (fun y => f.w (nb f b (some p), y) (rev p)))
    rw [h]

def active : Finset B := {b | f.live b}

/-- Total pressure at most live-base count. -/
lemma sum_rel : ∑ b, rel f b none ≤ (active f).card := by
  simp only [rel, Fabric.rate, Fabric.mean, ← sum_div]
  rw [div_le_iff₀ (level_pos f), div_le_iff₀ (by positivity)]
  rw [mul_right_comm]
  norm_cast
  change _ ≤ f.n * f.level
  rcases Nat.eq_zero_or_pos f.n with h | h
  · have ac : (active f).card = 0 := by
      unfold Fabric.n at h
      exact (mul_eq_zero.mp h).resolve_right Fintype.card_pos.ne'
    have dead b : (∑ p, f.total b p) = 0 := by
      by_contra! hn
      have hb : b ∈ active f := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hn⟩
      rw [card_eq_zero.mp ac] at hb
      contradiction
    simp [dead]
  · rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _))

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
