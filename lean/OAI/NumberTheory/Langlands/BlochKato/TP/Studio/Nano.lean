module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Tactic.Ring

/-!
# Coarse and infinitesimal estimates

In an ordered group:
* `a ≪ₙ b`: b nonnegative, a bounded above by some multiple of b.
* `a ≪ₚ b`: every natural multiple of a bounded above by b.

Both relations are one-sided in a. For symmetric control, use absolute values.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

section Add

variable {B : Type*} [AddCommGroup B] [Lattice B]

structure Nano (a b : B) : Prop where
  nonneg : 0 ≤ b
  bound : ∃ n : ℕ, a ≤ n • b

structure Pico (a b : B) : Prop where
  bound (n : ℕ) : n • a ≤ b

scoped infix:50 " ≪ₙ " => Nano
scoped infix:50 " ≪ₚ " => Pico

variable {a b c d : B}

lemma Pico.nonneg (h : a ≪ₚ b) : 0 ≤ b := by simpa using h.bound 0

lemma Pico.le (h : a ≪ₚ b) : a ≤ b := by simpa using h.bound 1

lemma Nano.of_le (h : a ≤ b) (g : 0 ≤ b) : a ≪ₙ b := ⟨g, 1, by simpa⟩

lemma Nano.refl (g : 0 ≤ a) : a ≪ₙ a := .of_le le_rfl g

lemma Pico.nano (h : a ≪ₚ b) : a ≪ₙ b := .of_le h.le h.nonneg

lemma Nano.of_nonpos (h : a ≤ 0) (g : 0 ≤ b) : a ≪ₙ b := .of_le (h.trans g) g

lemma Nano.mono_left (h : a ≪ₙ b) (g : c ≤ a) : c ≪ₙ b := by
  obtain ⟨n, he⟩ := h.bound
  exact ⟨h.nonneg, n, g.trans he⟩

lemma Pico.mono_right (h : a ≪ₚ b) (g : b ≤ c) : a ≪ₚ c :=
  ⟨fun n => (h.bound n).trans g⟩

variable [IsOrderedAddMonoid B]

lemma Pico.of_nonpos (h : a ≤ 0) (g : 0 ≤ b) : a ≪ₚ b :=
  ⟨fun n => (nsmul_nonpos h n).trans g⟩

lemma Nano.trans (h : a ≪ₙ b) (g : b ≪ₙ c) : a ≪ₙ c := by
  obtain ⟨n, hn⟩ := h.bound
  obtain ⟨m, hm⟩ := g.bound
  refine ⟨g.nonneg, n*m, hn.trans ?_⟩
  rw [mul_smul]
  exact nsmul_le_nsmul_right hm _

lemma Nano.mono_right (h : a ≪ₙ b) (g : b ≤ c) : a ≪ₙ c :=
  h.trans (.of_le g (h.nonneg.trans g))

lemma Pico.mono_left (h : a ≪ₚ b) (g : c ≤ a) : c ≪ₚ b :=
  ⟨fun n => (nsmul_le_nsmul_right g n).trans (h.bound n)⟩

lemma Nano.mono (h : a ≪ₙ b) (f : c ≤ a) (g : b ≤ d) : c ≪ₙ d :=
  (h.mono_left f).mono_right g

lemma Pico.mono (h : a ≪ₚ b) (f : c ≤ a) (g : b ≤ d) : c ≪ₚ d :=
  (h.mono_left f).mono_right g

lemma Nano.trans_pico (h : a ≪ₙ b) (g : b ≪ₚ c) : a ≪ₚ c := by
  obtain ⟨n, hn⟩ := h.bound
  refine ⟨fun m => (nsmul_le_nsmul_right hn m).trans ?_⟩
  rw [← mul_smul]
  exact g.bound _

lemma Nano.bound_pos (h : a ≪ₙ b) : ∃ n : ℕ, 0 < n ∧ a ≤ n • b := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨n+1, Nat.succ_pos _, hn.trans (nsmul_le_nsmul_left h.nonneg (Nat.le_succ _))⟩

-- Using finite suprema along an orbit to cancel a positive natural multiple.
private lemma cyclic_max (x : B) (n : ℕ) :
    ∃ m : B, 0 ≤ m ∧ m + x ≤ m ⊔ ((n+1) • x) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simpa only [Nat.zero_add, one_nsmul, zero_add] using le_sup_right (a := (0:B)) (b := x)
  | succ n ih =>
    obtain ⟨m, hm, he⟩ := ih
    refine ⟨m ⊔ ((n+1) • x), hm.trans le_sup_left, ?_⟩
    rw [sup_add, succ_nsmul x (n+1)]
    exact sup_le (he.trans le_sup_left) le_sup_right

private lemma by_multiple {n : ℕ} (hn : n ≠ 0) (h : n • a ≤ n • b) : a ≤ b := by
  obtain _|n := n
  · contradiction
  obtain ⟨m, hm, he⟩ := cyclic_max (a - b) n
  have g : (n+1) • (a-b) ≤ 0 := by rwa [smul_sub, sub_nonpos]
  rw [sup_eq_left.mpr (g.trans hm)] at he
  exact sub_nonpos.mp (by simpa using he)

lemma Pico.trans_nano (h : a ≪ₚ b) (g : b ≪ₙ c) : a ≪ₚ c := by
  obtain ⟨m, hm, hb⟩ := g.bound_pos
  refine ⟨fun n => by_multiple hm.ne' ?_⟩
  rw [← mul_smul]
  exact (h.bound _).trans hb

omit [IsOrderedAddMonoid B] in
lemma Pico.trans (h : a ≪ₚ b) (g : b ≪ₚ c) : a ≪ₚ c := h.mono_right g.le

instance : Trans (@Nano B _ _) Nano Nano := ⟨Nano.trans⟩
instance : Trans (@Pico B _ _) Nano Pico := ⟨Pico.trans_nano⟩
instance : Trans (@Nano B _ _) Pico Pico := ⟨Nano.trans_pico⟩
instance : Trans (@Pico B _ _) Pico Pico := ⟨Pico.trans⟩
instance : Trans (@Nano B _ _) (· ≤ ·) Nano := ⟨Nano.mono_right⟩
instance : Trans (@Pico B _ _) (· ≤ ·) Pico := ⟨Pico.mono_right⟩
instance : Trans (· ≤ ·) (@Nano B _ _) Nano := ⟨fun h g => g.mono_left h⟩
instance : Trans (· ≤ ·) (@Pico B _ _) Pico := ⟨fun h g => g.mono_left h⟩

lemma Nano.add_left (h : a ≪ₙ c) (g : b ≪ₙ c) : a + b ≪ₙ c := by
  obtain ⟨n, hn⟩ := h.bound
  obtain ⟨m, hm⟩ := g.bound
  refine ⟨h.nonneg, n+m, ?_⟩
  rw [add_smul]
  exact add_le_add hn hm

lemma Pico.add_left (h : a ≪ₚ c) (g : b ≪ₚ c) : a + b ≪ₚ c := by
  refine ⟨fun n => by_multiple (Nat.succ_ne_zero 1) ?_⟩
  rw [← mul_smul, smul_add, show (Nat.succ 1 : ℕ) • c = c + c from two_nsmul _]
  exact add_le_add (h.bound _) (g.bound _)

namespace Nano

lemma add (h : a ≪ₙ b) (g : c ≪ₙ d) : a + c ≪ₙ b + d :=
  (h.mono_right (le_add_of_nonneg_right g.nonneg)).add_left
    (g.mono_right (le_add_of_nonneg_left h.nonneg))

omit [IsOrderedAddMonoid B] in
lemma pos (h : |a| ≪ₙ b) : a ≪ₙ b := h.mono_left (le_abs_self _)

omit [IsOrderedAddMonoid B] in
lemma neg (h : |a| ≪ₙ b) : -a ≪ₙ b := h.mono_left (neg_le_abs _)

omit [IsOrderedAddMonoid B] in
lemma neg_abs (h : |a| ≪ₙ b) : |-a| ≪ₙ b := by rw [abs_neg]; exact h

lemma add_abs (h : |a| ≪ₙ c) (g : |b| ≪ₙ c) : |a + b| ≪ₙ c :=
  (h.add_left g).mono_left (abs_add_le ..)

lemma sub_left (h : a ≪ₙ c) (g : |b| ≪ₙ c) : a - b ≪ₙ c := by
  rw [sub_eq_add_neg]
  exact h.add_left g.neg

lemma sub_abs (h : |a| ≪ₙ c) (g : |b| ≪ₙ c) : |a - b| ≪ₙ c := by
  rw [sub_eq_add_neg]
  exact h.add_abs g.neg_abs

lemma max_left (h : a ≪ₙ c) (g : b ≪ₙ c) : max a b ≪ₙ c := by
  obtain ⟨m, hm⟩ := h.bound
  obtain ⟨n, hn⟩ := g.bound
  exact ⟨h.nonneg, max m n,
    sup_le (hm.trans (nsmul_le_nsmul_left h.nonneg (le_max_left ..)))
      (hn.trans (nsmul_le_nsmul_left h.nonneg (le_max_right ..)))⟩

lemma abs (h : a ≪ₙ c) (g : -a ≪ₙ c) : |a| ≪ₙ c := h.max_left g

end Nano

namespace Pico

lemma add (h : a ≪ₚ b) (g : c ≪ₚ d) : a + c ≪ₚ b + d :=
  (h.mono_right (le_add_of_nonneg_right g.nonneg)).add_left
    (g.mono_right (le_add_of_nonneg_left h.nonneg))

lemma pos (h : |a| ≪ₚ b) : a ≪ₚ b := h.mono_left (le_abs_self _)

lemma neg (h : |a| ≪ₚ b) : -a ≪ₚ b := h.mono_left (neg_le_abs _)

omit [IsOrderedAddMonoid B] in
lemma neg_abs (h : |a| ≪ₚ b) : |-a| ≪ₚ b := by rw [abs_neg]; exact h

lemma add_abs (h : |a| ≪ₚ c) (g : |b| ≪ₚ c) : |a + b| ≪ₚ c :=
  (h.add_left g).mono_left (abs_add_le ..)

lemma sub_left (h : a ≪ₚ c) (g : |b| ≪ₚ c) : a - b ≪ₚ c := by
  rw [sub_eq_add_neg]
  exact h.add_left g.neg

lemma sub_abs (h : |a| ≪ₚ c) (g : |b| ≪ₚ c) : |a - b| ≪ₚ c := by
  rw [sub_eq_add_neg]
  exact h.add_abs g.neg_abs

lemma max_zero (h : a ≪ₚ b) : max a 0 ≪ₚ b := by
  have e (n k : ℕ) : n • (a ⊔ 0) + k • a ≤ b := by
    induction n generalizing k with
    | zero => simpa using h.bound k
    | succ n ih =>
      rw [succ_nsmul, add_assoc, sup_add, add_sup, zero_add, ← succ_nsmul']
      exact sup_le (ih _) (ih _)
  exact ⟨fun n => by simpa using e n 0⟩

lemma max_left (h : a ≪ₚ c) (g : b ≪ₚ c) : max a b ≪ₚ c := by
  exact (h.max_zero.add_left g.max_zero).mono_left <| sup_le
    (le_sup_left.trans (le_add_of_nonneg_right le_sup_right))
    (le_sup_left.trans (le_add_of_nonneg_left le_sup_right))

lemma abs (h : a ≪ₚ c) (g : -a ≪ₚ c) : |a| ≪ₚ c := h.max_left g

end Pico

/-- Strict if right hand side is strictly positive. -/
lemma Pico.lt (h : a ≪ₚ b) (hb : 0 < b) : a < b := by
  refine lt_of_le_not_ge h.le fun e => ?_
  have f := h.bound 2
  rw [two_nsmul] at f
  exact (add_lt_add_right (hb.trans_le e) a).not_ge (by simpa using f.trans e)

lemma Pico.zero (h : a ≪ₚ a) : a = 0 :=
  h.nonneg.eq_or_lt.imp_left Eq.symm |>.resolve_right (fun e => (h.lt e).false)

lemma Pico.substantial (h : a ≪ₚ b) : b ≪ₙ b - a := by
  refine ⟨sub_nonneg.mpr h.le, 2, ?_⟩
  rw [smul_sub, le_sub_iff_add_le, two_nsmul b]
  exact add_le_add le_rfl (h.bound _)

lemma Pico.into (h : a ≪ₚ b) : a ≪ₚ b - a := h.trans_nano h.substantial

end Add

section Ring

variable {B : Type*} [CommRing B] [Lattice B] [IsOrderedRing B]
variable {a b c d : B}

private lemma abs_mul_bound_aux {x y : B}
    (h : x ≤ a) (h' : -x ≤ a) (g : y ≤ b) (g' : -y ≤ b) : x*y ≤ a*b := by
  apply by_multiple (Nat.succ_ne_zero 1)
  rw [← sub_nonneg, show Nat.succ 1 = 2 from rfl, two_nsmul, two_nsmul]
  have e : a*b+a*b - (x*y+x*y) = (a+x)*(b-y) + (a-x)*(b+y) := by ring
  rw [e]
  exact add_nonneg (mul_nonneg (by simpa using sub_nonneg.mpr h') (sub_nonneg.mpr g))
    (mul_nonneg (sub_nonneg.mpr h) (by simpa using sub_nonneg.mpr g'))

lemma abs_mul_bound (x y : B) : |x*y| ≤ |x| * |y| := by
  refine sup_le (abs_mul_bound_aux (le_abs_self _) (neg_le_abs _) (le_abs_self _) (neg_le_abs _)) ?_
  rw [← neg_mul]
  exact abs_mul_bound_aux (neg_le_abs _) (by rw [neg_neg]; exact le_abs_self _)
    (le_abs_self _) (neg_le_abs _)

/-- Multiply both sides by c (multiply on right). -/
lemma Nano.mul_right (h : a ≪ₙ b) (g : 0 ≤ c) : a * c ≪ₙ b * c := by
  obtain ⟨n, hn⟩ := h.bound
  refine ⟨mul_nonneg h.nonneg g, n, ?_⟩
  rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn g

lemma Pico.mul_right (h : a ≪ₚ b) (g : 0 ≤ c) : a * c ≪ₚ b * c := by
  refine ⟨fun n => ?_⟩
  rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.bound n) g

lemma Nano.mul_left (h : a ≪ₙ b) (g : 0 ≤ c) : c * a ≪ₙ c * b := by
  rw [mul_comm c, mul_comm c]
  exact h.mul_right g

lemma Nano.mul (h : a ≪ₙ b) (g : c ≪ₙ d) (hc : 0 ≤ c) : a * c ≪ₙ b * d :=
  (h.mul_right hc).trans (g.mul_left h.nonneg)

lemma Nano.mul' (h : a ≪ₙ b) (g : c ≪ₙ d) (ha : 0 ≤ a) : a * c ≪ₙ b * d :=
  (g.mul_left ha).trans (h.mul_right g.nonneg)

lemma Nano.mul_abs (h : |a| ≪ₙ b) (g : |c| ≪ₙ d) : |a * c| ≪ₙ b * d := by
  exact (h.mul g (abs_nonneg _)).mono_left (abs_mul_bound ..)

lemma Nano.mul_right_one (h : a ≪ₙ 1) (g : 0 ≤ b) : a * b ≪ₙ b := by
  simpa only [one_mul] using h.mul_right g

lemma Nano.mul_left_one (h : a ≪ₙ 1) (g : 0 ≤ b) : b * a ≪ₙ b := by
  simpa only [mul_one] using h.mul_left g

lemma Pico.mul_left (h : a ≪ₚ b) (g : 0 ≤ c) : c * a ≪ₚ c * b := by
  rw [mul_comm c, mul_comm c]
  exact h.mul_right g

lemma Pico.mul (h : a ≪ₚ b) (g : c ≪ₚ d) (hc : 0 ≤ c) : a * c ≪ₚ b * d :=
  (h.mul_right hc).trans (g.mul_left h.nonneg)

lemma Pico.mul' (h : a ≪ₚ b) (g : c ≪ₚ d) (ha : 0 ≤ a) : a * c ≪ₚ b * d :=
  (g.mul_left ha).trans (h.mul_right g.nonneg)

lemma Pico.mul_abs (h : |a| ≪ₚ b) (g : |c| ≪ₚ d) : |a * c| ≪ₚ b * d := by
  exact (h.mul g (abs_nonneg _)).mono_left (abs_mul_bound ..)

lemma Pico.mul_right_one (h : a ≪ₚ 1) (g : 0 ≤ b) : a * b ≪ₚ b := by
  simpa only [one_mul] using h.mul_right g

lemma Pico.mul_left_one (h : a ≪ₚ 1) (g : 0 ≤ b) : b * a ≪ₚ b := by
  simpa only [mul_one] using h.mul_left g

lemma Pico.mul_nano (h : a ≪ₚ b) (g : c ≪ₙ d) (hc : 0 ≤ c) : a * c ≪ₚ b * d :=
  (h.mul_right hc).trans_nano (g.mul_left h.nonneg)

lemma Nano.mul_pico (h : a ≪ₙ b) (g : c ≪ₚ d) (hc : 0 ≤ c) : a * c ≪ₚ b * d :=
  (h.mul_right hc).trans_pico (g.mul_left h.nonneg)

lemma Pico.mul_nano' (h : a ≪ₚ b) (g : c ≪ₙ d) (ha : 0 ≤ a) : a * c ≪ₚ b * d :=
  (g.mul_left ha).trans_pico (h.mul_right g.nonneg)

lemma Nano.mul_pico' (h : a ≪ₙ b) (g : c ≪ₚ d) (ha : 0 ≤ a) : a * c ≪ₚ b * d :=
  (g.mul_left ha).trans_nano (h.mul_right g.nonneg)

lemma Pico.mul_abs_nano (h : |a| ≪ₚ b) (g : |c| ≪ₙ d) : |a * c| ≪ₚ b * d := by
  exact (h.mul_nano g (abs_nonneg _)).mono_left (abs_mul_bound ..)

lemma Nano.mul_abs_pico (h : |a| ≪ₙ b) (g : |c| ≪ₚ d) : |a * c| ≪ₚ b * d := by
  exact (h.mul_pico g (abs_nonneg _)).mono_left (abs_mul_bound ..)

lemma nano_one : (1 : B) ≪ₙ 1 := .refl zero_le_one

lemma nano_nat (n : ℕ) : (n : B) ≪ₙ 1 :=
  ⟨zero_le_one, n, by simp [nsmul_eq_mul]⟩

end Ring

section Map

variable {A B F : Type*} [AddCommGroup A] [Lattice A] [AddCommGroup B] [Lattice B]
  [FunLike F A B] [AddMonoidHomClass F A B] {a b : A}

lemma Nano.map (h : a ≪ₙ b) (f : F) (hf : Monotone f) : f a ≪ₙ f b := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨by simpa using hf h.nonneg, n, by simpa using hf hn⟩

lemma Pico.map (h : a ≪ₚ b) (f : F) (hf : Monotone f) : f a ≪ₚ f b :=
  ⟨fun n => by simpa using hf (h.bound n)⟩

lemma Nano.map_abs (h : |a| ≪ₙ b) (f : F) (hf : Monotone f) : |f a| ≪ₙ f b := by
  refine (h.map f hf).mono_left (sup_le (hf (le_abs_self _)) ?_)
  simpa using hf (neg_le_abs a)

lemma Pico.map_abs [IsOrderedAddMonoid B] (h : |a| ≪ₚ b) (f : F) (hf : Monotone f) : |f a| ≪ₚ f b := by
  refine (h.map f hf).mono_left (sup_le (hf (le_abs_self _)) ?_)
  simpa using hf (neg_le_abs a)

end Map

section

variable {A : Type*} [AddCommGroup A] [LinearOrder A] {a b : A}

lemma Pico.of_not_nano (ha : 0 ≤ a) (h : ¬ b ≪ₙ a) : a ≪ₚ b :=
  ⟨fun n => le_of_not_ge (fun e => h ⟨ha,n,e⟩)⟩

lemma Nano.of_not_pico (hb : 0 ≤ b) (h : ¬ b ≪ₚ a) : a ≪ₙ b := by
  by_contra he
  exact h (.of_not_nano hb he)

lemma nano_arch [Archimedean A] (a : A) (hb : 0 < b) : a ≪ₙ b :=
  ⟨hb.le, Archimedean.arch a hb⟩

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
