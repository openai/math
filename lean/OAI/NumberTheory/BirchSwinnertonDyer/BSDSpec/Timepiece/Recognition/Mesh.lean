module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Discrete multiplicative filtrations

A small calculus used across different objects (coefficient arrays, Laurent series,
ultrametric fields). In particular: convergence, solving by successive corrections,
strong shift (an element and its inverse realize the two opposite bounds).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function

namespace BSDSpec.Timepiece.Recognition

/-- Separated exhaustive multiplicative ℤ-filtration on a ring. -/
structure Mesh (A : Type*) [Ring A] where
  ge : ℤ → A → Prop
  down {i j x} : ge i x → j ≤ i → ge j x
  zero (i) : ge i 0
  sub {i x y} : ge i x → ge i y → ge i (x - y)
  one : ge 0 1
  mul {i j x y} : ge i x → ge j y → ge (i + j) (x * y)
  separate {x} : (∀ i, ge i x) → x = 0
  exhaustive (x) : ∃ i, ge i x

namespace Mesh

variable {A B I : Type*} [Ring A] [Ring B] (M : Mesh A) (N : Mesh B)
  {x y z : A} {i j : ℤ}

theorem neg (hx : M.ge i x) : M.ge i (-x) :=
  zero_sub x ▸ M.sub (M.zero i) hx

theorem add (hx : M.ge i x) (hy : M.ge i y) : M.ge i (x + y) :=
  sub_neg_eq_add x y ▸ M.sub hx (M.neg hy)

theorem pow (hx : M.ge i x) (n : ℕ) : M.ge (i * n) (x ^ n) := by
  induction n with
  | zero => simpa using M.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact M.mul ih hx

theorem sum {s : Finset I} {f : I → A} (h : ∀ k ∈ s, M.ge i (f k)) :
    M.ge i (∑ k ∈ s, f k) := Finset.sum_induction _ _ (fun _ _ => M.add) (M.zero _) h

theorem natCast (n : ℕ) : M.ge 0 n := by
  induction n with
  | zero => simpa using M.zero 0
  | succ n ih => simpa using M.add ih M.one

theorem eq (h : ∀ i, M.ge i (x - y)) : x = y := sub_eq_zero.mp (M.separate h)

theorem symm (h : M.ge i (x - y)) : M.ge i (y - x) := neg_sub x y ▸ M.neg h

theorem trans (h : M.ge i (x - y)) (k : M.ge i (y - z)) : M.ge i (x - z) :=
  sub_add_sub_cancel x y z ▸ M.add h k

theorem restore (h : M.ge i (x - y)) (k : M.ge i y) : M.ge i x := sub_add_cancel x y ▸ M.add h k

/-- Unit with exact shift `i`. -/
def Strong (i : ℤ) (x : A) : Prop :=
  M.ge i x ∧ ∃ y, M.ge (-i) y ∧ x * y = 1 ∧ y * x = 1

theorem strong_one : M.Strong 0 1 := ⟨M.one, 1, by simpa using M.one, one_mul _, one_mul _⟩

namespace Strong
variable {M}

theorem unit (h : M.Strong i x) : IsUnit x :=
  let ⟨y, _, h₁, h₂⟩ := h.2
  ⟨⟨x, y, h₁, h₂⟩, rfl⟩

theorem inv (h : M.Strong i x) (hy : x * y = 1) : M.Strong (-i) y := by
  obtain ⟨hx, z, hz, ht, hu⟩ := h
  obtain rfl : z = y := left_inv_eq_right_inv hu hy
  exact ⟨hz, _, (neg_neg i).symm ▸ hx, hu, ht⟩

theorem mul (hx : M.Strong i x) (hy : M.Strong j y) : M.Strong (i + j) (x * y) := by
  obtain ⟨hx, x', hx', e, e'⟩ := hx
  obtain ⟨hy, y', hy', f, f'⟩ := hy
  refine ⟨M.mul hx hy, y' * x', ?_, ?_, ?_⟩
  · rw [neg_add_rev]; exact M.mul hy' hx'
  · rw [mul_assoc, ← mul_assoc y, f, one_mul, e]
  · rw [mul_assoc, ← mul_assoc x', e', one_mul, f']

theorem neg (hx : M.Strong i x) : M.Strong i (-x) :=
  let ⟨h, y, k, a, b⟩ := hx
  ⟨M.neg h, -y, M.neg k, by simpa, by simpa⟩

theorem cancel_left (hx : M.Strong i x) (h : M.Strong j (x * y)) : M.Strong (j - i) y := by
  obtain ⟨z, -, e, e'⟩ := hx.2
  simpa [← mul_assoc, e', sub_eq_neg_add] using (hx.inv e).mul h

theorem pow (hx : M.Strong i x) (n : ℕ) : M.Strong (i * n) (x ^ n) := by
  induction n with
  | zero => simpa using M.strong_one
  | succ n ih => simpa [pow_succ, mul_add] using ih.mul hx

theorem zpow {u : Aˣ} (h : M.Strong i u) (n : ℤ) : M.Strong (i * n) ↑(u ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, mul_neg, zpow_neg, zpow_natCast]
    apply inv _ (Units.mul_inv (u ^ (n + 1)))
    simpa using h.pow (n + 1)

theorem left (hx : M.Strong i x) (h : M.ge (i + j) (x * y)) : M.ge j y := by
  obtain ⟨z, hz, -, e⟩ := hx.2
  simpa [← mul_assoc, e] using M.mul hz h

theorem right (hy : M.Strong j y) (h : M.ge (i + j) (x * y)) : M.ge i x := by
  obtain ⟨z, hz, e, -⟩ := hy.2
  simpa [mul_assoc, e] using M.mul h hz

end Strong

/-! ### Convergence -/

def Lim (u : ℕ → A) (x : A) : Prop := ∀ i, ∀ᶠ n in atTop, M.ge i (u n - x)

def Complete : Prop :=
  ∀ u : ℕ → A, (∀ i, ∀ᶠ n in atTop, M.ge i (u (n + 1) - u n)) → ∃ x, M.Lim u x

variable {u v : ℕ → A}

theorem const (x : A) : M.Lim (fun _ => x) x := fun i =>
  .of_forall fun _ => by simpa using M.zero i

namespace Lim
variable {M}

theorem unique (hx : M.Lim u x) (hy : M.Lim u y) : x = y := M.eq fun i =>
  let ⟨_, fx, fy⟩ := ((hx i).and (hy i)).exists
  M.trans (M.symm fx) fy

theorem ge (hx : M.Lim u x) (h : ∀ᶠ n in atTop, M.ge i (u n)) : M.ge i x :=
  let ⟨_, f, g⟩ := ((hx i).and h).exists
  M.restore (M.symm f) g

theorem of_ge (hx : M.Lim u x) (h : M.ge i x) : ∀ᶠ n in atTop, M.ge i (u n) :=
  (hx i).mono fun _ f => M.restore f h

theorem congr (hx : M.Lim u x) (h : ∀ n, u n = v n) : M.Lim v x := funext h ▸ hx

theorem eq (hx : M.Lim u x) (hy : M.Lim v y) (h : ∀ n, u n = v n) : x = y :=
  (hx.congr h).unique hy

theorem add (hx : M.Lim u x) (hy : M.Lim v y) : M.Lim (fun n => u n + v n) (x + y) :=
  fun i => ((hx i).and (hy i)).mono fun _ h => by rw [add_sub_add_comm]; exact M.add h.1 h.2

theorem sub (hx : M.Lim u x) (hy : M.Lim v y) : M.Lim (fun n => u n - v n) (x - y) :=
  fun i => ((hx i).and (hy i)).mono fun _ h => by rw [sub_sub_sub_comm]; exact M.sub h.1 h.2

theorem mul (hx : M.Lim u x) (hy : M.Lim v y) : M.Lim (fun n => u n * v n) (x * y) := by
  obtain ⟨i, hi⟩ := M.exhaustive x
  obtain ⟨j, hj⟩ := M.exhaustive y
  intro k
  filter_upwards [hx.of_ge hi, hx (k - j), hy (-i + k)] with n f g h
  have e := M.mul f h
  rw [add_neg_cancel_left, mul_sub] at e
  have e' := M.mul g hj
  rw [sub_add_cancel, sub_mul] at e'
  exact M.trans e e'

theorem pow (hx : M.Lim u x) (k : ℕ) : M.Lim (fun n => u n ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using M.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hx

theorem succ (hx : M.Lim u x) : M.Lim (fun n => u (n + 1)) x :=
  fun i => (tendsto_add_atTop_nat 1).eventually (hx i)

theorem map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (hx : M.Lim u x) (f : F)
    (hc : ∀ j, ∃ i, ∀ z, M.ge i z → N.ge j (f z)) : N.Lim (fun n => f (u n)) (f x) := by
  intro j
  obtain ⟨i, hi⟩ := hc j
  filter_upwards [hx i] with n hn
  rw [← map_sub]
  exact hi _ hn

end Lim

theorem lim_zero : M.Lim u 0 ↔ ∀ i, ∀ᶠ n in atTop, M.ge i (u n) := by
  simp only [Lim, sub_zero]

theorem lim_succ : M.Lim (fun n => u (n + 1)) x ↔ M.Lim u x := by
  refine ⟨fun h i => ?_, Lim.succ⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h i)
  refine eventually_atTop.mpr ⟨n + 1, ?_⟩
  rintro (_|k) hk
  · omega
  · exact hn k (by omega)

theorem gap {m n : ℕ} (h : ∀ k ≥ m, M.ge i (u (k + 1) - u k)) (hn : m ≤ n) :
    M.ge i (u n - u m) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using M.zero i
  | succ k hk ih => exact M.trans (h k hk) ih

theorem Lim.gap {M : Mesh A} (hx : M.Lim u x) {m : ℕ} (h : ∀ k ≥ m, M.ge i (u (k + 1) - u k)) :
    M.ge i (u m - x) := by
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and (hx i)).exists
  exact M.trans (M.symm (M.gap h hn)) hn'

/-- Lift by successive corrections in a complete ring. -/
theorem Complete.solve {M : Mesh A} (hc : M.Complete) {N : Mesh B}
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F)
    (hf : ∀ j, ∃ i, ∀ z, M.ge i z → N.ge j (f z))
    (g : ℤ → ℤ) (mono : Monotone g) (high : ∀ i, ∃ j, i ≤ g j)
    (lift : ∀ j b, N.ge j b → ∃ a, M.ge (g j) a ∧ N.ge (j + 1) (b - f a))
    {j : ℤ} {b : B} (hb : N.ge j b) : ∃ a, M.ge (g j) a ∧ f a = b := by
  let Stage (n : ℕ) := {a // N.ge (j + n) (b - f a)}
  have step (n : ℕ) (a : Stage n) :
      ∃ a' : Stage (n + 1), M.ge (g (j + n)) (a'.val - a.val) := by
    obtain ⟨d, hd, hd'⟩ := lift _ _ a.2
    refine ⟨⟨a.1 + d, ?_⟩, ?_⟩
    · simpa [sub_sub, add_assoc] using hd'
    · simpa
  choose v hv using step
  let seq (n : ℕ) : Stage n := Nat.rec ⟨0, by simpa⟩ v n
  let t (n : ℕ) := (seq n).val
  have ht (n : ℕ) : M.ge (g (j + n)) (t (n + 1) - t n) := hv _ (seq n)
  have ht' i : ∀ᶠ n in atTop, M.ge i (t (n + 1) - t n) := by
    obtain ⟨k, hk⟩ := high i
    filter_upwards [eventually_ge_atTop (k - j).toNat] with n hn
    exact M.down (ht n) (hk.trans (mono (by omega)))
  obtain ⟨a, ha⟩ := hc t ht'
  refine ⟨a, ?_, (ha.map N f hf).unique fun k => ?_⟩
  · have h : M.ge (g j) (t 0 - a) := ha.gap fun n _ => M.down (ht n) (mono (by omega))
    exact M.restore (M.symm h) (M.zero _)
  · filter_upwards [eventually_ge_atTop (k - j).toNat] with n hn
    exact N.symm (N.down (seq n).2 (by omega))

/-! ### Finite product -/

variable (I) [Finite I]

def pi : Mesh (I → A) where
  ge i x := ∀ k, M.ge i (x k)
  down h e k := M.down (h k) e
  zero _ _ := M.zero _
  one _ := M.one
  sub h g k := M.sub (h k) (g k)
  mul h g k := M.mul (h k) (g k)
  separate h := funext fun k => M.separate fun i => h i k
  exhaustive x := by
    have : ∀ᶠ i in atBot, ∀ k, M.ge i (x k) := by
      apply eventually_all.mpr
      intro k
      obtain ⟨j, hj⟩ := M.exhaustive (x k)
      filter_upwards [eventually_le_atBot j] with i hi
      exact M.down hj hi
    exact this.exists

theorem Complete.pi {M : Mesh A} (hc : M.Complete) : (M.pi I).Complete := by
  intro u hu
  have step (k : I) := hc (fun n => u n k) (fun i => (hu i).mono fun _ h => h k)
  choose x hx using step
  exact ⟨x, fun i => eventually_all.mpr fun k => hx k i⟩

end Mesh

theorem Mesh.strong_prod {A I : Type*} [CommRing A] (M : Mesh A)
    {s : Finset I} {x : I → A} {w : I → ℤ}
    (h : ∀ i ∈ s, M.Strong (w i) (x i)) :
    M.Strong (∑ i ∈ s, w i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.strong_one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
