module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.CohomSimplex
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
Alexander–Whitney product on simplex cochains.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex

variable {a b c : ℕ}

/-- Inclusion of initial vertices. -/
def front (h : a + b = c) (i : Fin (a+1)) : Fin (c+1) := ⟨i.val, by omega⟩

/-- Inclusion of terminal vertices. -/
def back (h : a + b = c) (i : Fin (b+1)) : Fin (c+1) := ⟨a + i.val, by omega⟩

@[simp] theorem front_val (h : a + b = c) (i : Fin (a+1)) :
    (front h i).val = i.val := rfl

@[simp] theorem back_val (h : a + b = c) (i : Fin (b+1)) :
    (back h i).val = a + i.val := rfl

@[simp] theorem front_zero (h : a + b = c) : front h 0 = 0 := rfl

@[simp] theorem back_last (h : a + b = c) : back h (.last _) = .last _ := by
  ext
  simp [h]

theorem front_last (h : a + b = c) : front h (.last _) = back h 0 := rfl

theorem back_zero (h : a + b = c) : back h 0 = front h (.last _) := rfl

theorem front_id : front (Nat.add_zero a) = id := rfl

theorem back_id : back (Nat.zero_add b) = id := by ext; simp

theorem front_front {d e f : ℕ} (h : d + b = c) (k : a + e = d)
    (u : e + b = f) :
    front h ∘ front k = front (show a + f = c by omega) := rfl

theorem front_back {d e f : ℕ} (h : d + b = c) (k : a + e = d)
    (u : e + b = f) :
    front h ∘ back k = back (show a + f = c by omega) ∘ front u := rfl

theorem back_back {d e f : ℕ} (h : a + b = c) (k : e + f = b)
    (u : a + e = d) :
    back h ∘ back k = back (show d + f = c by omega) := by
  ext
  simp [← u, Nat.add_assoc]

variable {A B C G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Alexander–Whitney product of homogeneous cochains. -/
def aw (p : A →+ B →+ C) (x : (Fin (a+1) → G) → A) (y : (Fin (b+1) → G) → B)
    (h : a + b = c) (v : Fin (c+1) → G) : C :=
  p (x (v ∘ front h)) (y (v ∘ back h))

variable (p : A →+ B →+ C)

theorem aw_pull {H : Type*} (x : (Fin (a+1) → G) → A) (y : (Fin (b+1) → G) → B)
    (h : a + b = c) (i : H → G) (v : Fin (c+1) → H) :
    aw p x y h (i ∘ v) =
      aw p (fun w => x (i ∘ w)) (fun w => y (i ∘ w)) h v := rfl

theorem aw_zero_left (x : (Fin 1 → G) → A) (y : (Fin (b+1) → G) → B)
    (v : Fin (b+1) → G) :
    aw p x y (Nat.zero_add b) v = p (x (fun _ => v 0)) (y v) := by
  have e : v ∘ front (Nat.zero_add b) = fun _ => v 0 :=
    funext fun i => by rw [show i = 0 by omega]; rfl
  rw [aw, e, back_id, Function.comp_id]

theorem aw_zero_right (x : (Fin (a+1) → G) → A) (y : (Fin 1 → G) → B)
    (v : Fin (a+1) → G) :
    aw p x y (Nat.add_zero a) v = p (x v) (y (fun _ => v (.last a))) := by
  have e : v ∘ back (Nat.add_zero a) = fun _ => v (.last a) :=
    funext fun i => by rw [show i = 0 by omega]; rfl
  rw [aw, e, front_id, Function.comp_id]

theorem aw_cons (x : (Fin (a+2) → G) → A) (y : (Fin (b+1) → G) → B)
    (h : a+1+b = c+1) (t : G) (v : Fin (c+1) → G) :
    aw p x y h (Fin.cons t v) =
      aw p (fun w => x (Fin.cons t w)) y (by omega : a+b=c) v := by
  have e : a + b = c := by omega
  have f : Fin.cons t v ∘ front h = Fin.cons t (v ∘ front e) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [show front h i.succ = (front e i).succ from rfl]
  have g : Fin.cons t v ∘ back h = v ∘ back e := by
    funext i
    have k : back h i = (back e i).succ := by ext; simp; omega
    simp [k]
  rw [aw, f, g, aw]

theorem δ_two (x : (Fin 1 → G) → A) (v : Fin 2 → G) :
    δ x v = x (fun _ => v 1) - x (fun _ => v 0) := by
  have e : v = Fin.cons (v 0) (fun _ => v 1) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [show i = 0 by omega]; simp
  have f : Fin.cons (v 0) Fin.elim0 = fun _ : Fin 1 => v 0 := by
    funext i
    rw [show i = 0 by omega]
    simp
  conv_lhs => rw [e, δ_cons, δ_base]
  rw [f]

private theorem aw_sub (x x' : (Fin (a+1) → G) → A) (y : (Fin (b+1) → G) → B)
    (h : a + b = c) (v : Fin (c+1) → G) :
    aw p (x - x') y h v = aw p x y h v - aw p x' y h v := by simp [aw]

/-- Leibniz rule. -/
theorem δ_aw (x : (Fin (a+1) → G) → A) (y : (Fin (b+1) → G) → B)
    (h : a + b = c) (v : Fin (c+2) → G) :
    δ (aw p x y h) v =
      aw p (δ x) y (by omega) v + ((-1 : ℤ)^a) • aw p x (δ y) (by omega) v := by
  induction a generalizing c with
  | zero =>
    obtain rfl : b = c := by omega
    obtain ⟨t, v, rfl⟩ : ∃ t w, v = Fin.cons t w :=
      ⟨_, _, (Fin.cons_self_tail v).symm⟩
    have e (w) : aw p x y h (Fin.cons t w) = p (x (fun _ => t)) (y (Fin.cons t w)) := by
      rw [aw_zero_left, Fin.cons_zero]
    rw [δ_cons, aw_zero_left, funext e,
      δ_map (p (x (fun _ => t))), pow_zero, one_smul, aw_cons,
      aw_zero_left, aw_zero_left, Fin.cons_zero, δ_two, δ_cons]
    simp
  | succ a ih =>
    obtain rfl : (a + b) + 1 = c := by omega
    obtain ⟨t, v, rfl⟩ : ∃ t w, v = Fin.cons t w :=
      ⟨_, _, (Fin.cons_self_tail v).symm⟩
    have e : (fun w => δ x (Fin.cons t w)) = x - δ (fun u => x (Fin.cons t u)) :=
      funext (δ_cons x t)
    rw [δ_cons, funext (aw_cons p x y h t), ih, aw_cons p (δ x), e,
      aw_sub, aw_cons, pow_succ, mul_neg_one, neg_smul]
    rw [← sub_sub, ← sub_eq_add_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex
