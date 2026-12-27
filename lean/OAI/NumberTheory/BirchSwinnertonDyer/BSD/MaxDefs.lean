module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
import Mathlib.Tactic.Positivity

/-!
# Systems with maximal height

Here maximality is of feasible **bounds** (so it points toward *lower*
prices). We axiomatize directly the resulting witness formula with one
auxiliary tensor, and tensor additivity; we also require all tests free.
These assumptions are convenient when preserving maximal heights by a
change of system.

The extension theorem proves these are legitimate requirements: starting
with a family of bounds closed under tensoring and containing tests at
zero, it suffices for these bounds to cover all finite-place demands on
tests. In particular no a priori closure under direct sums is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.H2
open CAT

variable {P : Places} {G : Rig} {A B C : G}

namespace System

variable (S : System P G)

theorem monotone_R (v : P) (A : G) : Monotone (S.R v (A:=A)) :=
  Raw.monotone_of_blk _ (S.R_act v) (S.R_blk v) _

def solar (A : G) (v : P) : Solar (S.gen.pt A) ((S.loc v).pt A) where
  toFun := S.R v
  monotone' := S.monotone_R v _
  shift' := S.R_shift v
  norm' := S.norm_R v
  dist_le' := S.dist_R v

@[simp] theorem solar_apply (v : P) (x : S.gen.pt A) : S.solar A v x = S.R v x := rfl

@[simp] theorem R_tenPow (v : P) (x : S.gen.pt A) (n : ℕ) :
    S.R v (tenPow x n) = tenPow (S.R v x) n :=
  map_tenPow _ (S.R_zero v _) (S.R_ten v) ..

@[simp] theorem R_test (v : P) (m : Test A) :
    S.R v (m.eval S.gen) = m.eval (S.loc v) := by
  induction m <;> simp [*]

/-- Finite-place demand, usually with second argument a test. -/
def Q (T : Finset P) (x y : S.gen.pt A) : ℝ :=
  ∑ v ∈ T, P.weight v * (S.solar A v).defect x y

theorem Q_nonneg (T : Finset P) (x y : S.gen.pt A) : 0 ≤ S.Q T x y :=
  Finset.sum_nonneg fun v _ =>
    mul_nonneg (P.pos v).le ((S.solar A v).defect_nonneg ..)

@[simp] theorem Q_empty (x y : S.gen.pt A) : S.Q ∅ x y = 0 := Finset.sum_empty

@[simp] theorem Q_singleton (v : P) (x y : S.gen.pt A) :
    S.Q {v} x y = P.weight v * (S.solar A v).defect x y :=
  Finset.sum_singleton ..

/-- Any such bounds admit extension by some maximal height. -/
structure Admissible (L : ∀ {A}, S.gen.pt A → ℝ → Prop) : Prop where
  test {A : G} (m : Test A) : L (m.eval S.gen) 0
  ten {A B : G} {x : S.gen.pt A} {y : S.gen.pt B} {a b} :
    L x a → L y b → L (x ⊗ₛ y) (a+b)
  bound {A : G} {x : S.gen.pt A} {a} : L x a → ∀ T (m : Test A), S.Q T x (m.eval S.gen) ≤ a

structure Maximal (h : ∀ {A}, S.gen.pt A → WithTop ℝ) : Prop where
  test {A : G} (m : Test A) : h (m.eval S.gen) = 0
  act {A B : G} (e : A ≅ B) (x) : h (e ◃ x) = h x
  ten {A B : G} (x : S.gen.pt A) (y : S.gen.pt B) : h (x ⊗ₛ y) = h x + h y
  bound (T) {A : G} (x : S.gen.pt A) (m : Test A) : ↑(S.Q T x (m.eval S.gen)) ≤ h x
  witness {A : G} {x : S.gen.pt A} {a : ℝ} : ↑a < h x →
    ∃ k : ℕ, k ≠ 0 ∧ ∃ (B : G) (y : S.gen.pt B) (b : ℝ), h y ≤ ↑b ∧
      ∃ (T : Finset P) (m : Test (tPow A k ⊗ B)),
        k * a + b < S.Q T (tenPow x k ⊗ₛ y) (m.eval S.gen)

end System

structure HSystem (P : Places) (G : Rig) extends System P G where
  h {A : G} : gen.pt A → WithTop ℝ
  maximal : toSystem.Maximal h

namespace HSystem

variable (S : HSystem P G)

@[simp] theorem h_test (m : Test A) : S.h (m.eval S.gen) = 0 := S.maximal.test _

@[simp] theorem h_zero (A : G) : S.h (0 : S.gen.pt A) = 0 := S.h_test (.zero A)

@[simp] theorem h_act (e : A ≅ B) (x) : S.h (e ◃ x) = S.h x :=
  S.maximal.act e x

@[simp] theorem h_ten (x : S.gen.pt A) (y : S.gen.pt B) :
    S.h (x ⊗ₛ y) = S.h x + S.h y :=
  S.maximal.ten ..

@[simp] theorem h_tenPow (x : S.gen.pt A) (n : ℕ) :
    S.h (tenPow x n) = (n : ℝ≥0) • S.h x := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih => rw [tenPow_succ,h_ten,ih,Nat.cast_succ,add_smul,one_smul]

@[simp] theorem h_shift (t : ℝ) (x : S.gen.pt A) : S.h (shift t x) = S.h x := by
  let m : Test (𝟙_ G) := .shift t (.zero _)
  have e : λ_ A ◃ (m.eval S.gen ⊗ₛ x) = shift t x := by
    unfold m
    rw [Test.eval_shift, Test.eval_zero, Raw.shift_ten, Raw.act_shift, Raw.act_leftUnitor]
  rw [← e,h_act,h_ten,h_test,zero_add]

theorem h_nonneg (x : S.gen.pt A) : 0 ≤ S.h x := by
  simpa using S.maximal.bound ∅ x (.zero A)

theorem defect_test_le (v : P) {x : S.gen.pt A} {a : ℝ} (ha : S.h x ≤ ↑a) (m : Test A) :
    (S.solar A v).defect x (m.eval S.gen) ≤ a / P.weight v := by
  rw [le_div_iff₀' (P.pos v), ← S.toSystem.Q_singleton, ← WithTop.coe_le_coe]
  exact (S.maximal.bound ..).trans ha

theorem admissible : S.Admissible (fun x a => S.h x ≤ ↑a) where
  test m := by rw [h_test,WithTop.coe_zero]
  ten ha hb := by rw [h_ten,WithTop.coe_add]; exact add_le_add ha hb
  bound ha T m := WithTop.coe_le_coe.mp ((S.maximal.bound ..).trans ha)

/-- Largest possible bounds among admissible extensions of its finite upper
bounds. We spell out just the assumptions used. -/
theorem minimal_bounds (L : ∀ {A}, S.gen.pt A → ℝ → Prop)
    (contains : ∀ {A} {x : S.gen.pt A} {a : ℝ}, S.h x ≤ ↑a → L x a)
    (ten : ∀ {A B} {x : S.gen.pt A} {y : S.gen.pt B} {a b},
      L x a → L y b → L (x ⊗ₛ y) (a+b))
    (bound : ∀ {A} {x : S.gen.pt A} {a}, L x a → ∀ T (m : Test A),
      S.Q T x (m.eval S.gen) ≤ a)
    {x : S.gen.pt A} {a} (hx : L x a) : S.h x ≤ ↑a := by
  by_contra! e
  obtain ⟨k,_,B,y,b,hy,T,m,h⟩ := S.maximal.witness e
  have p (n : ℕ) : L (tenPow x n) (n*a) := by
    induction n with
    | zero => apply contains; simp [tenPow_zero]
    | succ n ih => rw [tenPow_succ,Nat.cast_succ,add_mul,one_mul]; exact ten ih hx
  exact h.not_ge (bound (ten (p k) (contains hy)) T m)

theorem minimal_scaled (c : ℝ≥0) (hc : c ≠ 0)
    (k : ∀ {A}, S.gen.pt A → WithTop ℝ)
    (le : ∀ {A} (x : S.gen.pt A), k x ≤ c • S.h x)
    (ten : ∀ {A B} (x : S.gen.pt A) (y : S.gen.pt B),
      k (x ⊗ₛ y) ≤ k x + k y)
    (bound : ∀ T {A} (x : S.gen.pt A) (m : Test A),
      c • (↑(S.Q T x (m.eval S.gen)) : WithTop ℝ) ≤ k x)
    (x : S.gen.pt A) : k x = c • S.h x := by
  refine le_antisymm (le x) ?_
  suffices S.h x ≤ c⁻¹ • k x by
    have z := Cost.smul_le this c
    rwa [← mul_smul,mul_inv_cancel₀ hc,one_smul] at z
  refine Cost.upper fun a ha =>
    S.minimal_bounds (fun x a => k x ≤ c • (↑a : WithTop ℝ))
      (fun h => (le _).trans (Cost.smul_le h c))
      (fun hx hy => (ten ..).trans (by
        rw [WithTop.coe_add,smul_add]
        exact add_le_add hx hy))
      (fun h T m => WithTop.coe_le_coe.mp ((Cost.smul_le_iff hc).mp ((bound ..).trans h))) ?_
  rw [← ha,← mul_smul,mul_inv_cancel₀ hc,one_smul]

theorem minimal
    (k : ∀ {A}, S.gen.pt A → WithTop ℝ)
    (le : ∀ {A} (x : S.gen.pt A), k x ≤ S.h x)
    (ten : ∀ {A B} (x : S.gen.pt A) (y : S.gen.pt B),
      k (x ⊗ₛ y) ≤ k x + k y)
    (bound : ∀ T {A} (x : S.gen.pt A) (m : Test A),
      ↑(S.Q T x (m.eval S.gen)) ≤ k x)
    (x : S.gen.pt A) : k x = S.h x := by
  simpa using S.minimal_scaled 1 one_ne_zero k (by simp only [one_smul]; exact le)
    ten (by simpa using bound) x

end HSystem

/-! ## Nonnegative shares of block cost -/

/-- `share` as nonnegative real, for multiplying costs. -/
def shareN (A B : G) : ℝ≥0 := ⟨share A B, (share_pos ..).le⟩

@[simp] theorem coe_shareN (A B : G) : (shareN A B : ℝ) = share A B := rfl

theorem shareN_pos (A B : G) : 0 < shareN A B := share_pos ..

@[simp] theorem shareN_ne (A B : G) : shareN A B ≠ 0 := (shareN_pos ..).ne'

@[simp] theorem add_shareN (A B : G) : shareN A B + shareN B A = 1 := by
  ext
  simp

@[simp] theorem shareN_self (A : G) : shareN A A = 1 / 2 := by
  ext
  simp

@[simp] theorem shareN_tensor_right (A B C : G) : shareN (A ⊗ C) (B ⊗ C) = shareN A B := by
  ext
  simp

@[simp] theorem shareN_tensor_left (A B C : G) : shareN (C ⊗ A) (C ⊗ B) = shareN A B := by
  ext
  simp

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.cnt_shareN (s : SumFrame A B C) :
    cnt C * shareN A B = cnt A := by
  ext
  simpa [wt] using s.wt_share

theorem Cost.shareN_top (A B : G) (x y : WithTop ℝ) :
    shareN A B • x + shareN B A • y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  simp [Cost.smul_eq_top]

namespace System
variable (S : System P G) (T : Finset P)

theorem Q_mono {T T' : Finset P} (h : T ⊆ T') (x y : S.gen.pt A) :
    S.Q T x y ≤ S.Q T' x y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ =>
    mul_nonneg (P.pos v).le ((S.solar A v).defect_nonneg ..)

@[simp] theorem Q_shift_left (t : ℝ) (x y : S.gen.pt A) :
    S.Q T (shift t x) y = S.Q T x y := by simp [Q]

@[simp] theorem Q_shift_right (t : ℝ) (x y : S.gen.pt A) :
    S.Q T x (shift t y) = S.Q T x y := by simp [Q]

theorem Q_scale {t : ℝ} (ht : 0 ≤ t) (x y : S.gen.pt A) :
    S.Q T (scale t x) y = t * S.Q T x y := by
  simp only [Q, Solar.defect_scale _ ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

@[simp] theorem Q_self (x : S.gen.pt A) : S.Q T x x = 0 := by simp [Q]

@[simp] theorem Q_zero_left (y : S.gen.pt A) : S.Q T 0 y = 0 := by simp [Q]

@[simp] theorem Q_zero_right (x : S.gen.pt A) : S.Q T x 0 = 0 := by simp [Q]

theorem Q_diff (x y m : S.gen.pt A) :
    S.Q T x m - S.Q T y m ≤ (∑ v ∈ T, P.weight v) * (2 * dist x y * dist 0 m) := by
  unfold Q
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_sub,Solar.defect,Solar.defect]
  apply mul_le_mul_of_nonneg_left _ (P.pos v).le
  have h := (abs_le.mp ((S.solar A v).J_sub_left x y ((S.solar A v) m))).2
  rw [Solar.norm] at h
  have h' := (abs_le.mp ((Solar.id _).J_sub_left x y m)).1
  rw [Solar.id_J,Solar.id_J] at h'
  linarith only [h,h']

@[fun_prop] theorem Q_continuous {α : Type*} [TopologicalSpace α] {x y : α → S.gen.pt A}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => S.Q T (x i) (y i)) := by
  unfold Q Solar.defect
  fun_prop

end System
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
