module

public import OAI.Geometry.Langlands.EF.Shrink.Net
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Finprod
import OAI.Geometry.Langlands.EF.Shrink.NetLemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Wire assignment totals

Elementary Fubini and padding for finite totals over wire messages.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Fuse

open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

def total (w : A → ℕ) (F : (A → Wire) → ℤ) : ℤ :=
  ∑ᶠ x : ∀ a, Fin (w a) → Bool, F (msg x)

theorem total_eq [DecidableEq A] (w : A → ℕ) (F : (A → Wire) → ℤ) :
    total w F = ∑ x : ∀ a, Fin (w a) → Bool, F (msg x) :=
  finsum_eq_sum_of_fintype _

/-- Fubini. -/
theorem total_sum (w : A ⊕ B → ℕ) (F : (A ⊕ B → Wire) → ℤ) :
    total w F = total (fun a => w (.inl a)) fun y =>
      total (fun b => w (.inr b)) fun z => F (Sum.elim y z) := by
  simp only [total_eq]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumPiEquivProdPi _) _ _ fun x => congrArg F ?_
  funext t
  cases t <;> rfl

/-- Total of independent factors (sigma-indexed wires). -/
theorem total_sigma {S : A → Type} [∀ a, Fintype (S a)]
    (w : (Σ a, S a) → ℕ) (F : ∀ a, (S a → Wire) → ℤ) :
    total w (fun x => ∏ a, F a (fun i => x ⟨a, i⟩)) =
      ∏ a, total (fun i => w ⟨a, i⟩) (F a) := by
  simp only [total_eq]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry (fun a i => Fin (w ⟨a, i⟩) → Bool)) _ _ fun _ => rfl

theorem total_prod (w : A × B → ℕ) (F : A → (B → Wire) → ℤ) :
    total w (fun x => ∏ a, F a (fun b => x (a, b))) =
      ∏ a, total (fun b => w (a, b)) (F a) := by
  let e : (∀ i, Fin (w i) → Bool) ≃ (∀ a b, Fin (w (a, b)) → Bool) :=
    ⟨fun x a b => x (a, b), fun y i => y i.1 i.2, fun _ => rfl, fun _ => rfl⟩
  simp only [total_eq]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem total_mul (w : A → ℕ) (c : ℤ) (F : (A → Wire) → ℤ) :
    total w (fun x => c * F x) = c * total w F :=
  by rw [total_eq, total_eq, Finset.mul_sum]

open Function

/-- Padding by extra slots of width zero. Compare `contract_padding`. -/
theorem total_pad (w : A → ℕ) (v : B → ℕ)
    (i : A → B) (hi : Injective i)
    (hw : ∀ a, v (i a) = w a)
    (hv : ∀ b ∉ Set.range i, v b = 0)
    (F : (A → Wire) → ℤ) (H : (B → Wire) → ℤ)
    (h : ∀ x, H x = F (x ∘ i)) :
    total v H = total w F := by
  obtain rfl : w = v ∘ i := (funext hw).symm
  let f (x : ∀ b, Fin (v b) → Bool) (a) := x (i a)
  have hf : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, card_msg, card_msg]
    constructor
    · intro x y e
      funext b
      by_cases hb : b ∈ Set.range i
      · obtain ⟨a, rfl⟩ := hb
        exact congrFun e a
      · funext j
        exact Fin.elim0 (Fin.cast (hv b hb) j)
    · rw [Fintype.sum_of_injective i hi (fun a => v (i a)) v hv (fun _ => rfl)]
  rw [total_eq, total_eq]
  exact Fintype.sum_bijective f hf _ _ fun x => h (msg x)

open Finset

/-- Bound by total width. -/
theorem abs_total {w : A → ℕ} {F : (A → Wire) → ℤ}
    (h : ∀ x, |F x| ≤ 1) : |total w F| ≤ 2 ^ (∑ a, w a) := by
  rw [total_eq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => h _).trans ?_)
  rw [sum_const, card_univ, card_msg]
  simp

theorem contract_total {d : ℕ} (p : A × Fin d → A × Fin d) (w : A × Fin d → ℕ)
    (t : A → Table d) :
    contract p w t = total w fun x =>
      ∏ a, t a (fun i => x (a, i)) (fun i => x (p (a, i))) := by
  rw [total_eq]
  rfl

/-! ### Pooling factors by fibers -/

def pool (i : A → B) (b : B) (f : A → ℤ) : ℤ :=
  ∏ a : {a // i a = b}, f a.val

omit [Fintype B] in
theorem pool_congr {A' B' : Type} [Fintype A']
    {i : A → B} {i' : A' → B'} {b : B} {b' : B'}
    (e : {a // i a = b} ≃ {a' // i' a' = b'})
    {f : A → ℤ} {f' : A' → ℤ}
    (h : ∀ a, f a.val = f' (e a).val) :
    pool i b f = pool i' b' f' :=
  Fintype.prod_equiv e _ _ h

theorem pooled (i : A → B) (f : B → A → ℤ) :
    ∏ b, pool i b (f b) = ∏ a, f (i a) a := by
  unfold pool
  rw [← Fintype.prod_sigma']
  refine Fintype.prod_equiv (Equiv.sigmaFiberEquiv i) _ _ ?_
  rintro ⟨b, a, rfl⟩
  rfl

theorem abs_prod_one {f : A → ℤ} (h : ∀ a, |f a| ≤ 1) :
    |∏ a, f a| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a _ => h a)

omit [Fintype B] in
theorem abs_pool {i : A → B} {b : B} {f : A → ℤ} (h : ∀ a, |f a| ≤ 1) :
    |pool i b f| ≤ 1 :=
  abs_prod_one (fun a => h a.val)

theorem abs_mul_one {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

end Fuse

end OAI.Geometry.Langlands.EF.Shrink
