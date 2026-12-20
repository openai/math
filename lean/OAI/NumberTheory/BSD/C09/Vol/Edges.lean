module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Basic.Real.Basic

/-! # Edge data

Throughout C09, the first argument in `P i j` indexes the source,
the second the target (i → j). Reversal replaces the datum by
its star. We disallow loops by setting the diagonal zero.
Use e.g. `WGraph ι` for wave sums (`Vol/Numerics.lean`).

Independent of the category.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C09

/-- Labelled directed edges (up to reversal). -/
structure Edges (ι α : Type) [Zero α] [Star α] where
  edge : ι → ι → α
  diag (i) : edge i i = 0
  rev (i j) : star (edge i j) = edge j i

namespace Edges

variable {ι κ σ α β : Type}

section

variable [Zero α] [Star α]

instance : CoeFun (Edges ι α) (fun _ => ι → ι → α) := ⟨edge⟩

@[ext] theorem ext {P Q : Edges ι α} (h : ∀ i j, P i j = Q i j) : P = Q := by
  have h : P.edge = Q.edge := funext fun i => funext (h i)
  cases P
  cases Q
  cases h
  rfl

instance [Subsingleton ι] : Subsingleton (Edges ι α) := ⟨by
  intro P Q
  apply ext
  intro i j
  rw [Subsingleton.elim i j, diag, diag]⟩

attribute [simp] diag rev

/-! ### Pullback -/

def sub (P : Edges ι α) (f : κ → ι) : Edges κ α where
  edge i j := P (f i) (f j)
  diag _ := P.diag _
  rev _ _ := P.rev _ _

@[simp] theorem sub_apply (P : Edges ι α) (f : κ → ι) (i j) : P.sub f i j = P (f i) (f j) := rfl

@[simp] theorem sub_id (P : Edges ι α) : P.sub id = P := rfl

theorem sub_sub (P : Edges ι α) (f : κ → ι) (g : σ → κ) :
    (P.sub f).sub g = P.sub (f ∘ g) := rfl

@[simp] theorem sub_cancel (P : Edges ι α) (f : κ ≃ ι) :
    (P.sub f).sub f.symm = P := ext fun i j => by simp

@[simp] theorem sub_cancel' (P : Edges ι α) (f : ι ≃ κ) :
    (P.sub f.symm).sub f = P := P.sub_cancel f.symm

/-! ### Apply entry map -/

def map [Zero β] [Star β] (P : Edges ι α) (f : α → β)
    (h : f 0 = 0) (hs : ∀ x, f (star x) = star (f x)) : Edges ι β where
  edge i j := f (P i j)
  diag _ := by rw [diag, h]
  rev _ _ := by rw [←hs, rev]

@[simp] theorem map_apply [Zero β] [Star β] (P : Edges ι α) (f : α → β)
    (h hs) (i j) : P.map f h hs i j = f (P i j) := rfl

end

/-! ### Pointwise addition -/

section Add

variable [AddCommMonoid α] [StarAddMonoid α]

instance : Zero (Edges ι α) := ⟨⟨fun _ _ => 0, fun _ => rfl, fun _ _ => star_zero _⟩⟩

instance : Add (Edges ι α) := ⟨fun P Q =>
  { edge := fun i j => P i j + Q i j
    diag := fun i => by simp
    rev := fun i j => by simp }⟩

@[simp] theorem zero_apply (i j : ι) : (0 : Edges ι α) i j = 0 := rfl
@[simp] theorem add_apply (P Q : Edges ι α) (i j) : (P + Q) i j = P i j + Q i j := rfl

instance : AddCommMonoid (Edges ι α) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  nsmul := nsmulRec

def eval (i j : ι) : Edges ι α →+ α where
  toFun P := P i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem nsmul_apply (n : ℕ) (P : Edges ι α) (i j) : (n • P) i j = n • P i j :=
  map_nsmul (eval i j) n P

@[simp] theorem sum_apply {τ : Type*} (s : Finset τ) (P : τ → Edges ι α) (i j) :
    (∑ t ∈ s, P t) i j = ∑ t ∈ s, P t i j :=
  map_sum (eval i j) _ _

@[simp] theorem sub_zero_edges (f : κ → ι) : (0 : Edges ι α).sub f = 0 := rfl
@[simp] theorem sub_add_edges (P Q : Edges ι α) (f : κ → ι) :
    (P + Q).sub f = P.sub f + Q.sub f := rfl

/-! ### Blocks -/

open Sum

def block (P : Edges ι α) (Q : Edges κ α) (p : ι → κ → α) : Edges (ι ⊕ κ) α where
  edge := Sum.elim (fun i => Sum.elim (P i) (p i)) (fun j => Sum.elim (fun i => star (p i j)) (Q j))
  diag i := by cases i <;> simp
  rev i j := by cases i <;> cases j <;> simp

section
variable (P : Edges ι α) (Q : Edges κ α) (p : ι → κ → α)

@[simp] theorem block_ll (i j) : P.block Q p (inl i) (inl j) = P i j := rfl
@[simp] theorem block_rr (i j) : P.block Q p (inr i) (inr j) = Q i j := rfl
@[simp] theorem block_lr (i j) : P.block Q p (inl i) (inr j) = p i j := rfl
@[simp] theorem block_rl (i j) : P.block Q p (inr i) (inl j) = star (p j i) := rfl
@[simp] theorem block_sub_l : (P.block Q p).sub inl = P := rfl
@[simp] theorem block_sub_r : (P.block Q p).sub inr = Q := rfl

theorem block_add (P' Q' p') :
    (P + P').block (Q + Q') (p + p') = P.block Q p + P'.block Q' p' := ext (by
  rintro (_|_) (_|_) <;> simp)

@[simp] theorem block_zero :
    block (0 : Edges ι α) (0 : Edges κ α) 0 = 0 := ext (by
  rintro (_|_) (_|_) <;> simp)

@[simp] theorem block_self (S : Edges (ι ⊕ κ) α) :
    (S.sub inl).block (S.sub inr) (fun i j => S (inl i) (inr j)) = S := ext (by
  rintro (_|_) (_|_) <;> simp)

/-- Disjoint union. -/
def join := P.block Q 0

@[simp] theorem join_ll (i j) : P.join Q (inl i) (inl j) = P i j := rfl
@[simp] theorem join_rr (i j) : P.join Q (inr i) (inr j) = Q i j := rfl
@[simp] theorem join_lr (i j) : P.join Q (inl i) (inr j) = 0 := rfl
@[simp] theorem join_rl (i j) : P.join Q (inr i) (inl j) = 0 := star_zero _
@[simp] theorem join_sub_l : (P.join Q).sub inl = P := rfl
@[simp] theorem join_sub_r : (P.join Q).sub inr = Q := rfl

theorem join_add (P' Q') :
    (P + P').join (Q + Q') = P.join Q + P'.join Q' := by
  unfold join
  simpa only [add_zero] using P.block_add Q 0 P' Q' 0

@[simp] theorem join_zero_zero :
    join (0 : Edges ι α) (0 : Edges κ α) = 0 := block_zero

end

section

variable (P : Edges ι α) (p : ι → α)

/-- Augment by vertex, specifying edges *into* that vertex. -/
def aug : Edges (ι ⊕ Unit) α := P.block 0 fun i _ => p i

@[simp] theorem aug_ll (i j) : P.aug p (inl i) (inl j) = P i j := rfl
@[simp] theorem aug_rr (i j) : P.aug p (inr i) (inr j) = 0 := rfl
@[simp] theorem aug_lr (i j) : P.aug p (inl i) (inr j) = p i := rfl
@[simp] theorem aug_rl (i j) : P.aug p (inr i) (inl j) = star (p j) := rfl
@[simp] theorem aug_sub : (P.aug p).sub inl = P := rfl

theorem aug_add (P' p') :
    (P + P').aug (p + p') = P.aug p + P'.aug p' := ext (by
  rintro (_|_) (_|_) <;> simp)

theorem aug_zero : P.aug 0 = P.join 0 := rfl
@[simp] theorem aug_zero_zero : aug (0 : Edges ι α) 0 = 0 := join_zero_zero

@[simp] theorem aug_self (S : Edges (ι ⊕ Unit) α) :
    (S.sub inl).aug (fun i => S (inl i) (inr ())) = S := by
  simpa only [aug, Subsingleton.elim (S.sub inr) 0] using S.block_self

end

/-! ### Single edge -/

open Classical in
/-- Single directed edge, with reverse. Zero if diagonal. -/
def single (i j : ι) (x : α) : Edges ι α where
  edge a b := if a = b then 0
    else if a = i ∧ b = j then x else if b = i ∧ a = j then star x else 0
  diag _ := by simp
  rev a b := by
    by_cases h : a = b
    · simp [h]
    simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    split <;> split <;> simp_all

theorem single_apply [DecidableEq ι] (i j : ι) (x : α) (a b) :
    single i j x a b =
      if a = b then 0
      else if a = i ∧ b = j then x else if b = i ∧ a = j then star x else 0 := by
  simp only [single]
  congr!

@[simp] theorem single_self (i : ι) (x : α) : single i i x = 0 := by
  classical
  apply ext
  intro a b
  rw [single_apply, zero_apply]
  split <;> [rfl; split <;> [grind; split <;> grind]]

@[simp] theorem single_zero (i j : ι) : single i j (0 : α) = 0 := by
  classical
  exact ext fun _ _ => by simp [single_apply]

theorem single_add (i j : ι) (x y : α) :
    single i j (x + y) = single i j x + single i j y := by
  classical
  exact ext fun a b => by
    simp only [add_apply, single_apply]
    repeat' split
    all_goals simp

theorem single_star (i j : ι) (x : α) :
    single i j (star x) = single j i x := by
  classical
  apply ext
  intro a b
  rw [single_apply, ←(single j i x).rev b a, single_apply]
  simp only [eq_comm, and_comm]
  repeat' split
  all_goals simp

@[simp] theorem single_fwd {i j : ι} (h : i ≠ j) (x : α) : single i j x i j = x := by
  classical
  simp [single_apply, h]

@[simp] theorem single_bwd {i j : ι} (h : i ≠ j) (x : α) : single i j x j i = star x := by
  rw [←rev, single_fwd h]

theorem single_other {i j : ι} (x : α) {a b} (h : ¬(a = i ∧ b = j)) (h' : ¬(b = i ∧ a = j)) :
    single i j x a b = 0 := by
  classical
  rw [single_apply, ite_eq_right h, ite_eq_right h']
  exact ite_self _

end Add
end Edges

/-! ### Width accounting -/

/-- Edge weights add linearly. We charge the sum of incoming masses at each vertex. -/
class EdgeMass (α : Type) [AddCommMonoid α] where
  val : α → ℝ
  nonneg (x : α) : 0 ≤ val x
  zero : val 0 = 0
  add (x y : α) : val (x + y) = val x + val y

attribute [simp] EdgeMass.zero EdgeMass.add

namespace Edges
open Sum

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [AddCommMonoid α] [StarAddMonoid α] [EdgeMass α]

def mass (P : Edges ι α) : ι → ℝ :=
  fun i => ∑ j, EdgeMass.val (P j i)

def width (P : Edges ι α) (k : ι → ℝ) : ι → ℝ :=
  k + P.mass

def eff (P : Edges ι α) (w : ι → ℝ) : ι → ℝ :=
  w - P.mass

section

variable (P P' : Edges ι α) (k : ι → ℝ) (i : ι)

theorem mass_nonneg : 0 ≤ P.mass i := Finset.sum_nonneg fun _ _ => EdgeMass.nonneg _

@[simp] theorem mass_zero : mass (0 : Edges ι α) = 0 := funext fun _ => by simp [mass]

@[simp] theorem mass_add : (P + P').mass = P.mass + P'.mass :=
  funext fun _ => by simp [mass, Finset.sum_add_distrib]

theorem width_apply : P.width k i = k i + P.mass i := rfl

theorem eff_apply : P.eff k i = k i - P.mass i := rfl

@[simp] theorem width_eff : P.width (P.eff k) = k := sub_add_cancel _ _
@[simp] theorem eff_width : P.eff (P.width k) = k := add_sub_cancel_right _ _

theorem le_width : k ≤ P.width k := fun i => le_add_of_nonneg_right (P.mass_nonneg i)
theorem eff_le : P.eff k ≤ k := fun i => sub_le_self _ (P.mass_nonneg i)

@[simp] theorem mass_sub_equiv (e : κ ≃ ι) : (P.sub e).mass = P.mass ∘ e :=
  funext fun i => e.sum_comp fun j => EdgeMass.val (P j (e i))

@[simp] theorem width_sub_equiv (e : κ ≃ ι) :
    (P.sub e).width (k ∘ e) = P.width k ∘ e := by
  unfold width; rw [mass_sub_equiv]; rfl

@[simp] theorem eff_sub_equiv (e : κ ≃ ι) :
    (P.sub e).eff (k ∘ e) = P.eff k ∘ e := by
  unfold eff; rw [mass_sub_equiv]; rfl

variable (Q : Edges κ α) (p : ι → κ → α)

-- use argument order P Q p i
theorem mass_block_l (i : ι) : (P.block Q p).mass (inl i) =
    P.mass i + ∑ j, EdgeMass.val (star (p i j)) := by
  simp [mass, Fintype.sum_sum_type]

theorem mass_block_r (i : κ) : (P.block Q p).mass (inr i) =
    Q.mass i + ∑ j, EdgeMass.val (p j i) := by
  simp [mass, Fintype.sum_sum_type, add_comm]

@[simp] theorem mass_join_l (i : ι) : (P.join Q).mass (inl i) = P.mass i := by
  simp [join, mass_block_l]
@[simp] theorem mass_join_r (i : κ) : (P.join Q).mass (inr i) = Q.mass i := by
  simp [join, mass_block_r]

@[simp] theorem mass_aug_l (q : ι → α) (i : ι) :
    (P.aug q).mass (inl i) = P.mass i + EdgeMass.val (star (q i)) := by
  simp [aug, mass_block_l]

@[simp] theorem mass_aug_r (q : ι → α) (j : Unit) :
    (P.aug q).mass (inr j) = ∑ i, EdgeMass.val (q i) := by
  simp [aug, mass_block_r]

theorem mass_single [DecidableEq ι] {i j : ι} (h : i ≠ j) (x : α) :
    (single i j x).mass =
      Pi.single j (EdgeMass.val x) + Pi.single i (EdgeMass.val (star x)) := by
  funext a
  simp only [Pi.add_apply, mass]
  by_cases hj : a = j
  · subst a
    rw [Finset.sum_eq_single i]
    · simp [h, h.symm]
    · intro b _ hb
      rw [single_other, EdgeMass.zero] <;> simp [hb, h.symm]
    · simp
  by_cases hi : a = i
  · subst a
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro b _ hb
      rw [single_other, EdgeMass.zero] <;> simp [hb, h]
    · simp
  simp only [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hi, add_zero]
  apply Finset.sum_eq_zero
  intro b _
  rw [single_other, EdgeMass.zero] <;> simp [hi, hj]

end
end Edges
end OAI.NumberTheory.BSD.C09
