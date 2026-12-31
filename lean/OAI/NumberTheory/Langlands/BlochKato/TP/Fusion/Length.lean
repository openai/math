module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Glue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Length estimates

A few consequences of the modular valuation identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Length

variable {L : Type*}

section
variable [Lattice L] (D : Length L) {x y z u v : L}

/-- Length cost of imposing y on x. -/
def cost (x y : L) : ℝ := D.d x - D.d (x ⊓ y)

theorem cost_of_le (h : y ≤ x) : D.cost x y = D.d x - D.d y := by
  rw [cost, inf_of_le_right h]

theorem cost_eq (a : D.ok x) (b : D.ok y) :
    D.cost x y = D.d (x ⊔ y) - D.d y := by
  unfold cost
  linear_combination - D.valuation a b

theorem cost_mono (a : D.ok x) (b : D.ok y) (c : D.ok z) (h : x ≤ y) :
    D.cost x z ≤ D.cost y z := by
  rw [D.cost_eq a c, D.cost_eq b c]
  exact sub_le_sub (D.mono (D.sup a c) (D.sup b c) (sup_le_sup h le_rfl)) le_rfl

theorem cost_nonneg (a : D.ok x) (b : D.ok y) : 0 ≤ D.cost x y :=
  sub_nonneg.mpr (D.mono (D.inf a b) a inf_le_left)

theorem cost_inf (a : D.ok x) (b : D.ok y) (c : D.ok z) :
    D.cost x (y ⊓ z) ≤ D.cost x y + D.cost x z := by
  have h := D.cost_mono (D.inf a b) a c inf_le_left
  unfold cost at *
  rw [← inf_assoc]
  linear_combination h
end

variable [CompleteLattice L] (D : Length L)
variable {ι : Type*} {x : L}

private def base (x : L) (s : Finset ι) (f : ι → L) : L :=
  x ⊓ ⨅ i ∈ s, f i

private def slack (x : L) (s : Finset ι) (f : ι → L) : ℝ :=
  (∑ i ∈ s, (D.d x - D.d (f i))) - (D.d x - D.d (base x s f))

private theorem base_empty (x : L) (f : ι → L) : base x ∅ f = x := by simp [base]

private theorem base_insert [DecidableEq ι] (x : L) (s : Finset ι) (f : ι → L) (i : ι) :
    base x (insert i s) f = f i ⊓ base x s f := by
  simp only [base, Finset.iInf_insert]
  exact inf_left_comm ..

variable {f g : ι → L}

private theorem base_ok (a : D.ok x) (b : ∀ i, D.ok (f i)) (s : Finset ι) :
    D.ok (base x s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [base_empty]; exact a
  | @insert i s _ ih => rw [base_insert]; exact D.inf (b _) ih

private theorem slack_insert [DecidableEq ι] (a : D.ok x) (b : ∀ i, D.ok (f i))
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    D.slack x (insert i s) f =
      D.slack x s f + (D.d x - D.d (f i ⊔ base x s f)) := by
  unfold slack
  rw [base_insert, Finset.sum_insert hi]
  linear_combination D.valuation (b i) (D.base_ok a b s)

private theorem slack_anti (a : D.ok x) (b : ∀ i, D.ok (f i)) (c : ∀ i, D.ok (g i))
    (h : ∀ i, f i ≤ g i) (s : Finset ι) :
    D.slack x s g ≤ D.slack x s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slack,base_empty]
  | @insert i s hi ih =>
    rw [D.slack_insert a b hi, D.slack_insert a c hi]
    apply add_le_add ih
    exact sub_le_sub le_rfl (D.mono
      (D.sup (b _) (D.base_ok a b _)) (D.sup (c _) (D.base_ok a c _))
      (sup_le_sup (h i) (inf_le_inf le_rfl (iInf_mono fun i => iInf_mono fun _ => h i))))

variable [Fintype ι] [Nonempty ι]

private theorem base_univ (h : ∀ i, f i ≤ x) :
    base x Finset.univ f = ⨅ i, f i := by
  inhabit ι
  simp only [base, Finset.mem_univ, iInf_true]
  exact inf_of_le_right ((iInf_le f default).trans (h _))

theorem iInf (b : ∀ i, D.ok (f i)) : D.ok (⨅ i, f i) := by
  inhabit ι
  have h := D.base_ok (b default) b Finset.univ
  simpa only [base,Finset.mem_univ,iInf_true,inf_of_le_right (iInf_le f default)] using h

/-- If several conditions are independent in x (costs add exactly),
they remain independent after any relaxation in x. -/
theorem relax (a : D.ok x) (b : ∀ i, D.ok (f i)) (c : ∀ i, D.ok (g i))
    (h : ∀ i, f i ≤ g i) (k : ∀ i, g i ≤ x)
    (e : D.d x - D.d (⨅ i, f i) = ∑ i, (D.d x - D.d (f i))) :
    D.d x - D.d (⨅ i, g i) = ∑ i, (D.d x - D.d (g i)) := by
  have le := D.slack_anti a b c h Finset.univ
  have ge := D.slack_anti a c (fun _ => a) k Finset.univ
  rw [slack,slack,base_univ k,base_univ (fun i => (h i).trans (k i)),e,sub_self] at le
  rw [slack,slack,base_univ k,base_univ (fun _ => le_rfl),iInf_const,sub_self,Finset.sum_const_zero,
    sub_self] at ge
  exact (sub_eq_zero.mp (le_antisymm le ge)).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Length
