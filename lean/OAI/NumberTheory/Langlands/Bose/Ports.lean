module

public import OAI.NumberTheory.Langlands.Bose.Stage
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import Mathlib.Logic.Equiv.Prod

/-! # Parallel nonarchimedean row operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K]

theorem Stage.local_integral (σ : Stage E K)
    {α} [Countable α] (z : E) (v : α → K) (h : ∀ i, σ.τ.charge (v i) ≤ 0) :
    σ.p.cost (.mk (.single z (fun _ => 0)) v) ≤ 0 := by
  let s : Back E K K := .singleton LinearMap.id
  have eval (x) : bill σ.p s x = σ.p.cost x := by
    rw [bill, Back.applyTo, Sheet.singleton_zipWith]
    exact congrArg _ (Sheet.map_id x)
  rw [← σ.sheet.one, ← eval, ← eval]
  apply Under.le
  rw [Sheet.one_def, Sheet.singleton]
  exact σ.local_under s z (Stage.single_triv _) rfl (fun j _ => v j) (fun _ => {()})
    (by simp) (by simpa using h)

variable {ι α β : Type} [Fintype ι]

def ports (z : ι → E) (fee : ι → α → ℝ) : SFormat E (ι → α) :=
  .pi fun i => .single (z i) (fee i)


variable [Countable α] [Countable β]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem ports_merge {A} (z : ι → E) (f : ι → α → ℝ) (g : ι → β → ℝ)
    (v : (ι → α) × (ι → β) → A) :
    Sheet.mk ((ports z f).prod (ports z g)) v =
    Sheet.mk (ports z (fun i (j : α × β) => f i j.1 + g i j.2))
      (fun j => v (fun i => (j i).1, fun i => (j i).2)) := by
  symm
  refine Sheet.reindex (.arrowProdEquivProdArrow ..) ?_ ?_ (fun _ => rfl)
  · intro x m n
    simp [ports, Prod.ext_iff, imp_and, forall_and]
  · intro m
    simp [ports, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

theorem Stage.ports_le (σ : Stage E K)
    (z : ι → E) (f : ι → α → ℝ) (g : ι → β → ℝ)
    (M : ι → β → α → K)
    (hn : ∀ i j k, σ.τ.charge (M i j k) ≤ 0)
    (hc : ∀ i j k, M i j k ≠ 0 → g i j = f i k)
    {A} (s : Sheet E A)
    (v : (ι → α) → A → K) (w : (ι → β) → A → K)
    (h : ∀ m a, a ∈ s.values →
      ({n | (∏ i, M i (m i) (n i)) * v n a ≠ 0}.Finite ∧
        w m a = ∑ᶠ n, (∏ i, M i (m i) (n i)) * v n a)) :
    σ.p.cost ((Sheet.mk (ports z g) id).zipWith s w) ≤
    σ.p.cost ((Sheet.mk (ports z f) id).zipWith s v) := by
  let F := (ports z (fun _ (_ : β) => 0)).prod (ports z (fun _ (_ : α) => 0))
  let B := fun mn : (ι → β) × (ι → α) => ∏ i, M i (mn.1 i) (mn.2 i)
  have bd : σ.p.total F B ≤ 0 := by
    rw [← σ.sheet.cost_mk, ports_merge]
    have same :
        (∏ i, Sheet.mk (.single (z i) (fun _ : β × α => 0+0))
          (fun mn => M i mn.1 mn.2)) =
        Sheet.mk (ports z (fun _ (_ : β × α) => 0+0))
          (fun j => B (fun i => (j i).1, fun i => (j i).2)) :=
      Sheet.prod_mk ..
    rw [← same, σ.sheet.finset_prod]
    simp only [add_zero]
    exact Finset.sum_nonpos fun i _ => σ.local_integral _ _ fun _ => hn i _ _
  induction s using Sheet.inductionOn with
  | mk T r =>
    rw [Sheet.values_mk] at h
    rw [Sheet.zipWith_mk, Sheet.zipWith_mk, σ.sheet.cost_mk, σ.sheet.cost_mk,
      show (fun m => w (id m.1) (r m.2)) =
          (fun m : _ × _ => ∑ᶠ n, B (m.1, n) * v (id n) (r m.2))
        from funext fun _ => (h _ _ ⟨_, rfl⟩).2]
    refine (σ.sheet.contract σ.na (ports z g).fmt T.fmt (ports z f).fmt
      (s := F) (t := (ports z f).prod T) (u := (ports z g).prod T) rfl rfl rfl B
      (fun m => v (id m.1) (r m.2)) (fun m j => (h m _ ⟨j, rfl⟩).1) ?_).trans
      (add_le_of_nonpos_left bd)
    intro m j n H
    have he (i) : g i (m i) = f i (n i) :=
      hc i _ _ ((Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul H)) i (Finset.mem_univ i))
    simp [F, ports, he]
end OAI.NumberTheory.Langlands.Bose
