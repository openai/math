module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Pool.Singles

/-!
# All task families by induction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script ArithmeticGeometry.Langlands.Script

variable [Serre.Available.{0}] {A : Anch} (P : Pool A)
  {μ J : Type}

section
omit [Serre.Available]
def tasks (t : J → Task μ) := fun j => (t j).aim

def work [Fintype J] (t : J → Task μ) := ∑ j, (t j).weight

lemma tasks_addOne (t : J → Task μ) (x) :
    tasks (addOne t x) = addOne (tasks t) x.aim := by
  funext j; cases j <;> rfl

lemma work_addOne [Fintype J] (t : J → Task μ) (x) :
    work (addOne t x) = x.weight + work t := Fintype.sum_option _

lemma tasks_extra (t : J → Task μ) :
    tasks (fun j => Extra.task (t j)) = fun j => (tasks t j).map Extra.above :=
  funext fun _ => (Extra.aim _).symm

lemma work_extra [Fintype J] (t : J → Task μ) :
    work (fun j => Extra.task (t j)) = work t := by simp [work, Extra.weight]

end
namespace Pool

def Ready (m : ℕ) : Prop :=
  ∀ {μ J : Type} [Finite μ] [Fintype J], P.Supply μ → ∀ t : J → Task μ,
    work t < m → P.Solved (tasks t) 0

section
variable [Finite μ] [Fintype J]

lemma step (h : P.Supply μ) (t : J → Task μ) (x : Task μ)
    {m} (le : x.weight + work t ≤ m) (ih : P.Ready m) :
    P.Solved (addOne (tasks t) x.aim) 0 := by
  cases x with
  | token a =>
    change 1 + work t ≤ m at le
    have w : work t < m := by omega
    apply P.add_token _ _ (ih h t w)
    rw [← tasks_extra]; exact ih h.more _ (by rwa [work_extra])
  | translate i r hr =>
    change 2 + work t ≤ m at le
    apply P.add_translate
    intro y
    rw [← tasks_addOne]
    apply ih h
    rw [work_addOne, Task.weight]
    omega
  | dial s k =>
    change 2 + work t ≤ m at le
    apply P.add_dial
    intro D
    rw [SplitSpec.seed, Extra.press_above, ← tasks_extra]
    apply Solved.seed (.token ⟨_, _, Extra.good s.hv, s.run_nonneg D⟩)
    rw [← tasks_addOne]
    apply ih h.more
    rw [work_addOne, work_extra, Task.weight]
    omega

end

lemma ready (m) : P.Ready m := by
  classical
  induction m with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro μ J _ _ h t w
    rcases isEmpty_or_nonempty J with hJ | ⟨j⟩
    · exact P.vacuous h _
    let f := Equiv.optionSubtypeNe (Classical.choice j)
    have k : P.Solved (tasks (t ∘ f)) 0 := by
      have b : work (t ∘ f) ≤ m :=
        (f.sum_comp (fun j => (t j).weight)).le.trans (Nat.lt_succ_iff.mp w)
      have e : t ∘ f = addOne (fun i => t (f (some i))) (t (f none)) := by
        funext i; cases i <;> rfl
      rw [e, work_addOne] at b
      rw [e, tasks_addOne]
      exact P.step h _ _ b ih
    apply k.reindex f.symm f.symm.injective
    simp [tasks]

theorem all_tasks [Finite μ] (h : P.Supply μ) (t : J → Task μ) :
    P.Solved (tasks t) 0 :=
  P.compact _ (fun s => P.ready _ h (fun j : s => t j.val) (Nat.lt_succ_self _))

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
