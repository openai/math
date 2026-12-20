module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Algebra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Ultraproduct of finite direct sums
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

section Sum
variable {J : Type*}
variable {a : ∀ i, J → (C i).Arr}

theorem Fits.sum (hx : Fits U X) (hy : Fits U Y) {s : Finset J} :
    FitsArr U (fun i => (X i).sum (Y i) s (a i)) := ⟨hx,hy⟩

theorem Fits.sumAll [Finite J] (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).sumAll (Y i) (a i)) := ⟨hx,hy⟩

variable [Small.{1} ι] [UPTheory]

theorem arr_sum (hx : Fits U X) (hy : Fits U Y) {s : Finset J}
    (h : ∀ j ∈ s, ∀ᶠ i in (U : Filter _), a i j :ₒ X i ⟶ Y i) :
    arr U (fun i => (X i).sum (Y i) s (a i)) =
      (ob U X).sum (ob U Y) s (fun j => arr U (fun i => a i j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Ob.sum_empty]
    exact arr_zero hx hy
  | @insert j s ne ih =>
    have hj := h j (Finset.mem_insert_self ..)
    rw [Ob.sum_insert ne (arr_on hj), ← ih (fun _ k => h _ (Finset.mem_insert_of_mem k)),
      ← arr_add (.of_on hx hy hj) (hx.sum hy)]
    exact arr_congr (hj.mono fun _ hi => Ob.sum_insert ne hi)

theorem arr_sumAll [Finite J] (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ j, ∀ᶠ i in (U : Filter _), a i j :ₒ X i ⟶ Y i) :
    arr U (fun i => (X i).sumAll (Y i) (a i)) =
      (ob U X).sumAll (ob U Y) (fun j => arr U (fun i => a i j)) := by
  let := Fintype.ofFinite J
  simp only [Ob.sumAll_eq]
  exact arr_sum hx hy (fun _ _ => h _)

end Sum

variable {J : Type*} [Finite J] {s : ∀ i, (C i).Stack J}

def FitsStack (U : Ultrafilter ι) (s : ∀ i, (C i).Stack J) : Prop :=
  Fits U (fun i => (s i).total)

theorem FitsStack.total (hs : FitsStack U s) : Fits U (fun i => (s i).total) := hs

theorem FitsStack.part (hs : FitsStack U s) (j : J) : Fits U (fun i => (s i).part j) :=
  hs.total.of_le (.of_forall fun _ => Stack.rk_part_le ..)

theorem FitsStack.of_part (h : ∀ j, Fits U (fun i => (s i).part j)) :
    FitsStack U s := by
  let := Fintype.ofFinite J
  choose b hb using show ∀ j, ∃ r : ℝ, ∀ᶠ i in (U : Filter _), ((s i).part j).rk ≤ r from h
  refine ⟨∑ j, b j, ?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi
  rw [Stack.rk_total]
  exact Finset.sum_le_sum fun j _ => hi j

theorem FitsStack.inc (hs : FitsStack U s) (j : J) :
    FitsArr U (fun i => (s i).inc j) :=
  .of_on (hs.part j) hs.total (.of_forall fun _ => Stack.inc_on ..)

theorem FitsStack.pr (hs : FitsStack U s) (j : J) :
    FitsArr U (fun i => (s i).pr j) :=
  .of_on hs.total (hs.part j) (.of_forall fun _ => Stack.pr_on ..)

variable [Small.{1} ι] [UPTheory]

/-- Build a stack on the ultraproduct. -/
def upStack (hs : FitsStack U s) : (UP U C).Stack J where
  total := ob U (fun i => (s i).total)
  part j := ob U (fun i => (s i).part j)
  inc j := arr U (fun i => (s i).inc j)
  pr j := arr U (fun i => (s i).pr j)
  inc_on j := arr_on (.of_forall fun _ => Stack.inc_on ..)
  pr_on j := arr_on (.of_forall fun _ => Stack.pr_on ..)
  pr_inc j := by
    rw [← arr_comp (hs.pr j) (hs.inc j), ← arr_id (hs.part j)]
    exact arr_congr (.of_forall fun _ => Stack.pr_inc ..)
  pr_inc_ne {j k} h := by
    rw [← arr_comp (hs.pr j) (hs.inc k), ← arr_zero (hs.part k) (hs.part j)]
    exact arr_congr (.of_forall fun _ => Stack.pr_inc_ne _ h)
  sum_inc_pr := by
    simp_rw [← arr_comp (hs.inc _) (hs.pr _)]
    rw [← arr_sumAll hs.total hs.total, ← arr_id hs.total]
    · exact arr_congr (.of_forall fun _ => Stack.sum_inc_pr ..)
    · exact fun j => .of_forall fun i => ((s i).inc_on j).comp ((s i).pr_on j)

private theorem up_cons {n} {t : ∀ i, (C i).Stack (Fin n)}
    (hx : Fits U X) (ht : FitsStack U t) :
    ∃ hs : FitsStack U (fun i => Stack.cons (X i) (t i)),
      upStack hs = Stack.cons (ob U X) (upStack ht) := by
  refine ⟨hx.plus ht.total, ?_⟩
  apply Stack.ext_inc
  · funext j; cases j using Fin.cases <;> rfl
  · exact ob_plus hx ht.total
  · funext j
    cases j using Fin.cases with
    | zero => exact arr_inl hx ht.total
    | succ j =>
      exact (arr_comp (hx.inr ht.total) (ht.inc j)).trans
        (congrArg (· ⊚ _) (arr_inr hx ht.total))

private theorem up_fin {n} (P : ∀ i, Fin n → (C i).Ob)
    (h : ∀ j, Fits U (fun i => P i j)) :
    ∃ hs : FitsStack U (fun i => Stack.fin (P i)),
      upStack hs = Stack.fin (fun j => ob U (fun i => P i j)) := by
  induction n with
  | zero =>
    simp only [Stack.fin]
    exact ⟨fits_zero, Stack.ext_inc _ _ (funext fun j => Fin.elim0 j) (ob_zero U C)
      (funext fun j => Fin.elim0 j)⟩
  | succ n ih =>
    obtain ⟨ht, e⟩ := ih (fun i j => P i j.succ) (fun j => h j.succ)
    simp only [Stack.fin]
    rw [← e]
    exact up_cons (h 0) ht

omit [Small.{1} ι] [UPTheory] in
theorem fitsStack_stack (P : ∀ i, J → (C i).Ob) (h : ∀ j, Fits U (fun i => P i j)) :
    FitsStack U (fun i => stack (P i)) :=
  .of_part h

theorem upStack_stack (P : ∀ i, J → (C i).Ob) (h : ∀ j, Fits U (fun i => P i j)) :
    upStack (fitsStack_stack P h) = stack (fun j => ob U (fun i => P i j)) := by
  let e := Finite.equivFin J
  obtain ⟨_, t⟩ := up_fin (fun i j => P i (e.symm j)) (fun j => h (e.symm j))
  exact Stack.ext_inc _ _ rfl (congrArg Stack.total t : _)
    (funext fun j => (congrArg (fun s => s.inc (e j)) t : _))

theorem ob_stack (P : ∀ i, J → (C i).Ob) (h : ∀ j, Fits U (fun i => P i j)) :
    ob U (fun i => (stack (P i)).total) =
      (stack (fun j => ob U (fun i => P i j))).total :=
  congrArg Stack.total (upStack_stack P h)

theorem arr_stack_inc (P : ∀ i, J → (C i).Ob) (h : ∀ j, Fits U (fun i => P i j)) (j) :
    arr U (fun i => (stack (P i)).inc j) =
      (stack (fun j => ob U (fun i => P i j))).inc j :=
  congrArg (fun s => s.inc j) (upStack_stack P h)

theorem arr_stack_pr (P : ∀ i, J → (C i).Ob) (h : ∀ j, Fits U (fun i => P i j)) (j) :
    arr U (fun i => (stack (P i)).pr j) =
      (stack (fun j => ob U (fun i => P i j))).pr j :=
  congrArg (fun s => s.pr j) (upStack_stack P h)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
