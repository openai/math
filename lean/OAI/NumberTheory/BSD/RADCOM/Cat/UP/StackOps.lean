module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Stack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import Mathlib.Algebra.Module.Rat

/-!
# Stack operations and rational scalars in rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

open Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {C : ι → Sheet} [∀ i, (C i).Length]
    {X : ∀ i, (C i).Ob}

/-- Scalar transport without assuming regularity. -/
theorem arr_sca_rat [∀ i, (C i).Linear ℚ] [(UP U C).Linear ℚ]
    (hx : Fits U X) (q : ℚ) :
    arr U (fun i => (X i).sca q) = (ob U X).sca q := by
  have fa (r : ℚ) : FitsArr U (fun i => (X i).sca r) :=
    FitsArr.of_on hx hx (.of_forall fun i => Ob.sca_on ..)
  let h : ℚ →+ (ob U X).End := {
    toFun r := ⟨arr U fun i => (X i).sca r, arr_on (.of_forall fun i => Ob.sca_on ..)⟩
    map_zero' := Ob.Hom.ext (by simpa using arr_zero hx hx)
    map_add' r s := Ob.Hom.ext (by simpa [Ob.sca_add] using arr_add (fa r) (fa s)) }
  have hid : h 1 = 1 := Ob.Hom.ext (by simpa [h] using arr_id hx)
  have hq := map_rat_smul h q (1 : ℚ)
  rw [hid, smul_eq_mul, mul_one] at hq
  simpa [h] using congrArg Ob.Hom.arr hq

section Fits
omit [Small.{1} ι] [UPTheory]

variable {J K : Type*} [Finite J] [Finite K] {s t : ∀ i, (C i).Stack J}
  {r : ∀ i, (C i).Stack K} {a : ∀ i, J → (C i).Arr}

theorem FitsStack.lift (hs : FitsStack U s) (hx : Fits U X) :
    FitsArr U (fun i => (s i).lift (X i) (a i)) :=
  ⟨hx,hs⟩

theorem FitsStack.desc (hs : FitsStack U s) (hx : Fits U X) :
    FitsArr U (fun i => (s i).desc (X i) (a i)) :=
  ⟨hs,hx⟩

theorem FitsStack.diag (hs : FitsStack U s) (ht : FitsStack U t) :
    FitsArr U (fun i => (s i).diag (t i) (a i)) :=
  ⟨hs,ht⟩

theorem FitsStack.mat (hs : FitsStack U s) (hr : FitsStack U r)
    {m : ∀ i, K → J → (C i).Arr} :
    FitsArr U (fun i => (s i).mat (r i) (m i)) :=
  ⟨hs,hr⟩

theorem FitsStack.box (hs : FitsStack U s) {W : ∀ i, J → (C i).Cut} :
    FitsCut U (fun i => (s i).box (W i)) :=
  hs.total.cut (.of_forall fun _ => Stack.box_le_full ..)

end Fits

section
variable {J K : Type*} [Finite J] [Finite K] {s t : ∀ i, (C i).Stack J}
  {r : ∀ i, (C i).Stack K} {a : ∀ i, J → (C i).Arr}

theorem arr_upStack_lift (hs : FitsStack U s) (hx : Fits U X)
    (h : ∀ j, ∀ᶠ i in (U : Filter _), a i j :ₒ X i ⟶ (s i).part j) :
    arr U (fun i => (s i).lift (X i) (a i)) =
      (upStack hs).lift (ob U X) (fun j => arr U (fun i => a i j)) := by
  simp only [Stack.lift, upStack]
  rw [arr_sumAll hx hs.total (fun j => (h j).mono fun i hi => ((s i).inc_on j).comp hi)]
  simp only [arr_comp (hs.inc _) (.of_on hx (hs.part _) (h _))]

theorem arr_upStack_desc (hs : FitsStack U s) (hx : Fits U X)
    (h : ∀ j, ∀ᶠ i in (U : Filter _), a i j :ₒ (s i).part j ⟶ X i) :
    arr U (fun i => (s i).desc (X i) (a i)) =
      (upStack hs).desc (ob U X) (fun j => arr U (fun i => a i j)) := by
  simp only [Stack.desc, upStack]
  rw [arr_sumAll hs.total hx (fun j => (h j).mono fun i hi => hi.comp ((s i).pr_on j))]
  simp only [arr_comp (.of_on (hs.part _) hx (h _)) (hs.pr _)]

theorem arr_upStack_diag (hs : FitsStack U s) (ht : FitsStack U t)
    (h : ∀ j, ∀ᶠ i in (U : Filter _), a i j :ₒ (s i).part j ⟶ (t i).part j) :
    arr U (fun i => (s i).diag (t i) (a i)) =
      (upStack hs).diag (upStack ht) (fun j => arr U (fun i => a i j)) := by
  have ha (j) := FitsArr.of_on (hs.part j) (ht.part j) (h j)
  simp only [Stack.diag, upStack]
  rw [arr_sumAll hs.total ht.total (fun j => (h j).mono fun i hi =>
    ((t i).inc_on j).comp (hi.comp ((s i).pr_on j)))]
  simp only [arr_comp (ht.inc _) ((ha _).comp (hs.pr _)), arr_comp (ha _) (hs.pr _)]

theorem arr_upStack_mat (hs : FitsStack U s) (hr : FitsStack U r)
    {m : ∀ i, K → J → (C i).Arr}
    (h : ∀ k j, ∀ᶠ i in (U : Filter _), m i k j :ₒ (s i).part j ⟶ (r i).part k) :
    arr U (fun i => (s i).mat (r i) (m i)) =
      (upStack hs).mat (upStack hr) (fun k j => arr U (fun i => m i k j)) := by
  unfold Stack.mat
  rw [arr_upStack_lift hr hs.total (fun _ => .of_forall fun _ => Stack.desc_on ..)]
  simp_rw [arr_upStack_desc hs (hr.part _) (h _)]
  rfl

end

section
variable {J : Type*} {W : ∀ i, J → (C i).Cut}

omit [Small.{1} ι] [UPTheory] in
theorem FitsCut.finset_sup {u : Finset J}
    (h : ∀ j ∈ u, FitsCut U (fun i => W i j)) :
    FitsCut U (fun i => u.sup (W i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact .bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact .sup (h j (Finset.mem_insert_self ..)) (ih (fun _ e => h _ (Finset.mem_insert_of_mem e)))

theorem cut_finset_sup {u : Finset J} (h : ∀ j ∈ u, FitsCut U (fun i => W i j)) :
    cut U (fun i => u.sup (W i)) = u.sup (fun j => cut U (fun i => W i j)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [cut_bot]
  | insert j s _ ih =>
    have hs := fun k e => h k (Finset.mem_insert_of_mem e)
    simp only [Finset.sup_insert, cut_sup (h j (Finset.mem_insert_self ..)) (.finset_sup hs), ih hs]

theorem cut_upStack_box [Finite J] {s : ∀ i, (C i).Stack J}
    (hs : FitsStack U s) (h : ∀ j, FitsCut U (fun i => W i j)) :
    cut U (fun i => (s i).box (W i)) =
      (upStack hs).box (fun j => cut U (fun i => W i j)) := by
  let := Fintype.ofFinite J
  simp only [Stack.box_eq, upStack, cut_finset_sup (fun j _ => (hs.inc j).map),
    cut_map (hs.inc _) (h _)]

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
