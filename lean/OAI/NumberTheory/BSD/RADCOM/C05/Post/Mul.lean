module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.CarrierBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.BlockDiag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Splitting on carriers

Objects of lanes and carriers support an action by split world
objects. This file treats associativity/unitarity; compatibility
with edges comes later.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t u v : Finset ℕ} {F G H : Face} {A B D : HMat ℕ}

theorem World.diagSource_eq {ι : Type*} [Finite ι]
    (S₁ S₂ : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) :
    diagSource S₁ S₂ X f = (S₁.tensorRight X).diag S₂ f := by
  unfold diagSource
  rfl

namespace Post

variable {l : Lane C} {c : Carrier C}

theorem Carrier.mul_diag (c : Carrier C) (W : World T C) (t u F G A B) :
    c.mul W t u F G A B =
    ((c.stack W t F A).tensorRight (W.X u G B)).diag
      (c.stack W (t ∪ u) (F ∪ G) (A + B))
      (fun i => (c.lane i).mul W t u F G A B) :=
  (c.mul_eq ..).trans (World.diagSource_eq ..)

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

namespace Lane.Valid

variable (hl : l.Valid W s)
include hl

theorem mul_on (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    l.mul W t u F G A B :ₒ
      l.X W t F A * W.X u G B ⟶ l.X W (t ∪ u) (F ∪ G) (A + B) := by
  rw [mul_eq, X_eq, X_eq, mul_assoc, ← add_assoc, ← Finset.union_assoc]
  exact Arr.On.mul (by wt) (W.action.on (hl.eval hf) hg hd)

theorem mul_iso (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    (l.mul W t u F G A B).Iso := by
  rw [mul_eq]
  exact Arr.Iso.mul (by wt) (W.action.iso (hl.eval hf) hg hd)

theorem mul_unit (hf : W.Test s t F A) :
    l.mul W t ∅ F ∅ A 0 = (l.X W t F A).id := by
  rw [mul_eq, X_eq, W.action.mul_unit (hl.eval hf), Ob.id_mul]

theorem assoc (hf : W.Test s t F A) (hg : W.At u G B) (hh : W.At v H D)
    (h₁ : Disjoint t u) (h₂ : Disjoint t v) (h₃ : Disjoint u v) :
    l.mul W (t ∪ u) v (F ∪ G) H (A + B) D ⊚ l.mul W t u F G A B * (W.X v H D).id =
    l.mul W t (u ∪ v) F (G ∪ H) A (B + D) ⊚ (l.X W t F A).id * W.mul u v G H B D := by
  have h := hl.eval hf
  have a := W.action.on h hg h₁
  have b := W.action.on (h.union hg h₁) hh (Finset.disjoint_union_left.mpr ⟨h₂,h₃⟩)
  have c := W.action.on hg hh h₃
  have d := W.action.on h (hg.union hh h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)
  rwₒ [mul_eq, mul_eq, mul_eq, X_eq, Ob.id_mul, mul_assoc, mul_assoc,
    ← add_assoc l.offset, ← Finset.union_assoc l.face,
    ← Arr.id_mul_comp, ← Arr.id_mul_comp, W.action.assoc h hg hh h₁ h₂ h₃]

end Lane.Valid

namespace Carrier.Valid

variable (hc : c.Valid W s)
include hc

theorem mul_blockDiag (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    ((c.stack W t F A).tensorRight (W.X u G B)).BlockDiag
      (c.stack W (t ∪ u) (F ∪ G) (A + B))
      (fun i => (c.lane i).mul W t u F G A B)
      (c.mul W t u F G A B) :=
  ⟨fun i => (hc.lane i).mul_on hf hg hd, c.mul_diag ..⟩

theorem mul_on (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    c.mul W t u F G A B :ₒ
      c.X W t F A * W.X u G B ⟶ c.X W (t ∪ u) (F ∪ G) (A + B) :=
  (hc.mul_blockDiag hf hg hd).on

theorem mul_iso (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    (c.mul W t u F G A B).Iso :=
  (hc.mul_blockDiag hf hg hd).iso fun i => (hc.lane i).mul_iso hf hg hd

theorem mul_unit (hf : W.Test s t F A) :
    c.mul W t ∅ F ∅ A 0 = (c.X W t F A).id :=
  (hc.mul_blockDiag hf (.zero World.has_empty) (by simp)).eq_of_eq
    (.id (c.stack W t F A)) (by rw [W.unit, Stack.tensorRight_one]) (by simp)
    (fun i => (hc.lane i).mul_unit hf)

theorem assoc (hf : W.Test s t F A) (hg : W.At u G B) (hh : W.At v H D)
    (h₁ : Disjoint t u) (h₂ : Disjoint t v) (h₃ : Disjoint u v) :
    c.mul W (t ∪ u) v (F ∪ G) H (A + B) D ⊚ c.mul W t u F G A B * (W.X v H D).id =
    c.mul W t (u ∪ v) F (G ∪ H) A (B + D) ⊚ (c.X W t F A).id * W.mul u v G H B D := by
  have a := (hc.mul_blockDiag hf hg h₁).tensorRight_id (W.X v H D)
  have b := hc.mul_blockDiag (hf.split hg h₁) hh (Finset.disjoint_union_left.mpr ⟨h₂,h₃⟩)
  have x := (Stack.BlockDiag.id (c.stack W t F A)).tensorRight (W.action.on hg hh h₃)
  have y := hc.mul_blockDiag hf (hg.union hh h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)
  exact (b.comp a).eq_of_eq (y.comp x) (Stack.tensorRight_mul ..).symm
    (by rw [Finset.union_assoc, Finset.union_assoc, add_assoc])
    (fun i => (hc.lane i).assoc hf hg hh h₁ h₂ h₃)

theorem mul_inc (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) (i : c.idx) :
    c.mul W t u F G A B ⊚ c.inc W i t F A * (W.X u G B).id =
      c.inc W i (t ∪ u) (F ∪ G) (A + B) ⊚ (c.lane i).mul W t u F G A B :=
  (hc.mul_blockDiag hf hg hd).inc i

theorem pr_mul (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) (i : c.idx) :
    c.pr W i (t ∪ u) (F ∪ G) (A + B) ⊚ c.mul W t u F G A B =
      (c.lane i).mul W t u F G A B ⊚ c.pr W i t F A * (W.X u G B).id :=
  (hc.mul_blockDiag hf hg hd).pr i

end Carrier.Valid

theorem Lane.Valid.mul_single (hl : l.Valid W s)
    (hf : W.Test s t F A) (hg : W.At u G B) (hd : Disjoint t u) :
    l.single.mul W t u F G A B = l.mul W t u F G A B := by
  have h := hl.single.mul_inc hf hg hd ()
  change _ ⊚ (l.single.X W t F A).id * _ =
    (l.X W (t ∪ u) (F ∪ G) (A + B)).id ⊚ l.mul W _ _ _ _ _ _ at h
  rwa [← Ob.id_mul, Arr.comp_id (hl.single.mul_on hf hg hd).src,
    Arr.id_comp (hl.mul_on hf hg hd).tgt] at h


end Post

/-! Raw formulas for single and binary sum. -/

namespace Post

omit [C.Tensor] in
private theorem single_block (f : Unit → C.Arr) :
    StackShape.single.block f = f () := by
  let x := f ()
  change (Stack.single x.src).diag (Stack.single x.tgt) f = x
  let S := Stack.single x.src
  let Z := Stack.single x.tgt
  have hf : ∀ i, f i :ₒ S.part i ⟶ Z.part i := fun _ => ⟨rfl,rfl⟩
  have h := S.diag_inc Z hf ()
  change _ ⊚ S.total.id = x.tgt.id ⊚ x at h
  rwa [Arr.comp_id (S.src_diag ..), Arr.id_comp rfl] at h

@[simp] theorem Carrier.grid_single (l : Lane C) (W : World T C) (t) :
    l.single.grid W t = l.grid W t := by
  rw [grid_eq]
  unfold Grid.stack
  conv => rhs; rw [← Grid.make_eta (l.grid W t)]
  congr 1
  funext e
  exact single_block (fun _ => (l.grid W t).arrow e)

section
variable {ι κ : Type*} [Finite ι] [Finite κ]

omit [C.Tensor] in
private theorem plus_block (s : C.StackShape ι) (r : C.StackShape κ)
    (f : ι ⊕ κ → C.Arr) :
    (s.plus r).block f = s.block (fun i => f (.inl i)) ⊞ r.block (fun j => f (.inr j)) := by
  unfold StackShape.block
  rw [StackShape.plus_make, StackShape.plus_make, Stack.plus_diag]

open Stack Arr

private theorem plus_diagSource
    (S S' : C.Stack ι) (R R' : C.Stack κ) (X : C.Ob) (f : ι ⊕ κ → C.Arr) :
    ((S.plus R).tensorRight X).diag (S'.plus R') f =
    ((S.tensorRight X).diag S' (fun i => f (.inl i)) ⊞
      (R.tensorRight X).diag R' (fun i => f (.inr i))) ⊚ S.total.plusMul R.total X := by
  have e : ((S.plus R).tensorRight X).part =
      ((S.tensorRight X).plus (R.tensorRight X)).part :=
    funext (fun | .inl _ => rfl | .inr _ => rfl)
  let A := (S.plus R).tensorRight X
  let B := (S.tensorRight X).plus (R.tensorRight X)
  have m : A.compare B = S.total.plusMul R.total X := by
    refine A.inc_ext (A.compare_on B) (by wt) fun i => ?_
    rw [compare_inc A B e]
    unfold A B
    cases i <;> simp only [tensorRight_inc, plus_inc, Sum.elim_inl, Sum.elim_inr,
      tensorRight_total]
    · rwₒ [comp_mul_id, ← comp_assoc, Ob.plusMul_inl]
    · rwₒ [comp_mul_id, ← comp_assoc, Ob.plusMul_inr]
  rw [← m, ← diag_comp_compare _ _ _ e f, plus_diag]
end

namespace Carrier

variable (c d : Carrier C) (W : World T C)

theorem arrow_plus (t e) :
    ((c ⊞ d).grid W t).arrow e = (c.grid W t).arrow e ⊞ (d.grid W t).arrow e := by
  simp only [grid_eq, Grid.stack_arrow]
  exact plus_block c.shape d.shape
    (fun i => (((c ⊞ d).lane i).grid W t).arrow e)

theorem d_plus (t F p A) :
    ((c ⊞ d).grid W t).d F p A = (c.grid W t).d F p A ⊞ (d.grid W t).d F p A :=
  arrow_plus c d W t (.wall F p A)

theorem mark_plus (t F H A z) :
    ((c ⊞ d).grid W t).mark F H A z =
    (c.grid W t).mark F H A z ⊞ (d.grid W t).mark F H A z :=
  arrow_plus c d W t (.mark F H A z)

theorem res_plus (t F G A) :
    ((c ⊞ d).grid W t).res F G A =
    (c.grid W t).res F G A ⊞ (d.grid W t).res F G A :=
  arrow_plus c d W t (.res F G A)

theorem mul_plus (t u F G A B) :
    (c ⊞ d).mul W t u F G A B =
    (c.mul W t u F G A B ⊞ d.mul W t u F G A B) ⊚
      (c.X W t F A).plusMul (d.X W t F A) (W.X u G B) := by
  rw [mul_diag, stack_plus, stack_plus, mul_diag, mul_diag]
  exact plus_diagSource ..

end Carrier
end Post
end OAI.NumberTheory.BSD.RADCOM.C05
