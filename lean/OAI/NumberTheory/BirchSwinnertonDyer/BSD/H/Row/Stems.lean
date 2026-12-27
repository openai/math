module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Limited

/-!
# Finite slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat
open scoped Classical

variable {J R α β : Type} [CommRing R] {A B C D : Shape J}

namespace Mat

section
variable (s : Finset α) (f : α → Mat A B R)

@[simp] theorem sum_apply (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem sum_mm (x : Mat B C R) :
    (∑ i ∈ s, f i) ◆ x = ∑ i ∈ s, f i ◆ x := by
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem mm_sum (x : Mat C A R) :
    x ◆ (∑ i ∈ s, f i) = ∑ i ∈ s, x ◆ f i := by
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem sum_kron (x : Mat C D R) :
    (∑ i ∈ s, f i) ⍟ x = ∑ i ∈ s, f i ⍟ x := by
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem kron_sum (x : Mat C D R) :
    x ⍟ (∑ i ∈ s, f i) = ∑ i ∈ s, x ⍟ f i := by
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem tr_sum : (∑ i ∈ s, f i).tr = ∑ i ∈ s, (f i).tr := by
  induction s using Finset.induction_on <;> simp [*]

end

abbrev gray (α : Type) [Fintype α] : Shape J := .const α

variable [Fintype α] [Fintype β]

def stem (i : α) : Mat (gray α : Shape J) 1 R :=
  graph R (fun _ _ => i)

@[simp] theorem stem_unit (i : Unit) : (stem i : Mat (1 : Shape J) 1 R) = 1 := graph_id

@[simp] theorem tr_stem [DecidableEq α] (i j : α) :
    (stem i).tr ◆ stem j = if i=j then (1 : Mat (1 : Shape J) 1 R) else 0 := by
  ext k a b
  rw [mm_apply, stem, tr_graph_mm_apply, stem]
  cases a; cases b; simp [graph]
  split_ifs <;> simp_all

def ink (x : Mat (gray α : Shape J) (gray β) R) (i : α) (j : β) : J → R :=
  fun u => x u i j

theorem mark (x : Mat (gray α : Shape J) (gray β) R) (i j) :
    (stem i).tr ◆ x ◆ stem j = ink x i j • 1 := by
  ext u a b
  rw [mm_apply,stem,tr_graph_mm_apply,mm_apply,stem,mm_graph_apply]
  cases a; cases b; simp [ink]

theorem unmark (x : Mat (gray α : Shape J) (gray β) R) :
    ∑ i, ∑ j, ink x i j • (stem i ◆ (stem j).tr) = x := by
  ext u a b
  simp [Matrix.sum_apply, Matrix.mul_apply,stem,graph]
  rfl

theorem ink_root (x : J → R) (i j : Unit) :
    ink (α:=Unit) (β:=Unit) (x • 1) i j = x := by funext; cases i; cases j; simp [ink]

def slot (A : Shape J) (i : α) : Mat (A * gray α) A R :=
  graph R (fun _ a => (a,i))

theorem slot_eq (i : α) :
    slot (R:=R) A i =
      (1 : Mat A A R) ⍟ stem i ◆ ((Reindex.unitR A).mat R).tr := by
  rw [← graph_id, stem,kron_graph,Reindex.tr_mat,Reindex.mat,graph_comp]; rfl

@[simp] theorem tr_slot [DecidableEq α] (i j : α) :
    (slot (R:=R) A i).tr ◆ slot A j = if i=j then 1 else 0 := by
  rw [slot_eq,slot_eq,tr_mm,tr_tr,tr_kron,mm_assoc,
    ← mm_assoc _ _ ((Reindex.unitR A).mat R).tr,kron_mm,tr_stem]; split <;> simp

theorem slot_kron (x : Mat A B R) (i : α) :
    x ⍟ (1 : Mat (gray α) (gray α) R) ◆ slot B i = slot A i ◆ x := by
  rw [slot_eq,slot_eq,← mm_assoc,kron_mm,mm_assoc]
  conv_rhs =>
    rw [← mm_one x, ← Reindex.xs (Reindex.unitR B),
      ← mm_assoc x, ← Reindex.unitR_nat]
  rw [Reindex.tr_mat,Reindex.tr_mat,mm_assoc,Reindex.sx_assoc,
    ← mm_assoc,kron_mm]
  simp

theorem slot_total :
    ∑ i : α, slot (R:=R) A i ◆ (slot A i).tr = 1 := by
  ext u a b; rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
  simp [Matrix.sum_apply,Matrix.mul_apply, Matrix.one_apply,slot,graph]
  have e (x : α) (y z : A u) (w : α) :
      ((y,x) : (A * gray α : Shape J) u) = (z,w) ↔ y=z ∧ x=w := Prod.ext_iff
  simp [e,ite_and]
  split_ifs <;> grind

theorem slot_cancel (x : Mat A B R) (i : α) (j : β) :
    slot A i ◆ x ◆ (slot B j).tr = x ⍟ (stem i ◆ (stem j).tr) := by
  rw [slot_eq,slot_eq,tr_mm,tr_tr,tr_kron, ← mm_assoc x,
    ← Reindex.unitR_nat]
  rw [mm_assoc,Reindex.tr_mat,mm_assoc,Reindex.sx_assoc,kron_mm,kron_mm]
  simp

end Mat

variable {K : Type} [Field K] {m : Hub J K}
variable {F : Col m A} {G : Col m B}

theorem Col.Free.sum {f : α → Mat A B K} (h : ∀ i, F.Free G (f i)) (s : Finset α) :
    F.Free G (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Col.free_zero ..
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Hub.OK.sum {f : α → Mat A B K} (h : ∀ i, m.OK (f i)) (s : Finset α) :
    m.OK (∑ i ∈ s, f i) := Col.Free.sum h s

theorem Pulse.FiniteBid.sum {r : Pulse m} {f : α → Mat A B K}
    (h : ∀ i, r.FiniteBid F G (f i)) (s : Finset α) :
    r.FiniteBid F G (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact r.finite_zero ..
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable [Fintype α]

theorem Mat.stem_total : ∑ i : α, (stem i : Mat (gray α : Shape J) 1 R) ◆ (stem i).tr = 1 := by
  ext
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,stem,graph]
  split_ifs <;> grind

variable (m) in
theorem Hub.ok_stem (i : α) : m.OK (stem i) := m.ok_graph _

variable (m) in
theorem Hub.ok_slot (i : α) : m.OK (slot A i) := m.ok_graph _

theorem Col.free_slot (F : Col m A) (i : α) :
    (F.prod (m.here (gray α))).Free F (slot A i) := by
  rw [slot_eq]
  exact (F.free_one.kron (m.ok_stem i).free).mm (F.free_unitR _).tr

theorem Lot.fits_gray (α : Type) [Fintype α] :
    (1 : Lot J).Fits (gray α) := Lot.fits (c:=Fintype.card α)
  (fun _ => (mul_one _).symm)

theorem Hub.OK.finite {x : Mat (gray α) A K} (h : m.OK x) (r : Pulse m) :
    r.FiniteBid (m.here (gray α)) (m.here A) x := by
  rw [← one_mm x,← stem_total,sum_mm]
  refine .sum (fun i => ?_) _
  rw [mm_assoc,← one_mm ((stem i).tr ◆ x)]
  exact (r.finite_unit.right ((m.ok_stem i).tr.mm h).free).left (m.ok_stem i).free

theorem Pulse.sound {x : β → Mat (gray α) A K} (r : Pulse m) (h : ∀ i, m.OK (x i)) :
    r.Sound (m.here (gray α)) (m.here A) x := ⟨fun i => (h i).finite r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
