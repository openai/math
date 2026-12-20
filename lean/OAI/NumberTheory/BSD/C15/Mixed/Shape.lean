module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed

@[ext]
structure Shape where
  z : Scope
  u : Scope
  w : Width

structure Frame (z u : Scope) : Prop where
  disj : Disjoint z u
  unif : Uniform (z ∪ u) .E

lemma Frame.unif_z {z u : Scope} (h : Frame z u) : Uniform z .E :=
  h.unif.mono Finset.subset_union_left

lemma Frame.unif_u {z u : Scope} (h : Frame z u) : Uniform u .E :=
  h.unif.mono Finset.subset_union_right

namespace Shape

def scope (s : Shape) : Scope := s.z ∪ s.u

def Same (s t : Shape) : Prop := s.z = t.z ∧ s.u = t.u

def Apart (s t : Shape) : Prop := Disjoint s.scope t.scope

def marker (s : Shape) : Width := pullW (projW s.z) s.w

def inc (s : Shape) (d : Width) : Shape := { s with w := s.w + d }

def dec (s : Shape) (d : Width) : Shape := { s with w := s.w - d }

instance : Zero Shape := ⟨⟨∅, ∅, 0⟩⟩

instance : Add Shape := ⟨fun s t => ⟨s.z ∪ t.z, s.u ∪ t.u, s.w + t.w⟩⟩

structure Valid (s : Shape) : Prop extends Frame s.z s.u where
  valid : GoodWidthIn s.scope s.w

structure Good (s : Shape) : Prop extends s.Valid where
  pd : s.marker.PD s.z

/-- Unary of width `w` in coordinate `z`. -/
structure Unary (s : Shape) (z : Axis) (w : ℚ) : Prop extends s.Valid where
  axis : s.z = {z}
  marker : s.marker = w • FMat.outer z.row

variable (s t r : Shape) (d e : Width)

lemma sub_z : s.z ⊆ s.scope := Finset.subset_union_left
lemma sub_u : s.u ⊆ s.scope := Finset.subset_union_right

@[simp] lemma scope_mk (z u : Scope) (w : Width) : scope ⟨z, u, w⟩ = z ∪ u := rfl

@[simp] lemma inc_z : (s.inc d).z = s.z := rfl
@[simp] lemma inc_u : (s.inc d).u = s.u := rfl
@[simp] lemma inc_scope : (s.inc d).scope = s.scope := rfl
@[simp] lemma inc_w : (s.inc d).w = s.w + d := rfl

@[simp] lemma dec_z : (s.dec d).z = s.z := rfl
@[simp] lemma dec_u : (s.dec d).u = s.u := rfl
@[simp] lemma dec_scope : (s.dec d).scope = s.scope := rfl
@[simp] lemma dec_w : (s.dec d).w = s.w - d := rfl

@[simp] lemma zero_z : (0 : Shape).z = ∅ := rfl
@[simp] lemma zero_u : (0 : Shape).u = ∅ := rfl
@[simp] lemma zero_w : (0 : Shape).w = 0 := rfl
@[simp] lemma zero_scope : (0 : Shape).scope = ∅ := Finset.union_empty _

@[simp] lemma add_z : (s + t).z = s.z ∪ t.z := rfl
@[simp] lemma add_u : (s + t).u = s.u ∪ t.u := rfl
@[simp] lemma add_w : (s + t).w = s.w + t.w := rfl
@[simp] lemma add_scope : (s + t).scope = s.scope ∪ t.scope :=
  sup_sup_sup_comm _ _ _ _

instance : AddCommMonoid Shape where
  add_assoc _ _ _ := Shape.ext
    (Finset.union_assoc _ _ _) (Finset.union_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Shape.ext
    (Finset.union_comm _ _) (Finset.union_comm _ _) (add_comm _ _)
  zero_add _ := Shape.ext (Finset.empty_union _) (Finset.empty_union _) (zero_add _)
  add_zero _ := Shape.ext (Finset.union_empty _) (Finset.union_empty _) (add_zero _)
  nsmul := nsmulRec

@[simp] lemma inc_zero : s.inc 0 = s := Shape.ext rfl rfl (add_zero _)
@[simp] lemma dec_zero : s.dec 0 = s := Shape.ext rfl rfl (sub_zero _)

lemma inc_neg : s.inc (-d) = s.dec d :=
  Shape.ext rfl rfl (sub_eq_add_neg _ _).symm
lemma dec_neg : s.dec (-d) = s.inc d :=
  Shape.ext rfl rfl (sub_neg_eq_add _ _)

lemma inc_inc : (s.inc d).inc e = s.inc (d + e) := Shape.ext rfl rfl (add_assoc _ _ _)
lemma dec_dec : (s.dec d).dec e = s.dec (d + e) := Shape.ext rfl rfl (sub_sub _ _ _)

@[simp] lemma inc_dec : (s.inc d).dec d = s := Shape.ext rfl rfl (add_sub_cancel_right _ _)
@[simp] lemma dec_inc : (s.dec d).inc d = s := Shape.ext rfl rfl (sub_add_cancel _ _)

lemma add_inc : s + t.inc d = (s + t).inc d := Shape.ext rfl rfl (add_assoc _ _ _).symm
lemma add_dec : s + t.dec d = (s + t).dec d := Shape.ext rfl rfl (add_sub_assoc _ _ _).symm
lemma inc_add : s.inc d + t = (s + t).inc d := by rw [add_comm, add_inc, add_comm]
lemma dec_add : s.dec d + t = (s + t).dec d := by rw [add_comm, add_dec, add_comm]

lemma inc_add_inc : s.inc d + t.inc e = (s + t).inc (d + e) := by rw [add_inc, inc_add, inc_inc]
lemma dec_add_dec : s.dec d + t.dec e = (s + t).dec (d + e) := by rw [add_dec, dec_add, dec_dec]

@[simp] lemma same_inc_left : (s.inc d).Same t ↔ s.Same t := .rfl
@[simp] lemma same_dec_left : (s.dec d).Same t ↔ s.Same t := .rfl
@[simp] lemma same_inc_right : s.Same (t.inc d) ↔ s.Same t := .rfl
@[simp] lemma same_dec_right : s.Same (t.dec d) ↔ s.Same t := .rfl

@[simp] lemma apart_zero_left : Apart 0 s := by simp [Apart]
@[simp] lemma apart_zero_right : s.Apart 0 := by simp [Apart]

@[simp] lemma apart_inc_left : (s.inc d).Apart t ↔ s.Apart t := .rfl
@[simp] lemma apart_dec_left : (s.dec d).Apart t ↔ s.Apart t := .rfl
@[simp] lemma apart_inc_right : s.Apart (t.inc d) ↔ s.Apart t := .rfl
@[simp] lemma apart_dec_right : s.Apart (t.dec d) ↔ s.Apart t := .rfl

@[simp] lemma apart_add_left : (s + t).Apart r ↔ s.Apart r ∧ t.Apart r := by
  simp only [Apart, add_scope, Finset.disjoint_union_left]
@[simp] lemma apart_add_right : s.Apart (t + r) ↔ s.Apart t ∧ s.Apart r := by
  simp only [Apart, add_scope, Finset.disjoint_union_right]

@[refl, simp] lemma Same.refl : s.Same s := ⟨rfl, rfl⟩

variable {s t r} {s' t' : Shape}

@[symm] lemma Same.symm (h : s.Same t) : t.Same s := ⟨h.1.symm, h.2.symm⟩

lemma Same.trans (h : s.Same t) (h' : t.Same r) : s.Same r :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma Same.scope (h : s.Same t) : s.scope = t.scope :=
  congrArg₂ (· ∪ ·) h.1 h.2

lemma Same.add (h : s.Same s') (h' : t.Same t') : (s + t).Same (s' + t') :=
  ⟨congrArg₂ (· ∪ ·) h.1 h'.1, congrArg₂ (· ∪ ·) h.2 h'.2⟩

lemma Same.eq (h : s.Same t) (hw : s.w = t.w) : s = t :=
  Shape.ext h.1 h.2 hw

lemma Same.inc_sub (h : s.Same t) : s.inc (t.w - s.w) = t :=
  Shape.ext h.1 h.2 (add_sub_cancel _ _)

lemma Same.dec_sub (h : s.Same t) : s.dec (s.w - t.w) = t :=
  Shape.ext h.1 h.2 (sub_sub_cancel _ _)

@[symm] lemma Apart.symm (h : s.Apart t) : t.Apart s := Disjoint.symm h

lemma Apart.disjoint (h : s.Apart t) : Disjoint s.scope t.scope := h
lemma Apart.z (h : s.Apart t) : Disjoint s.z t.z := h.disjoint.mono s.sub_z t.sub_z
lemma Apart.u (h : s.Apart t) : Disjoint s.u t.u := h.disjoint.mono s.sub_u t.sub_u
lemma Apart.zu (h : s.Apart t) : Disjoint s.z t.u := h.disjoint.mono s.sub_z t.sub_u
lemma Apart.uz (h : s.Apart t) : Disjoint s.u t.z := h.disjoint.mono s.sub_u t.sub_z

lemma Apart.congr (h : s.Apart t) (hs : s.Same s') (ht : t.Same t') : s'.Apart t' := by
  unfold Shape.Apart
  rw [← hs.scope, ← ht.scope]
  exact h

section Sum

variable {ι : Type*} (I : Finset ι) (f : ι → Shape)
  (d : ι → Width)

lemma sum_w : (∑ i ∈ I, f i).w = ∑ i ∈ I, (f i).w :=
  map_sum (⟨⟨Shape.w, zero_w⟩, add_w⟩ : Shape →+ Width) f I

lemma sum_z : (∑ i ∈ I, f i).z = I.biUnion fun i => (f i).z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi h => simp [hi, h]

lemma sum_u : (∑ i ∈ I, f i).u = I.biUnion fun i => (f i).u := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi h => simp [hi, h]

lemma sum_scope : (∑ i ∈ I, f i).scope = I.biUnion fun i => (f i).scope := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi h => simp [hi, h]

lemma sum_inc :
    ∑ i ∈ I, (f i).inc (d i) = (∑ i ∈ I, f i).inc (∑ i ∈ I, d i) := by
  apply Shape.ext <;> simp [sum_z, sum_u, sum_w, Finset.sum_add_distrib]

lemma sum_dec :
    ∑ i ∈ I, (f i).dec (d i) = (∑ i ∈ I, f i).dec (∑ i ∈ I, d i) := by
  apply Shape.ext <;> simp [sum_z, sum_u, sum_w, Finset.sum_sub_distrib]

lemma apart_sum_left (t : Shape) :
    (∑ i ∈ I, f i).Apart t ↔ ∀ i ∈ I, (f i).Apart t := by
  simp only [Apart, sum_scope, Finset.disjoint_biUnion_left]

lemma apart_sum_right (t : Shape) :
    t.Apart (∑ i ∈ I, f i) ↔ ∀ i ∈ I, t.Apart (f i) := by
  simp only [Apart, sum_scope, Finset.disjoint_biUnion_right]

lemma Same.sum {I : Finset ι} {f g : ι → Shape} (h : ∀ i ∈ I, (f i).Same (g i)) :
    (∑ i ∈ I, f i).Same (∑ i ∈ I, g i) := by
  rw [Shape.Same, sum_z, sum_z, sum_u, sum_u]
  exact ⟨Finset.biUnion_congr rfl (fun i hi => (h i hi).1),
    Finset.biUnion_congr rfl (fun i hi => (h i hi).2)⟩

variable {I f} {i : ι}

lemma sub_sum_z (hi : i ∈ I) : (f i).z ⊆ (∑ j ∈ I, f j).z := by
  rw [sum_z]
  exact Finset.subset_biUnion_of_mem (fun j => (f j).z) hi

lemma sub_sum_u (hi : i ∈ I) : (f i).u ⊆ (∑ j ∈ I, f j).u := by
  rw [sum_u]
  exact Finset.subset_biUnion_of_mem (fun j => (f j).u) hi

lemma sub_sum_scope (hi : i ∈ I) : (f i).scope ⊆ (∑ j ∈ I, f j).scope := by
  rw [sum_scope]
  exact Finset.subset_biUnion_of_mem (fun j => (f j).scope) hi

end Sum

end Shape

/-- A pair consisting of one marker and one auxiliary variable. -/
@[ext]
structure Pair where
  z : Axis
  u : Axis

namespace Pair

def scope (p : Pair) : Scope := {p.z} ∪ {p.u}

structure Valid (p : Pair) : Prop extends Frame {p.z} {p.u}

def Apart (p q : Pair) : Prop := Disjoint p.scope q.scope

def row (p : Pair) (c : ℚ) : MarkRow := p.z.row - c • p.u.row

/-- The shape for a translated line of width `w`, at parameter `c`. -/
def line (p : Pair) (c w : ℚ) : Shape :=
  ⟨{p.z}, {p.u}, w • FMat.outer (p.row c)⟩

variable (p q : Pair) (c w c' w' : ℚ)

@[simp] lemma line_z : (p.line c w).z = {p.z} := rfl
@[simp] lemma line_u : (p.line c w).u = {p.u} := rfl
lemma line_w : (p.line c w).w = w • FMat.outer (p.row c) := rfl
@[simp] lemma line_scope : (p.line c w).scope = p.scope := rfl
@[simp] lemma line_same : (p.line c w).Same (p.line c' w') := ⟨rfl, rfl⟩
@[simp] lemma line_apart : (p.line c w).Apart (q.line c' w') ↔ p.Apart q := .rfl

@[simp] lemma z_mem : p.z ∈ p.scope := Finset.mem_union_left _ (Finset.mem_singleton_self _)
@[simp] lemma u_mem : p.u ∈ p.scope := Finset.mem_union_right _ (Finset.mem_singleton_self _)

@[simp] lemma row_zero : p.row 0 = p.z.row := by simp [row]

variable {p q c w c' w'}

@[symm] lemma Apart.symm (h : p.Apart q) : q.Apart p := Disjoint.symm h

lemma Apart.disjoint (h : p.Apart q) : Disjoint p.scope q.scope := h
lemma Apart.line (h : p.Apart q) : (p.line c w).Apart (q.line c' w') := h

lemma Apart.z (h : p.Apart q) : p.z ≠ q.z :=
  Finset.disjoint_iff_ne.mp h _ p.z_mem _ q.z_mem
lemma Apart.u (h : p.Apart q) : p.u ≠ q.u :=
  Finset.disjoint_iff_ne.mp h _ p.u_mem _ q.u_mem
lemma Apart.zu (h : p.Apart q) : p.z ≠ q.u :=
  Finset.disjoint_iff_ne.mp h _ p.z_mem _ q.u_mem
lemma Apart.uz (h : p.Apart q) : p.u ≠ q.z :=
  Finset.disjoint_iff_ne.mp h _ p.u_mem _ q.z_mem

lemma Valid.color_z (h : p.Valid) : p.z.color = .E := h.unif.1 p.z_mem
lemma Valid.div_z (h : p.Valid) : p.z.div = true := h.unif.2 p.z_mem
lemma Valid.color_u (h : p.Valid) : p.u.color = .E := h.unif.1 p.u_mem
lemma Valid.div_u (h : p.Valid) : p.u.div = true := h.unif.2 p.u_mem

lemma Valid.ne (h : p.Valid) : p.z ≠ p.u := Finset.disjoint_singleton.mp h.disj

end Pair

end OAI.NumberTheory.BSD.Mixed
