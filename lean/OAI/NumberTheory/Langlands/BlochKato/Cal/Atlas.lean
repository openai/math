module

import Mathlib.LinearAlgebra.Matrix.Trace

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Readings
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Circuit

/-!
# From adding incidences to circuits

This file isolates the algebraic rules of physical/complex wiring. `Atlas` is instantiated
later by `J`-saturation of the appropriate rays. The key rule is duality between heating a row
and cooling a column spanning its kernel, which lets us both compose gates (via alternating
stacking of rows then columns) and reduce the additive structure on gates to that of products
and coproducts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter Matrix

variable {I κ : Type}

structure Atlas (q : Filter I) (W : I → Type) [∀ i, CommRing (W i)] (E : κ → Type) where
  Hot {m n : Type} [Fintype m] [Fintype n] :
    Stack E m → (∀ i, Matrix n m (W i)) → Matrix n m ℂ → Prop
  Cold {m n : Type} [Fintype m] [Fintype n] :
    Stack E m → (∀ i, Matrix m n (W i)) → Matrix m n ℂ → Prop
  dual {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
    {A : ∀ i, Matrix n m (W i)} {B : ∀ i, Matrix m p (W i)} {M : Matrix n m ℂ} {N : Matrix m p ℂ} :
    (∀ᶠ i in q, Complement (A i) (B i)) → Complement M N → (Hot S A M ↔ Cold S B N)

  hot {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) : Hot (n := m) S 1 1
  hot_congr {m n : Type} [Fintype m] [Fintype n] {S : Stack E m}
    {A B : ∀ i, Matrix n m (W i)} {M N} :
    Hot S A M → (∀ᶠ i in q, A i = B i) → M = N → Hot S B N
  hot_stack {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
    {A : ∀ i, Matrix n m (W i)} {B : ∀ i, Matrix p m (W i)} {M N} :
    Hot S A M → Hot S B N →
    (∀ᶠ i in q, On (fromRows (A i) (B i))) → On (fromRows M N) →
    Hot S (fun i ↦ fromRows (A i) (B i)) (fromRows M N)
  hot_pad {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
    {A : ∀ i, Matrix n m (W i)} {M} (T : Stack E p) :
    Hot S A M ↔ Hot (S.sum T) (fun i ↦ fromCols (A i) 0) (fromCols M 0)

  cold {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) : Cold (n := m) S 1 1
  cold_congr {m n : Type} [Fintype m] [Fintype n] {S : Stack E m}
    {A B : ∀ i, Matrix m n (W i)} {M N} :
    Cold S A M → (∀ᶠ i in q, A i = B i) → M = N → Cold S B N
  cold_stack {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
    {A : ∀ i, Matrix m n (W i)} {B : ∀ i, Matrix m p (W i)} {M N} :
    Cold S A M → Cold S B N →
    (∀ᶠ i in q, Into (fromCols (A i) (B i))) → Into (fromCols M N) →
    Cold S (fun i ↦ fromCols (A i) (B i)) (fromCols M N)
  cold_pad {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {S : Stack E m}
    {A : ∀ i, Matrix m n (W i)} {M} (T : Stack E p) :
    Cold S A M ↔ Cold (S.sum T) (fun i ↦ fromRows (A i) 0) (fromRows M 0)

  hot_reindex {m n p r : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype r] {S : Stack E m}
    {A M} : Hot S A M → ∀ (s : m ≃ p) (t : n ≃ r),
    Hot (S.reindex s) (fun i ↦ reindex t s (A i)) (reindex t s M)
  cold_reindex {m n p r : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype r] {S : Stack E m}
    {B N} : Cold S B N → ∀ (s : m ≃ p) (t : n ≃ r),
    Cold (S.reindex s) (fun i ↦ reindex s t (B i)) (reindex s t N)

namespace Atlas

open scoped Classical

variable {q : Filter I} {W : I → Type} [∀ i, CommRing (W i)] {E : κ → Type}
variable (C : Atlas q W E)
variable {m n p r : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype r]
variable {S : Stack E m} {T : Stack E n} {U : Stack E p}

def Link (S : Stack E m) (T : Stack E n) (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop :=
  C.Hot (S.sum T) (fun i ↦ graph (A i)) (graph M)

lemma link_def [d : DecidableEq n] {A M} :
    C.Link S T A M ↔ C.Hot (S.sum T) (fun i ↦ graph (A i)) (graph M) := by
  obtain rfl : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  rfl

lemma link_col [DecidableEq m] {A M} :
    C.Link S T A M ↔ C.Cold (S.sum T) (fun i ↦ cgraph (A i)) (cgraph M) :=
  C.dual (.of_forall fun _ ↦ graph_complement _) (graph_complement _)

lemma hot_assoc {A : ∀ i, Matrix r m (W i)} {B : ∀ i, Matrix r n (W i)}
    {D : ∀ i, Matrix r p (W i)} {M N P}
    (h : C.Hot ((S.sum T).sum U) (fun i ↦ fromCols (fromCols (A i) (B i)) (D i))
      (fromCols (fromCols M N) P)) :
    C.Hot (S.sum (T.sum U)) (fun i ↦ fromCols (A i) (fromCols (B i) (D i)))
      (fromCols M (fromCols N P)) := by
  have h' := C.hot_reindex h (Equiv.sumAssoc ..) (Equiv.refl _)
  rw [Stack.mapAssoc] at h'
  refine C.hot_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext _ (_ | _ | _) <;> rfl

lemma hot_assoc' {A : ∀ i, Matrix r m (W i)} {B : ∀ i, Matrix r n (W i)}
    {D : ∀ i, Matrix r p (W i)} {M N P}
    (h : C.Hot (S.sum (T.sum U)) (fun i ↦ fromCols (A i) (fromCols (B i) (D i)))
      (fromCols M (fromCols N P))) :
    C.Hot ((S.sum T).sum U) (fun i ↦ fromCols (fromCols (A i) (B i)) (D i))
      (fromCols (fromCols M N) P) := by
  have h' := C.hot_reindex h (Equiv.sumAssoc ..).symm (Equiv.refl _)
  rw [Stack.mapAssoc'] at h'
  refine C.hot_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext _ ((_ | _) | _) <;> rfl

lemma hot_comm {A : ∀ i, Matrix r m (W i)} {B : ∀ i, Matrix r n (W i)}
    {M N}
    (h : C.Hot (S.sum T) (fun i ↦ fromCols (A i) (B i))
      (fromCols M N)) :
    C.Hot (T.sum S) (fun i ↦ fromCols (B i) (A i))
      (fromCols N M) := by
  have h' := C.hot_reindex h (Equiv.sumComm ..) (Equiv.refl _)
  rw [Stack.mapComm] at h'
  refine C.hot_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext _ (_ | _) <;> rfl

lemma cold_assoc {A : ∀ i, Matrix m r (W i)} {B : ∀ i, Matrix n r (W i)}
    {D : ∀ i, Matrix p r (W i)} {M N P}
    (h : C.Cold ((S.sum T).sum U) (fun i ↦ fromRows (fromRows (A i) (B i)) (D i))
      (fromRows (fromRows M N) P)) :
    C.Cold (S.sum (T.sum U)) (fun i ↦ fromRows (A i) (fromRows (B i) (D i)))
      (fromRows M (fromRows N P)) := by
  have h' := C.cold_reindex h (Equiv.sumAssoc ..) (Equiv.refl _)
  rw [Stack.mapAssoc] at h'
  refine C.cold_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext (_ | _ | _) _ <;> rfl

lemma cold_assoc' {A : ∀ i, Matrix m r (W i)} {B : ∀ i, Matrix n r (W i)}
    {D : ∀ i, Matrix p r (W i)} {M N P}
    (h : C.Cold (S.sum (T.sum U)) (fun i ↦ fromRows (A i) (fromRows (B i) (D i)))
      (fromRows M (fromRows N P))) :
    C.Cold ((S.sum T).sum U) (fun i ↦ fromRows (fromRows (A i) (B i)) (D i))
      (fromRows (fromRows M N) P) := by
  have h' := C.cold_reindex h (Equiv.sumAssoc ..).symm (Equiv.refl _)
  rw [Stack.mapAssoc'] at h'
  refine C.cold_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext ((_ | _) | _) _ <;> rfl

lemma cold_comm {A : ∀ i, Matrix m r (W i)} {B : ∀ i, Matrix n r (W i)}
    {M N}
    (h : C.Cold (S.sum T) (fun i ↦ fromRows (A i) (B i))
      (fromRows M N)) :
    C.Cold (T.sum S) (fun i ↦ fromRows (B i) (A i))
      (fromRows N M) := by
  have h' := C.cold_reindex h (Equiv.sumComm ..) (Equiv.refl _)
  rw [Stack.mapComm] at h'
  refine C.cold_congr h' (.of_forall fun _ ↦ ?_) ?_
    <;> ext (_ | _) _ <;> rfl

lemma link_congr {A B M N} (h : C.Link S T A M) (he : ∀ᶠ i in q, A i = B i) (he' : M = N) :
    C.Link S T B N :=
  C.hot_congr h (he.mono fun _ e ↦ by rw [e]) (by rw [he'])

lemma link_zero (S : Stack E m) (T : Stack E n) : C.Link S T 0 0 := by
  simpa only [C.link_def, graph, Pi.zero_apply, Pi.one_apply, neg_zero] using
    C.hot_comm ((C.hot_pad S).mp (C.hot T))

private lemma flipCompl {R : Type*} [CommRing R] [DecidableEq m]
    {A : Matrix n m R} {B : Matrix m n R} (ba : B * A = 1)
    (hcard : Fintype.card m = Fintype.card n) :
    Complement (graph B) (fromRows A 1) := by
  refine ⟨on_graph _, ?_, by rw [Fintype.card_sum, hcard], ?_⟩
  · refine Into.of_left (fromCols B 0) ?_
    rw [fromCols_mul_fromRows, ba, Matrix.zero_mul, add_zero]
  · rw [graph, fromCols_mul_fromRows, Matrix.neg_mul, ba, Matrix.one_mul, neg_add_cancel]

lemma link_inv [DecidableEq m] [DecidableEq n]
    {A M} {B : ∀ i, Matrix m n (W i)} {N : Matrix m n ℂ}
    (ha : C.Link S T A M) (he : ∀ᶠ i in q, A i * B i = 1 ∧ B i * A i = 1)
    (hm : M * N = 1) (hn : N * M = 1) :
    C.Link T S B N := by
  have hc : Fintype.card m = Fintype.card n := by
    have h := trace_mul_comm N M
    rw [hn, hm, trace_one, trace_one] at h
    exact_mod_cast h
  rw [C.link_def, C.dual _ (flipCompl hn hc)]
  · exact C.cold_comm (C.link_col.mp ha)
  · exact he.mono fun i h ↦ flipCompl h.2 hc

lemma link_mul {B N A M} (hb : C.Link T U B N) (ha : C.Link S T A M) :
    C.Link S U (fun i ↦ B i * A i) (N * M) := by
  rw [C.link_def] at ha hb
  unfold graph at ha hb
  have h₁ := C.hot_comm (C.hot_assoc ((C.hot_pad U).mp (C.hot_comm ha)))
  have h₂ := C.hot_assoc' (C.hot_comm ((C.hot_pad S).mp (C.hot_comm hb)))
  have hk := C.hot_stack h₁ h₂ (.of_forall fun i ↦ (stackRows_complement _ _).onto)
    (stackRows_complement _ _).onto
  have hj := (C.dual (.of_forall fun i ↦ stackRows_complement _ _) (stackRows_complement _ _)).mp hk
  have hp := C.cold_comm ((C.cold_pad (S.sum U)).mp (C.cold T))
  have hjp := C.cold_stack hj hp (.of_forall fun i ↦ (stackCols_complement _ _).into)
    (stackCols_complement _ _).into
  have h := (C.dual (.of_forall fun i ↦ stackCols_complement _ _)
    (stackCols_complement _ _)).mpr hjp
  exact (C.hot_pad T).mpr h

omit [Fintype m] [Fintype n] [Fintype p] in
private lemma graphRows {R : Type*} [CommRing R] [DecidableEq n] [DecidableEq p]
    (A : Matrix n m R) (B : Matrix p m R) :
    graph (fromRows A B) =
      fromRows (fromCols (-A) (fromCols 1 0)) (fromCols (-B) (fromCols 0 1)) := by
  ext (_|_) (_|_|_) <;> simp [graph, one_apply]

omit [Fintype m] [Fintype n] [Fintype p] in
private lemma cgraphCols {R : Type*} [CommRing R] [DecidableEq m] [DecidableEq n]
    (A : Matrix p m R) (B : Matrix p n R) :
    cgraph (fromCols A B) =
      fromCols (fromRows (fromRows 1 0) A) (fromRows (fromRows 0 1) B) := by
  ext ((_|_)|_) (_|_) <;> simp [cgraph, one_apply]

lemma link_rows {A M B N} (ha : C.Link S T A M) (hb : C.Link S U B N) :
    C.Link S (T.sum U) (fun i ↦ fromRows (A i) (B i)) (fromRows M N) := by
  rw [C.link_def] at ha hb ⊢
  unfold graph at ha hb
  simp only [graphRows]
  apply C.hot_stack
  · exact C.hot_assoc ((C.hot_pad U).mp ha)
  · exact C.hot_assoc (C.hot_comm (C.hot_assoc ((C.hot_pad T).mp (C.hot_comm hb))))
  · refine .of_forall fun i ↦ ?_
    rw [← graphRows]; apply on_graph
  · rw [← graphRows]; apply on_graph

lemma link_cols {A M B N} (ha : C.Link S U A M) (hb : C.Link T U B N) :
    C.Link (S.sum T) U (fun i ↦ fromCols (A i) (B i)) (fromCols M N) := by
  rw [C.link_col] at ha hb ⊢
  unfold cgraph at ha hb
  simp only [cgraphCols]
  apply C.cold_stack
  · exact C.cold_comm (C.cold_assoc ((C.cold_pad T).mp (C.cold_comm ha)))
  · exact C.cold_assoc' (C.cold_comm ((C.cold_pad S).mp hb))
  · refine .of_forall fun i ↦ ?_
    rw [← cgraphCols]; apply into_cgraph
  · rw [← cgraphCols]; apply into_cgraph

lemma link_reindex {A M} (ha : C.Link S T A M) (s : m ≃ p) (t : n ≃ r) :
    C.Link (S.reindex s) (T.reindex t) (fun i ↦ reindex t s (A i)) (reindex t s M) := by
  have h := C.hot_reindex ha (Equiv.sumCongr s t) t
  rw [Stack.mapSplit] at h
  rw [C.link_def]
  refine C.hot_congr h (.of_forall fun i ↦ ?_) ?_ <;>
    ext _ (_|_) <;> simp [graph, reindex_apply, one_apply]

def IdLinks : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m), C.Link S S 1 1

def circuit (h : C.IdLinks) : Circuit q W E where
  allows := C.Link
  congr := C.link_congr
  zero := C.link_zero
  id := h
  mul := C.link_mul
  inv := C.link_inv
  rows := C.link_rows
  cols := C.link_cols
  reindex := C.link_reindex

lemma id_of_link_iso [DecidableEq m] [DecidableEq n]
    {A M} {B : ∀ i, Matrix m n (W i)} {N : Matrix m n ℂ}
    (ha : C.Link S T A M) (he : ∀ᶠ i in q, A i * B i = 1 ∧ B i * A i = 1)
    (hm : M * N = 1) (hn : N * M = 1) :
    C.Link S S 1 1 :=
  C.link_congr (C.link_mul (C.link_inv ha he hm hn) ha) (he.mono fun _ ↦ And.right) hn

lemma id_sum [DecidableEq m] [DecidableEq n] (h : C.Link S S 1 1) (k : C.Link T T 1 1) :
    C.Link (S.sum T) (S.sum T) 1 1 := by
  simpa [fromRows_fromCols_eq_fromBlocks] using!
    C.link_rows (C.link_cols h (C.link_zero T S)) (C.link_cols (C.link_zero S T) k)

lemma id_reindex [DecidableEq m] [DecidableEq n] (h : C.Link S S 1 1) (s : m ≃ n) :
    C.Link (S.reindex s) (S.reindex s) 1 1 := by
  simpa using! C.link_reindex h s s

lemma idLinks_of_single [∀ k, Nonempty (E k)] [∀ k, Fintype (E k)]
    (h : ∀ k [DecidableEq (E k)], C.Link (.single E k) (.single E k) 1 1) :
    C.IdLinks := by
  intro m fm dm S
  induction m, fm, S using Stack.induction generalizing dm with
  | nil =>
    exact C.link_congr (C.link_zero ..) (.of_forall fun _ ↦ Subsingleton.elim ..)
      (Subsingleton.elim ..)
  | single => exact h _
  | @sum m n _ _ _ _ h k =>
    have e : dm = instDecidableEqSum := Subsingleton.elim ..
    subst dm
    exact C.id_sum h k
  | reindex h e => exact C.id_reindex h e

end Atlas
end OAI.NumberTheory.Langlands.BlochKato.Cal
