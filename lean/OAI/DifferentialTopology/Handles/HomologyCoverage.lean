module

public import OAI.DifferentialTopology.Handles.NormalCollapse
public import OAI.DifferentialTopology.Handles.BoundaryComponents

/-! Conditions for attachment classes to generate homology. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I J : Type} [Fintype J]

abbrev integerColumns (I J : Type) := J → I → ℤ
variable [DecidableEq I] {A : integerColumns I J}

def basisVector (i : I) (u : I) : ℤ := if u = i then 1 else 0
def columnCombination (A : integerColumns I J) (t : J → ℤ) : I → ℤ :=
   fun i => ∑ j, t j * A j i
def SpansBasis (A : integerColumns I J) := ∀ i, ∃ t, columnCombination A t = basisVector i

variable [Fintype I]
variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {l : FramedTwoSpheres I M} {p : FramedTwoSpheres J M} {D : I → M → twoSphere}

def intersectionMatrix (D : I → M → twoSphere) (p : FramedTwoSpheres J M) : integerColumns I J :=
   fun j i => degreeHom (D i) (sphereClass (coreSphere p j))

omit [CompactSpace Y] in
lemma NormalCollapse.spansBasis_intersectionMatrix
 [Nonempty M]
 {f : UniformAttachingMaps I 2 3 X} {g : UniformAttachingMaps J 2 3 Y}
 {u : M → X} {v : M → Y}
 (d : SphereExtensionProperty M 1)
 (a : FramedSurgery l f u)
 (b : FramedSurgery p g v)
 (w : TraceExtensionProperty 3 (a.trace.withCylinder.reverse •• b.trace.withCylinder))
 (e : SphereExtensionProperty ↥(openExterior l) 2)
 (m : ∀ i, NormalCollapse l i (D i)) :
 SpansBasis (intersectionMatrix D p) := by
 intro i
 obtain ⟨q, h, j⟩ := a.sourceAdmissible.dual_sphere_degree e i
 obtain ⟨t, s, y⟩ := span_of_attaching_classes d a b w h
 refine ⟨s, funext fun r => (Eq.trans ?_ (j r _ (m r)))⟩
 rw [y, map_add, map_sum, map_sum]
 simp [map_smul, (m r).degreeHom_coreClass a.sourceAdmissible, intersectionMatrix, columnCombination]

/-- Predicates admitting column operations. -/
structure ClosedUnderColumnOperations (P : integerColumns I J → Prop) [DecidableEq J] : Prop where
 nonempty : ∃ A, P A
 spans : ∀ {A}, P A → SpansBasis A
 negClosed : ∀ {A}, P A → ∀ j, P (update A j (-A j))
 slideClosed : ∀ {A}, P A → ∀ j k, j ≠ k → P (update A j (A j + A k))

def ContainsBasisVectors (A : integerColumns I J) (s : Finset I) := ∀ i ∈ s, basisVector i ∈ range A

variable [DecidableEq J] {P : integerColumns I J → Prop}

omit [Fintype I] in
lemma ClosedUnderColumnOperations.add_signed_column
 (o : ClosedUnderColumnOperations P) (p : P A)
 {u : ℤ} (q : u = 1 ∨ u = -1)
 {j k} (v : j ≠ k) :
 P (update A j (A j + fun r => u * A k r)) := by
 rcases q with rfl | rfl
 · simp only [one_mul]; exact o.slideClosed p _ _ v
 have a := o.negClosed (o.slideClosed (o.negClosed p j) _ _ v) j
 rw [show (fun r => -1 * A k r) = -A k by ext; simp]; simpa [Ne.symm v, add_comm] using a

omit [Fintype J] [Fintype I] in
lemma ContainsBasisVectors.preserved_by_update
 {s : Finset I} {i : I} (h : i ∉ s)
 (e : ContainsBasisVectors A s)
 {j} (b : A j i ≠ 0) (c : I → ℤ) :
   ContainsBasisVectors (update A j c) s := by
 intro t a
 obtain ⟨k, v⟩ := e t a
 have w : k ≠ j := by
   intro m
   subst k
   have y : i ≠ t := fun z => h (z.symm ▸ a)
   exact b ((congr_fun v i).trans (ite_eq_right y))
 exact ⟨k, by simp [w, v]⟩

omit [DecidableEq I] [Fintype I] in
lemma columnCombination_step (A : integerColumns I J)
 {j k} (q : j ≠ k) (u : ℤ) (t : J → ℤ) :
   columnCombination (update A j (A j + fun r => u*A k r)) (update t k (t k-u*t j)) = columnCombination A t := by
 unfold columnCombination; ext i
 have e (f : J → ℤ) := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
 have v (f : J → ℤ) := Finset.add_sum_erase (Finset.univ.erase j) f
    (Finset.mem_erase.mpr ⟨q.symm, Finset.mem_univ k⟩)
 rw [← e,←e (fun j => t j * A j i),←v,←v (fun j => t j * A j i)]
 rw [←add_assoc,←add_assoc]
 congr 1
 · simp only [update_of_ne q, update_of_ne q.symm, update_self, Pi.add_apply]
   ring
 apply Finset.sum_congr rfl
 intro x h
 simp [update_of_ne (Finset.mem_erase.mp h).1,
    update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1]

omit [Fintype I] in
lemma exists_signed_difference_smaller {a b : ℤ} (p : a ≠ 0) (q : a.natAbs ≤ b.natAbs) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ (b-u*a).natAbs < b.natAbs := by
 by_cases v : (0<a ↔ 0<b)
 · exact ⟨1,.inl rfl, by omega⟩
 exact ⟨-1,.inr rfl, by omega⟩

def sumNatAbs (t : J → ℤ) := ∑ j, (t j).natAbs

omit [Fintype I] in
lemma ClosedUnderColumnOperations.reduce_coefficient_norm
 {s : Finset I} {i}
 (o : ClosedUnderColumnOperations P)
 (p : P A) (g : ContainsBasisVectors A s) (h : i ∉ s)
 (t : J → ℤ)
 {j k} (q : j ≠ k) (a : t j ≠ 0)
 (b : (t j).natAbs ≤ (t k).natAbs) (c : A j i ≠ 0) :
 ∃ B, P B ∧ ContainsBasisVectors B s ∧ ∃ u, sumNatAbs u < sumNatAbs t ∧ columnCombination B u = columnCombination A t := by
 obtain ⟨u, e, v⟩ := exists_signed_difference_smaller a b
 refine ⟨_, o.add_signed_column p e q, ContainsBasisVectors.preserved_by_update h g c _, _,?_, columnCombination_step _ q u _⟩
 refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, by simpa using v⟩
 intro z _
 by_cases w : z = k
 · simpa [w] using v.le
 simp [w]

omit [Fintype I] in
lemma ClosedUnderColumnOperations.insert_basisVector {A : integerColumns I J}
 {s : Finset I} {i}
 (o : ClosedUnderColumnOperations P)
 (p : P A) (g : ContainsBasisVectors A s) (h : i ∉ s)
 {t : J → ℤ} (y : columnCombination A t = basisVector i) :
 ∃ B, P B ∧ ContainsBasisVectors B (insert i s) := by
 suffices k :
  (∀ k j, A j i ≠ 0 → t j ≠ 0 → j ≠ k → (t k).natAbs < (t j).natAbs) →
    ∃ B, P B ∧ ContainsBasisVectors B (insert i s) by
   by_cases w : ∀ k j, A j i ≠ 0 → t j ≠ 0 → j ≠ k → (t k).natAbs < (t j).natAbs
   · exact k w
   push Not at w
   obtain ⟨_, _, c, a, q, b⟩ := w
   obtain ⟨B, d, v, u, e, l⟩ := o.reduce_coefficient_norm p g h _ q a b c
   exact o.insert_basisVector d v h (l.trans y)

 intro k
 have m (r) := congr_fun y r
 have f := m i
 simp only [columnCombination, basisVector, ite_true] at f
 obtain ⟨j, _, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f.trans_ne one_ne_zero)
 simp only [mul_ne_zero_iff] at a
 have d (r) (w : r ≠ j) : t r*A r i = 0 := by
    by_contra h
    simp only [mul_ne_zero_iff] at h
    exact (k _ _ h.2 h.1 w).not_ge (k _ _ a.2 a.1 w.symm).le
 rw [Finset.sum_eq_single j (fun r _ => d r) (by simp)] at f
 have e (r) (v : r ≠ j) : t r = 0 := by
    have n := k _ _ a.2 a.1 v.symm
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp f with w|w <;> omega
 have u (r) := (Finset.sum_eq_single (s := Finset.univ) (f := fun j => t j*A j r)
     j (fun z _ q => by simp [e z q]) (by simp)).symm.trans (m r)

 rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp f with w|w
 · have l : A j = basisVector i := funext fun r => by simpa [w.1] using u r
   exact ⟨_, p, fun _ mem => (Finset.mem_insert.mp mem).elim (by rintro rfl; exact ⟨_, l⟩) (g _)⟩
 have l : (update A j (-A j)) j = basisVector i := funext fun r => by simpa [w.1] using u r
 exact ⟨_, o.negClosed p j, fun _ mem =>
    (Finset.mem_insert.mp mem).elim (by rintro rfl; exact ⟨_, l⟩)
     ((ContainsBasisVectors.preserved_by_update h g a.2 _) _)⟩
termination_by sumNatAbs t

omit [Fintype I] in
lemma basisVector_inj : Injective (basisVector (I := I)) := by
 intro i j e
 by_contra w
 simpa [basisVector, w] using congr_fun e i

lemma ClosedUnderColumnOperations.exists_injection_of_basis (o : ClosedUnderColumnOperations P) :
   ∃ A, P A ∧ ∃ f : I → J, Injective f ∧ ∀ i, A (f i) = basisVector i := by
 suffices k : ∀ s,∃ A, P A ∧ ContainsBasisVectors A s by
    obtain ⟨A, d, v⟩ := k Finset.univ
    choose f e using (fun i => v i (Finset.mem_univ _))
    exact ⟨_, d, f, fun i j h => basisVector_inj ((e _).symm.trans ((congr_arg _ h).trans (e _))), e⟩
 intro s
 induction s using Finset.induction_on with
 | empty =>
    exact o.nonempty.imp fun _ q => ⟨q, fun _ h => by simp at h⟩
 | @insert i s u ih =>
    obtain ⟨A, d, v⟩ := ih
    obtain ⟨_, m⟩ := o.spans d i
    exact o.insert_basisVector d v u m

lemma ClosedUnderColumnOperations.exists_reindexing_by_basis (o : ClosedUnderColumnOperations P)
    {Q : integerColumns J I → Prop}
   (u : ClosedUnderColumnOperations Q) :
   ∃ A, P A ∧ ∃ f : I ≃ J,∀ i, A (f i) = basisVector i := by
 obtain ⟨_, a, f, b, c⟩ := o.exists_injection_of_basis
 obtain ⟨_, _, _, d, _⟩ := u.exists_injection_of_basis
 have e := le_antisymm (Fintype.card_le_of_injective _ b) (Fintype.card_le_of_injective _ d)
 exact ⟨_, a, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨b, e⟩), c⟩

end DifferentialTopology.Handles

end

end

end OAI
