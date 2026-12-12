import OAI.Geometry.Skein.Lee.IsolatedStates

/-!
Equivalences of based tangles compose horizontally. Prepending an invertible complex reflects
homotopy of maps and simplicity of the space of maps.
-/

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching Contraction
  BasedComplex
open scoped Matrix Classical

structure BasedEquiv {I J : BasedBoundary} (M N : BasedComplex I J) where
  homotopyEquiv : HomotopyEquiv M.complex N.complex 0 0
  equiv : M.IsolatedState ≃ N.IsolatedState
  support_eq {x : M.IsolatedState} {y : N.IsolatedState} : homotopyEquiv.forward y.val x.val ≠ 0 → equiv x = y
  map_baseState : equiv M.baseState = N.baseState
  map_nand x y : equiv (M.nand x y) = N.nand (equiv x) (equiv y)

def unshiftEquiv {A B : Type} [Fintype A][Finite B]
  {M N : ChainComplex A B} {h q} (v : HomotopyEquiv M N h q) (e : h = 0)(f : q = 0) :
    HomotopyEquiv M N 0 0 :=
  ⟨v.forward, v.inverse, by subst_vars; exact v.forward_mem, by subst_vars; exact v.inverse_mem, v.left_inv, v.right_inv⟩

namespace BasedEquiv
variable {I J K : BasedBoundary} {M N H : BasedComplex I J} {U V : BasedComplex J K}

def ofBijective {S T : BasedComplex I J} {e : HomotopyEquiv S.complex T.complex 0 0}
    (p : S.IsolatedState→T.IsolatedState) (q : T.IsolatedState→S.IsolatedState) (l : ∀ x,
        q (p x) = x) (r : ∀ y, p (q y) = y)
    (d : ∀ (x : S.IsolatedState)(y : T.IsolatedState), e.forward y.val x.val ≠ 0→ p x = y)
      (a : p S.baseState = T.baseState)
    (b : ∀ x y, p (S.nand x y) = T.nand (p x) (p y)) : BasedEquiv S T :=
  ⟨e, ⟨p, q, l, r⟩, d _ _, a, b⟩

variable (m : BasedEquiv M N)

lemma mul_left_entry (g : M.complex.Matrices H.complex) {q} (h : g ∈ M.complex.Hom H.complex 0 q)
    (n : BasedEquiv H N) (x : M.IsolatedState) (y : H.IsolatedState) :
    (n.homotopyEquiv.forward*g) (n.equiv y).val x.val = n.homotopyEquiv.forward
      (n.equiv y).val y.val * g y.val x.val := by

  rw [BasedComplex.mul_isolated_entry h n.homotopyEquiv.forward_mem, Finset.sum_eq_single_of_mem y
      (Finset.mem_univ _)]
  rintro a _ d
  by_contra t; exact d (n.equiv.injective (n.support_eq (left_ne_zero_of_mul t)))

lemma mul_right_entry {g : N.complex.Matrices H.complex} {q} (h : g ∈ N.complex.Hom H.complex 0 q)
    (x : M.IsolatedState) (y : H.IsolatedState) :
    (g*m.homotopyEquiv.forward) y.val x.val = g y.val (m.equiv x).val*m.homotopyEquiv.forward
      (m.equiv x).val x.val := by
  rw [BasedComplex.mul_isolated_entry m.homotopyEquiv.forward_mem h, Finset.sum_eq_single_of_mem
      (m.equiv x) (Finset.mem_univ _)]
  rintro a _ d
  by_contra t; exact d (m.support_eq (right_ne_zero_of_mul t)).symm

lemma inverse_entry (x y : M.IsolatedState) :
    (m.homotopyEquiv.inverse y.val (m.equiv x).val * m.homotopyEquiv.forward
        (m.equiv x).val x.val) = if y.val = x.val then 1 else 0 := by
  rw [← m.mul_right_entry (show m.homotopyEquiv.inverse ∈ N.complex.Hom M.complex 0 0 from ?_) x y,
      m.homotopyEquiv.left_inv.eq_on_isolated x.prop y.prop, Matrix.one_apply]
  simpa using m.homotopyEquiv.inverse_mem

lemma nonzero (x : M.IsolatedState) : m.homotopyEquiv.forward (m.equiv x).val x.val ≠ 0 :=
  right_ne_zero_of_mul (ne_zero_of_eq_one ((m.inverse_entry x x).trans (ite_eq_left rfl)))

lemma compatible_image (x : M.IsolatedState) : M.Compatible N x (m.equiv x) :=
  BasedComplex.same_fill m.homotopyEquiv.forward_mem (m.nonzero _)

def symm : BasedEquiv N M where
 homotopyEquiv := unshiftEquiv m.homotopyEquiv.symm (by simp) (by simp)
 equiv := m.equiv.symm
 support_eq := by
   intro x y e; obtain ⟨x, rfl⟩ := m.equiv.surjective x
   have d := m.inverse_entry x y
   rw [m.equiv.symm_apply_apply]
   by_contra z
   rw [ite_eq_right (mt Subtype.ext (Ne.symm z))] at d
   exact mul_ne_zero e (m.nonzero _) d
 map_baseState := m.equiv.symm_apply_eq.mpr m.map_baseState.symm
 map_nand x y := m.equiv.symm_apply_eq.mpr (by rw [m.map_nand]; simp)

def trans (n : BasedEquiv N H) : BasedEquiv M H where
  homotopyEquiv := unshiftEquiv (m.homotopyEquiv.trans n.homotopyEquiv) (by simp) (by simp)
  equiv := m.equiv.trans n.equiv
  support_eq := by
    intro x y e
    change (n.homotopyEquiv.forward * m.homotopyEquiv.forward) y.val x.val ≠ 0 at e
    rw [m.mul_right_entry n.homotopyEquiv.forward_mem] at e
    exact n.support_eq (left_ne_zero_of_mul e)
  map_baseState := (congrArg n.equiv m.map_baseState).trans n.map_baseState
  map_nand x y := (congrArg n.equiv (m.map_nand x y)).trans (n.map_nand ..)

def refl (M : BasedComplex I J) : BasedEquiv M M :=
  ⟨HomotopyEquiv.refl _, Equiv.refl _, by
    intros x y e; change (1 : Matrices M.complex M.complex) y.val x.val ≠ 0 at e
    rw [Matrix.one_apply] at e; split at e
    · exact Subtype.ext (Eq.symm ‹y.val = x.val›)
    exact False.elim (e rfl), rfl, fun _ _ => rfl⟩

def composedImage (n : BasedEquiv U V) (x : (M⋆U).IsolatedState) : (N⋆V).IsolatedState :=
  N.glueState V (m.equiv (M.fst U x)) (n.equiv (M.snd U x))
    ((m.compatible_image _).2.symm.trans ((M.middle_colors_eq ..).trans (n.compatible_image _).1))

def horizontalComp (n : BasedEquiv U V) : BasedEquiv (M⋆U) (N⋆V) := by
  apply ofBijective (e := unshiftEquiv ((I.toBoundary.gluing ..).pairHomotopyEquiv m.homotopyEquiv
        n.homotopyEquiv) (by simp) (by simp))
    (m.composedImage n) (m.symm.composedImage n.symm)
  · intro x
    apply M.composedState_ext U <;> simp [composedImage, symm]
  · intro y
    apply N.composedState_ext V <;> simp [composedImage, symm]
  · intro x y h
    change tensorMap 0 m.homotopyEquiv.forward n.homotopyEquiv.forward y.val x.val ≠ 0 at h
    erw [tensorMap_at] at h

    apply N.composedState_ext V
    · rw [composedImage, fst_glue]; exact m.support_eq (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    · rw [composedImage, snd_glue]; exact n.support_eq (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  · apply N.composedState_ext V <;> simp [composedImage, BasedComplex.comp, m.map_baseState, n.map_baseState]
  · intro x y; apply N.composedState_ext V <;> simp [composedImage, BasedComplex.comp, nandComp, m.map_nand, n.map_nand]

def Thin (M : BasedComplex I J) := ∀ x y, M.Compatible M x y→x = y

lemma same_rev {x y : M.IsolatedState} {v : N.IsolatedState} (t : M.Compatible N x v)
    (u : M.Compatible N y v) :
    M.Compatible M x y :=
  ⟨t.1.trans u.1.symm, t.2.trans u.2.symm⟩

lemma same_cross {x : M.IsolatedState} {v w : N.IsolatedState} (t : M.Compatible N x v)
    (u : M.Compatible N x w) :
    N.Compatible N v w :=
  ⟨t.1.symm.trans u.1, t.2.symm.trans u.2⟩

variable {m}

private theorem exists_compatible {M N : BasedComplex I J}
    (v : HomotopyEquiv M.complex N.complex 0 0) (x : M.IsolatedState) :
    ∃ y : N.IsolatedState, M.Compatible N x y := by
  have H := v.left_inv.eq_on_isolated x.prop x.prop
  rw [BasedComplex.mul_isolated_entry v.forward_mem
      (by simpa using v.inverse_mem : v.inverse ∈ Hom N.complex M.complex 0 0), Matrix.one_apply_eq] at H
  obtain ⟨y, _, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one H)
  exact ⟨y, BasedComplex.same_fill v.forward_mem (right_ne_zero_of_mul e)⟩

def ofThin (v : HomotopyEquiv M.complex N.complex 0 0) (u : Thin M) (t : Thin N) :
    BasedEquiv M N := by
  let w := unshiftEquiv v.symm (by simp) (by simp)
  apply ofBijective (e := v) (fun x => (exists_compatible v x).choose)
    (fun y => (exists_compatible w y).choose)
  · intro x; exact u _ _ (same_rev ⟨(exists_compatible w _).choose_spec.left.symm, (exists_compatible w _).choose_spec.right.symm⟩
                         (exists_compatible v _).choose_spec)
  · intro y; exact t _ _ (same_cross (exists_compatible v _).choose_spec
        ⟨(exists_compatible w _).choose_spec.left.symm, (exists_compatible w _).choose_spec.right.symm⟩)
  · exact fun x y h => t _ _ (same_cross (exists_compatible v _).choose_spec
        (BasedComplex.same_fill v.forward_mem h))
  · exact t _ _ (same_cross (exists_compatible v _).choose_spec (M.basePair N).prop)
  · exact fun x y => t _ _ (same_cross (exists_compatible v _).choose_spec
         (M.nandPair N ⟨(_, _), (exists_compatible v x).choose_spec⟩ ⟨(_, _), (exists_compatible v y).choose_spec⟩).prop)

end BasedEquiv

def Equivalent {I} {J} (M N : BasedComplex I J) := Nonempty (BasedEquiv M N)

namespace Equivalent
variable {I J K : BasedBoundary} {M N H : BasedComplex I J} {U V : BasedComplex J K}

lemma refl (M : BasedComplex I J) : Equivalent M M := ⟨BasedEquiv.refl _⟩

lemma symm (h : Equivalent M N) : Equivalent N M := h.map BasedEquiv.symm

lemma trans (h : Equivalent M N) (i : Equivalent N H) : Equivalent M H := h.map2 BasedEquiv.trans i

lemma comp (h : Equivalent M N) (i : Equivalent U V) : Equivalent (M⋆U) (N⋆V) :=
  h.map2 BasedEquiv.horizontalComp i

end Equivalent

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.Tangle

noncomputable section

open Function Equiv Fintype Classical Complexes Complexes.Matching Boundary Complexes.GradedSum
  Complexes.ChainComplex Complexes.WeightedEmbedding
open scoped BigOperators Matrix
namespace Prepend

variable {A B C : Boundary} {M N : TangleComplex B C}
variable {U : TangleComplex A B} {V : TangleComplex B A}
variable {f g : M.Matrices N} {h q : ℤ}

abbrev attach (U : TangleComplex A B) := (Boundary.gluing A B C).left U

abbrev prepend (h : ℤ) (U : TangleComplex A B) (f : M.Matrices N) :=
  tensorMap h (1 : Matrices U U) f

lemma attaches (U : TangleComplex A B) (u : f ∈ M.Hom N h q) :
    prepend h U f ∈ Hom (U◇M) (U◇N) h q := (Prepend.attach U).map_mem_hom u

lemma leftUnitor_natural {f} (u : f ∈ M.Hom N h q) :
    (leftUnitor N).forward * prepend h (identityComplex B) f = f * (leftUnitor M).forward := by
  ext x y
  obtain ⟨i, rfl⟩ := (gradedLeftUnitor (M := N)).stateEquiv.surjective x
  change ((gradedLeftUnitor (M := N)).forwardMap * prepend h (identityComplex B) f) _ _ =
    (f * (gradedLeftUnitor (M := M)).forwardMap) _ _
  rw [GradedEquiv.forwardMap, GradedEquiv.forwardMap]
  erw [matrix_mul (prepend h (identityComplex B) f) _ _ _ i, mul_matrix]
  change 1 * tensorMap _ _ _ i y = f _ _ * 1
  rw [one_mul, mul_one]
  exact leftUnitor_entry _ (GradedSum.mem_filteredMaps_iff.mp ((mem_hom_iff ..).mp u).1).filtered i
    y

lemma assoc_prepend (h : ℤ) (U : TangleComplex A B) (V : TangleComplex B A) (f : M.Matrices N) :
    (associator V U N).forward * prepend h (V◇U) f
     = prepend h V (prepend h U f) * (associator V U M).forward := by
  have H := associator_natural (1 : V.Matrices V) (1 : U.Matrices U) f 0 h
  have a : tensorMap 0 (1 : V.Matrices V) (1 : U.Matrices U) = 1 := TensorOperation.tensor_id ..
  rw [zero_add, a] at H
  exact H

abbrev prependHomotopyEquiv (M : TangleComplex B C) {U W : TangleComplex A B}
    (e : HomotopyEquiv U W 0 0) :
    HomotopyEquiv (U◇M) (W◇M) 0 0 :=
  ((Boundary.gluing A B C).right M).toHomotopyEquiv e

lemma useHomotopyEquiv {W : TangleComplex A B} (e : HomotopyEquiv U W 0 0) (u : f ∈ M.Hom N h q) :
    (prependHomotopyEquiv N e).forward * prepend h U f =
      prepend h W f * (prependHomotopyEquiv M e).forward := by
  change (Boundary.gluing A B C).gradedTensorMap 0 e.forward (1 : N.Matrices N) *
    (Boundary.gluing A B C).gradedTensorMap h (1 : U.Matrices U) f
    = (Boundary.gluing A B C).gradedTensorMap h (1 : W.Matrices W) f * (Boundary.gluing A B C).gradedTensorMap 0 e.forward (1 : M.Matrices M)
  rw [(Boundary.gluing A B C).interchange one_filtered ((mem_hom_iff ..).mp u).1
      ((mem_hom_iff ..).mp e.forward_mem).1 one_filtered,
    (Boundary.gluing A B C).interchange ((mem_hom_iff ..).mp e.forward_mem).1 one_filtered one_filtered ((mem_hom_iff ..).mp u).1]
  simp

lemma reflects_homotopy (iso : HomotopyEquiv (V◇U) (identityComplex B) 0 0)
    (u : f ∈ M.Hom N h q) (v : g ∈ M.Hom N h q)
    (t : Homotopic (U◇M) (U◇N) h q (prepend h U f) (prepend h U g)) :
    Homotopic M N h q f g := by
  have k : Homotopic (V◇U◇M) (V◇U◇N) h q (prepend h V (prepend h U f))
      (prepend h V (prepend h U g)) := (Prepend.attach V).map_mul t
  have l : Homotopic ((V◇U)◇M) ((V◇U)◇N) h q (prepend h (V◇U) f) (prepend h (V◇U) g) := by
    let w := associator V U N
    apply (ChainComplex.homotopic_comp_iff w.forward w.inverse w.left_inv w.forward_mem
        w.inverse_mem (Prepend.attaches _ u) (Prepend.attaches _ v)).mp
    rw [show w = associator V U N from rfl, assoc_prepend, assoc_prepend]
    simpa only [add_zero, zero_add] using (k.precomp (associator V U M).forward_mem)
  have p :=
    shiftSquare (prependHomotopyEquiv M iso) (prependHomotopyEquiv N iso)
      (Prepend.useHomotopyEquiv iso u) (Prepend.useHomotopyEquiv iso v)
    (Prepend.attaches _ u) (Prepend.attaches _ v) l
  exact shiftSquare (leftUnitor M) (leftUnitor N) (leftUnitor_natural u)
    (leftUnitor_natural v) u v p

theorem reflectsSimple (iso : HomotopyEquiv (V◇U) (identityComplex B) 0 0)
    (i : UniqueUpToScalar (U◇M) (U◇N) h q)
    : UniqueUpToScalar M N h q :=
  UniqueUpToScalar.faithful (Prepend.attach U) (M := M) (N := N)
    (fun _ _ a b => Prepend.reflects_homotopy iso a b) i

end Prepend

end

end OAI.Geometry.Skein.Lee.Tangle
