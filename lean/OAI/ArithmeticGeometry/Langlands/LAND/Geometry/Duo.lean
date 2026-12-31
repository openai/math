module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Layout

/-!
# Pair of active blocks in a layout
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

structure Duo (I J K R : Type) where
  layout : I ⊕ (J ⊕ K) ≃ R

namespace Duo

open NumberTheory.Langlands

variable {I J K R L V : Type} (D : Duo I J K R)

def right : (I ⊕ J) ⊕ K ≃ R := (Equiv.sumAssoc ..).trans D.layout
def left : (I ⊕ K) ⊕ J ≃ R := (Equiv.sumAssoc ..).trans
  (((Equiv.refl _).sumCongr (Equiv.sumComm ..)).trans D.layout)
def both (t : J ⊕ K ≃ L) : I ⊕ L ≃ R :=
  ((Equiv.refl _).sumCongr t.symm).trans D.layout

def u (i : I) := D.layout (.inl i)
def v (j : J) := D.layout (.inr (.inl j))
def w (k : K) := D.layout (.inr (.inr k))

@[elab_as_elim] theorem cases {p : R → Prop} (hu : ∀ i, p (D.u i)) (hv : ∀ j, p (D.v j))
    (hw : ∀ k, p (D.w k)) (r : R) : p r := by
  obtain ⟨(i|j|k),rfl⟩ := D.layout.surjective r
  · exact hu _
  · exact hv _
  · exact hw _

theorem both_i (t : J ⊕ K ≃ L) (i : I) : D.u i = D.both t (.inl i) := rfl
theorem both_j (t : J ⊕ K ≃ L) (j : J) :
    D.v j = D.both t (.inr (t (.inl j))) := by simp [v,both]
theorem both_k (t : J ⊕ K ≃ L) (k : K) :
    D.w k = D.both t (.inr (t (.inr k))) := by simp [w,both]

theorem left_i (i : I) : D.u i = D.left (.inl (.inl i)) := rfl
theorem left_j (j : J) : D.v j = D.left (.inr j) := rfl
theorem left_k (k : K) : D.w k = D.left (.inl (.inr k)) := rfl
theorem right_i (i : I) : D.u i = D.right (.inl (.inl i)) := rfl
theorem right_j (j : J) : D.v j = D.right (.inl (.inr j)) := rfl
theorem right_k (k : K) : D.w k = D.right (.inr k) := rfl

theorem swap_invol (D : Duo I J J R) : Function.Involutive
    (route D.left D.right (.refl _)) := by
  intro r
  cases r using D.cases
  · rw [left_i, route_inl, Equiv.refl_apply, ← right_i, left_i, route_inl]
    rfl
  · rw [left_j, route_inr, ← right_k, left_k, route_inl]
    rfl
  · rw [left_k, route_inl, Equiv.refl_apply, ← right_j, left_j, route_inr]
    rfl

theorem partition {M : Type} [AddCommMonoid M] [Fintype I] [Fintype J] [Fintype K]
    [Fintype R] (f : R → M) :
    ∑ r, f r = (∑ i, f (D.u i)) + ((∑ j, f (D.v j)) + ∑ k, f (D.w k)) := by
  rw [← D.layout.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

@[simp] theorem tag_left_u (a b : V) (i : I) :
    tag D.left a b (D.u i) = a := by rw [left_i, tag_inl]
@[simp] theorem tag_left_v (a b : V) (j : J) :
    tag D.left a b (D.v j) = b := by rw [left_j, tag_inr]
@[simp] theorem tag_left_w (a b : V) (k : K) :
    tag D.left a b (D.w k) = a := by rw [left_k, tag_inl]
@[simp] theorem tag_right_u (a b : V) (i : I) :
    tag D.right a b (D.u i) = a := by rw [right_i, tag_inl]
@[simp] theorem tag_right_v (a b : V) (j : J) :
    tag D.right a b (D.v j) = a := by rw [right_j, tag_inl]
@[simp] theorem tag_right_w (a b : V) (k : K) :
    tag D.right a b (D.w k) = b := by rw [right_k, tag_inr]
@[simp] theorem tag_both_u (t : J ⊕ K ≃ L) (a b : V) (i : I) :
    tag (D.both t) a b (D.u i) = a := by rw [both_i D t, tag_inl]
@[simp] theorem tag_both_v (t : J ⊕ K ≃ L) (a b : V) (j : J) :
    tag (D.both t) a b (D.v j) = b := by rw [both_j D t, tag_inr]
@[simp] theorem tag_both_w (t : J ⊕ K ≃ L) (a b : V) (k : K) :
    tag (D.both t) a b (D.w k) = b := by rw [both_k D t, tag_inr]

def pair : (I → V) × ((J → V) × (K → V)) ≃ (R → V) :=
  ((Equiv.refl _).prodCongr (weave (.refl _))).trans (weave D.layout)

@[simp] theorem pair_u (x : (I → V) × ((J → V) × (K → V))) (i : I) :
    D.pair x (D.u i) = x.1 i := weave_inl ..
@[simp] theorem pair_v (x : (I → V) × ((J → V) × (K → V))) (j : J) :
    D.pair x (D.v j) = x.2.1 j := by
  rw [pair,v,Equiv.trans_apply, weave_inr]
  rfl
@[simp] theorem pair_w (x : (I → V) × ((J → V) × (K → V))) (k : K) :
    D.pair x (D.w k) = x.2.2 k := by
  rw [pair,w,Equiv.trans_apply, weave_inr]
  rfl

variable [Finite I] [Finite J] [Finite K] [Finite R] [Finite L] [Finite V] [Nonempty V]
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {A : Row C}

theorem pad_right (x : S (A.reps (K → V))) :
    pad S D.pair (S.tile (J → V) x) = pad S (weave D.right) x := by
  apply pad_tile _ _ _ (weave (.refl _))
  intro i j k
  funext r
  cases r using D.cases
  · rw [pair_u, right_i, weave_inl]; rfl
  · rw [pair_v, right_j, weave_inl]; rfl
  · rw [pair_w, right_k, weave_inr]

theorem pad_left (x : S (A.reps (J → V))) :
    pad S D.pair (S.gate (.ofEquiv (Equiv.prodComm ..)) (S.tile (K → V) x)) =
    pad S (weave D.left) x := by
  rw [pad_enter S (((Equiv.refl _).prodCongr (Equiv.prodComm ..)).trans D.pair) _ _
    (fun _ _ => rfl)]
  apply pad_tile _ _ _ (weave (.refl _))
  intro i k j
  change D.pair (i,j,k) = _
  funext r
  cases r using D.cases
  · rw [pair_u, left_i, weave_inl]; rfl
  · rw [pair_v, left_j, weave_inr]
  · rw [pair_w, left_k, weave_inl]; rfl

theorem pad_both (t : J ⊕ K ≃ L) (x : S (A.reps (L → V))) :
    pad S D.pair (S.gate (.ofEquiv (weave t).symm) x) =
    pad S (weave (D.both t)) x := by
  apply pad_enter
  intro i j
  funext r
  cases r using D.cases
  · rw [pair_u, both_i D t, weave_inl]
  · rw [pair_v, both_j D t, weave_inr]; rfl
  · rw [pair_w, both_k D t, weave_inr]; rfl

end Duo
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
