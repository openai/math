module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameIso

/-!
# Relabeling pure wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

section Matrix

variable {α β α' β' γ : Type*}

theorem moveMatrix_apply [DecidableEq β] (f : α → β) (i j) :
    moveMatrix f i j = if i = f j then 1 else 0 := by
  simp [moveMatrix]

theorem moveMatrix_id [DecidableEq α] : moveMatrix (@id α) = 1 := by
  ext i j; simp [moveMatrix, Matrix.one_apply]

theorem mul_moveMatrix [Fintype β] (g : Matrix γ β ℚ) (f : α → β) (i j) :
    (g * moveMatrix f) i j = g i (f j) := by
  classical
  simp [Matrix.mul_apply, moveMatrix_apply]

theorem moveMatrix_comp [Fintype β] (f : α → β) (g : β → γ) :
    moveMatrix (g ∘ f) = moveMatrix g * moveMatrix f := by
  ext i j; rw [mul_moveMatrix]; rfl

theorem moveMatrix_prod (f : α → α') (g : β → β') :
    moveMatrix (Prod.map f g) = Matrix.kronecker (moveMatrix f) (moveMatrix g) := by
  classical
  ext ⟨a', b'⟩ ⟨a,b⟩
  simp [moveMatrix_apply, Prod.ext_iff, Matrix.kroneckerMap_apply, ← ite_and, and_comm]

end Matrix

namespace Frame.Law

open scoped Ac
open Filter

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] {F : Frame c K}
variable {X Y Z X' Y' : PureWire c}
variable (h : F.Law)
include h

theorem move_congr {f g : (i : I) → X.idx i → Y.idx i} (e : ∀ᶠ i in c.U.f, f i = g i) :
    F.move X Y f = F.move X Y g :=
  h.map_congr (e.mono fun _ hi ↦ congrArg _ hi)

theorem move_id (X : PureWire c) : F.move X X (fun _ ↦ id) = aid _ := h.map_id _

theorem move_seq (he : X.Matches Y) (he' : Y.Matches Z)
    (f : (i : I) → X.idx i → Y.idx i) (g : (i : I) → Y.idx i → Z.idx i) :
    F.move X Y f ≫ₐ F.move Y Z g = F.move X Z (fun i ↦ g i ∘ f i) := by
  unfold Frame.move
  rw [← h.map_seq he he']
  exact h.map_congr (.of_forall fun i ↦
    letI := Fintype.ofFinite (Y.idx i)
    (moveMatrix_comp (f i) (g i)).symm)

theorem move_seq_eq_aid (he : X.Matches Y)
    (f : (i : I) → X.idx i → Y.idx i) (g : (i : I) → Y.idx i → X.idx i)
    (e : ∀ᶠ i in c.U.f, Function.LeftInverse (g i) (f i)) :
    F.move X Y f ≫ₐ F.move Y X g = aid _ := by
  rw [h.move_seq he he.symm, ← h.move_id]
  exact h.move_congr (e.mono fun _ hi ↦ funext hi)

theorem move_tensor (he : X.Matches X') (he' : Y.Matches Y')
    (f : (i : I) → X.idx i → X'.idx i) (g : (i : I) → Y.idx i → Y'.idx i) :
    F.move X X' f ⊗ₐ F.move Y Y' g ≫ₐ (F.mul _ _).hom =
      (F.mul X Y).hom ≫ₐ F.move _ (X'.tensor Y') (fun i ↦ Prod.map (f i) (g i)) := by
  unfold Frame.move
  rw [h.mul_nat he he']
  congr 1
  exact h.map_congr (.of_forall fun i ↦ (moveMatrix_prod (f i) (g i)).symm)

def moveIso (he : X.Matches Y) (f : (i : I) → X.idx i ≃ Y.idx i) : F.Iso X Y where
  hom := F.move _ _ (fun i ↦ f i)
  inv := F.move _ _ (fun i ↦ (f i).symm)
  hom_inv := h.move_seq_eq_aid he _ _ (.of_forall fun i ↦ (f i).left_inv)
  inv_hom := h.move_seq_eq_aid he.symm _ _ (.of_forall fun i ↦ (f i).right_inv)
  has_hom := has_map he _
  has_inv := has_map he.symm _

def assocIso (X Y Z : PureWire c) :
    F.Iso ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) :=
  h.moveIso (.of_forall fun _ ↦ add_assoc ..) (fun _ ↦ Equiv.prodAssoc ..)

def braidIso (X Y : PureWire c) : F.Iso (X.tensor Y) (Y.tensor X) :=
  h.moveIso (.of_forall fun _ ↦ add_comm ..) (fun _ ↦ Equiv.prodComm ..)

def lunitIso (X : PureWire c) : F.Iso (c.unit.tensor X) X :=
  h.moveIso (.of_forall fun _ ↦ zero_add _) (fun _ ↦ Equiv.punitProd _)

def runitIso (X : PureWire c) : F.Iso (X.tensor c.unit) X :=
  h.moveIso (.of_forall fun _ ↦ add_zero _) (fun _ ↦ Equiv.prodPUnit _)

end Frame.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
