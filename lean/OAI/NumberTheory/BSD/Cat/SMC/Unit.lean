module
public import OAI.NumberTheory.BSD.Cat.SMC

/-!
# Some coherence equalities involving a tensor unit

We record left and right analogues of the triangle, equality of
the unitors at the unit, and simplifications of braids involving
the unit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Cat.SMC.Obj

variable {C : SMC} [C.Tensor]

theorem unit_tens_cancel {X Y : C.Obj} {f g : X ⟶ˢ Y}
    (h : C.unit.id ⊗ʰ f = C.unit.id ⊗ʰ g) : f = g :=
  X.unitLeft.cancel_right (by rw [← unitLeft_nat, ← unitLeft_nat, h])

theorem tens_unit_cancel {X Y : C.Obj} {f g : X ⟶ˢ Y}
    (h : f ⊗ʰ C.unit.id = g ⊗ʰ C.unit.id) : f = g :=
  X.unitRight.cancel_right (by rw [← unitRight_nat, ← unitRight_nat, h])

private theorem tri (X Y : C.Obj) :
    X.id ⊗ʰ Y.unitLeft.hom ∘ˢ (assoc X C.unit Y).hom = X.unitRight.hom ⊗ʰ Y.id :=
  Tensor.triangle X Y

private theorem pent (W X Y Z : C.Obj) :
    W.id ⊗ʰ (assoc X Y Z).hom ∘ˢ (assoc W (X ⊗ˢ Y) Z).hom ∘ˢ
      (assoc W X Y).hom ⊗ʰ Z.id =
    (assoc W X (Y ⊗ˢ Z)).hom ∘ˢ (assoc (W ⊗ˢ X) Y Z).hom :=
  Tensor.pentagon W X Y Z


theorem unitLeft_tens (X Y : C.Obj) :
    (X ⊗ˢ Y).unitLeft.hom ∘ˢ (assoc C.unit X Y).hom = X.unitLeft.hom ⊗ʰ Y.id := by
  apply unit_tens_cancel
  apply (assoc C.unit (C.unit ⊗ˢ X) Y).cancel_right
  apply ((assoc C.unit C.unit X).tens (.refl Y)).cancel_right
  have e :
      C.unit.id ⊗ʰ ((X ⊗ˢ Y).unitLeft.hom ∘ˢ (assoc C.unit X Y).hom) =
      C.unit.id ⊗ʰ (X ⊗ˢ Y).unitLeft.hom ∘ˢ C.unit.id ⊗ʰ (assoc C.unit X Y).hom := by simp
  rw [e, Iso.tens_hom, Iso.refl_hom]
  simp only [Hom.assoc]
  rw [pent, ← Hom.assoc, tri]
  rw [← Hom.assoc, ← assoc_nat, Hom.assoc, Hom.tens_comp_tens, tri, Hom.id_comp,
    assoc_nat, id_tens_id]

theorem unitRight_tens (X Y : C.Obj) :
    (X ⊗ˢ Y).unitRight.hom = X.id ⊗ʰ Y.unitRight.hom ∘ˢ (assoc X Y C.unit).hom := by
  apply tens_unit_cancel
  apply (assoc X Y C.unit).cancel_left
  rw [← tri]
  have e :
      (X.id ⊗ʰ Y.unitRight.hom ∘ˢ (assoc X Y C.unit).hom) ⊗ʰ C.unit.id =
      (X.id ⊗ʰ Y.unitRight.hom) ⊗ʰ C.unit.id ∘ˢ (assoc X Y C.unit).hom ⊗ʰ C.unit.id := by simp
  rw [e]
  rw [← id_tens_id, ← Hom.assoc, assoc_nat, Hom.assoc, ← pent]
  rw [Hom.tens_comp_tens_assoc, tri, Hom.id_comp, ← Hom.assoc, ← assoc_nat, Hom.assoc]

theorem unitLeft_unit (C : SMC) [C.Tensor] : C.unit.unitLeft = C.unit.unitRight := by
  have e : C.unit.id ⊗ʰ C.unit.unitLeft.hom = (C.unit ⊗ˢ C.unit).unitLeft.hom :=
    C.unit.unitLeft.cancel_left (unitLeft_nat _)
  apply Iso.ext
  apply tens_unit_cancel
  rw [← tri, e, unitLeft_tens]

private theorem hex (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ˢ (braid X (Y ⊗ˢ Z)).hom ∘ˢ (assoc X Y Z).hom =
    Y.id ⊗ʰ (braid X Z).hom ∘ˢ (assoc Y X Z).hom ∘ˢ (braid X Y).hom ⊗ʰ Z.id :=
  Tensor.hexagon X Y Z

theorem braid_unit (X : C.Obj) :
    X.unitLeft.hom ∘ˢ (braid X C.unit).hom = X.unitRight.hom := by
  have h := congrArg (fun f => (C.unit ⊗ˢ X).unitLeft.hom ∘ˢ f) (hex X C.unit C.unit)
  rw [← Hom.assoc, unitLeft_tens, ← Hom.assoc, ← braid_nat, Hom.assoc, tri] at h
  rw [← Hom.assoc, unitLeft_nat, Hom.assoc] at h
  have h' := (braid X C.unit).cancel_left h
  rw [← Hom.assoc, unitLeft_tens, Hom.tens_comp_tens, Hom.id_comp] at h'
  exact tens_unit_cancel h'.symm

theorem unit_braid (X : C.Obj) :
    X.unitRight.hom ∘ˢ (braid C.unit X).hom = X.unitLeft.hom := by
  have h : (braid X C.unit).hom ∘ˢ (braid C.unit X).hom = (C.unit ⊗ˢ X).id :=
    Tensor.symmetry _ _
  rw [← braid_unit, Hom.assoc, h, Hom.comp_id]

theorem unit_braid_unit (C : SMC) [C.Tensor] :
    (braid C.unit C.unit).hom = (C.unit ⊗ˢ C.unit).id :=
  C.unit.unitLeft.cancel_left (by rw [braid_unit, unitLeft_unit, Hom.comp_id])


/-- Coaction by the unit, coherent with further splitting. -/
theorem coact_unit (X : C.Obj) :
    X.id ⊗ʰ C.unit.unitRight.inv =
      (assoc X C.unit C.unit).hom ∘ˢ X.unitRight.inv ⊗ʰ C.unit.id := by
  apply ((Iso.refl X).tens C.unit.unitRight).cancel_left
  rw [Iso.tens_hom, Iso.refl_hom, ← Hom.assoc, ← unitLeft_unit, tri]
  simp

end OAI.NumberTheory.BSD.Cat.SMC.Obj
