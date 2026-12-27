module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Desk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Unmarked
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Promote

/-!
# Cloning a pack

An arithmetic pack averages cuts by summing after tensoring with
neutral factors (as weight or normalization). We make arbitrary such
packs in one freshly graded clone system. We stress that in order to
clone this way, the labels have to be known on the inputs to the pack.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.P2.Clone
open SharedCat Gauss H

variable {A : Arith.{0}}

open Subobject Functor.Monoidal in
private lemma tensor (d : Desk (TensorCat.of A.G))
    (len : ∀ z : (TensorCat.of A.G), ∃ w : d.D, len z = len w)
    (x w : A.C) (L : Cut x → Prop) (h : d.Covers (A.η.obj x) L) :
    d.Covers (A.η.obj (x ⊗ w)) (fun S => ∃ U, L U ∧ S = U ⊗ₖ (⊤ : Cut w)) := by
  apply ((h.tensor (len (A.η.obj w))).transport (μIso A.η x w).symm).sub
  rintro _ ⟨U,u,rfl⟩
  refine ⟨U,u,?_⟩
  rw [tensorCut, image_comp, ← push_comp, Iso.symm_hom, Iso.hom_inv_id, push_id]
  rfl

theorem Desk.Covers.cylinders {d : Desk (TensorCat.of A.G)}
    {x : A.C} {L : Cut x → Prop} (h : d.Covers (A.η.obj x) L) (w : A.C) :
    ∃ d' : Desk (TensorCat.of A.G),
      d'.Covers (A.η.obj (x ⊗ w)) (fun S => ∃ U, L U ∧ S = U ⊗ₖ (⊤ : Cut w)) := by
  obtain ⟨d',old,len⟩ := d.promote
  exact ⟨d',BSD.P2.Clone.tensor d' len x w L (old _ _ h)⟩

theorem Desk.packs (d : Desk (TensorCat.of A.G)) :
    ∃ d' : Desk (TensorCat.of A.G),
      ∀ {ι : Type} [Fintype ι] (x w : ι → A.C) (L : ∀ i, Cut (x i) → Prop),
      (∀ i, d.Covers (A.η.obj (x i)) (L i)) →
      d'.Covers (A.η.obj (⨁ fun i => x i ⊗ w i)) (fun S => ∃ U, (∀ i, L i (U i)) ∧ S = pack w U) := by
  obtain ⟨d',old,len⟩ := d.promote
  refine ⟨d', ?_⟩
  intro ι _ x w L h
  let b (i : ι) := x i ⊗ w i
  have f : IsSum (C := TensorCat.of A.G) (fun i => A.η.map (biproduct.ι b i)) :=
    ⟨blocks_top b, mass_biproduct b⟩
  apply (d'.covers_sum f (fun i => tensor d' len (x i) (w i) (L i) (old _ _ (h i)))).sub
  rintro _ ⟨U,u,rfl⟩
  exact ⟨_,fun i => ⟨U i,u i,rfl⟩,rfl⟩

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
