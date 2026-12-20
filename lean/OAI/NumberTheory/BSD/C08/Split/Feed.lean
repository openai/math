module

public import OAI.NumberTheory.BSD.C08.Split.Channel
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Feed naturality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {A S U V U' V' B : C.Obj}

theorem feed_sq (q : A ⊗ₒ S ⟶ₒ B) {w : U ⟶ₒ S ⊗ₒ V} {w' : U' ⟶ₒ S ⊗ₒ V'}
    {f : U ⟶ₒ U'} {g : V ⟶ₒ V'} (h : Sq f (S.id ⊗ₕ g) w w') :
    Sq (A.id ⊗ₕ f) (B.id ⊗ₕ g) (feed q w) (feed q w') := by
  have h₂ := (assoc_sq A.id S.id g).vinv.flip
  rw [id_tens_id] at h₂
  exact ((Sq.vid A.id).tens h).horiz (h₂.horiz ((Sq.vid q).tens (Sq.hid g)))

theorem feed_comp (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V) (f : U' ⟶ₒ U) :
    feed q (w ∘ₒ f) = feed q w ∘ₒ A.id ⊗ₕ f := by
  simp [feed, Hom.assoc]

/-- Tensor an encoding by a spectator. -/
def extend (w : U ⟶ₒ S ⊗ₒ V) (Z : C.Obj) : U ⊗ₒ Z ⟶ₒ S ⊗ₒ V ⊗ₒ Z :=
  (assoc _ _ _).hom ∘ₒ w ⊗ₕ Z.id

theorem extend_sq {w : U ⟶ₒ S ⊗ₒ V} {w' : U' ⟶ₒ S ⊗ₒ V'}
    {f : U ⟶ₒ U'} {g : V ⟶ₒ V'} (h : Sq f (S.id ⊗ₕ g) w w') (Z : C.Obj) :
    Sq (f ⊗ₕ Z.id) (S.id ⊗ₕ g ⊗ₕ Z.id) (extend w Z) (extend w' Z) :=
  (h.tens (Sq.vid Z.id)).horiz (assoc_sq ..).flip

theorem feed_extend_sq (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V) (Z : C.Obj) :
    Sq (assoc A U Z).hom (assoc B V Z).hom (feed q w ⊗ₕ Z.id) (feed q (extend w Z)) := by
  have h₀ : Sq (assoc (A ⊗ₒ S) V Z).hom
      (A.id ⊗ₕ (assoc S V Z).hom ∘ₒ (assoc A (S ⊗ₒ V) Z).hom)
      (((assoc A S V).tens (.refl Z)).hom) (assoc A S (V ⊗ₒ Z)).hom := ⟨pentagon A S V Z⟩
  have h := h₀.hinv
  have hr : (Iso.refl Z).symm.hom = Z.id := by
    apply Hom.ext
    intro x
    exact (Iso.refl Z).apply_symm_apply x
  rw [Iso.tens_symm, Iso.tens_hom, hr] at h
  have h₂ : Sq (assoc A (S ⊗ₒ V) Z).hom (assoc (A ⊗ₒ S) V Z).hom
      ((assoc A S V).symm.hom ⊗ₕ Z.id)
      ((assoc A S (V ⊗ₒ Z)).symm.hom ∘ₒ A.id ⊗ₕ (assoc S V Z).hom) := ⟨h.w⟩
  have h₃ := (assoc_sq A.id w Z.id).horiz (h₂.horiz (assoc_sq q V.id Z.id))
  simpa only [feed, withTail, extend, Hom.assoc, Hom.tens_comp_tens,
    Hom.tens_comp_tens_assoc, id_tens_id, Hom.comp_id] using h₃

end OAI.NumberTheory.BSD.C08.Split
