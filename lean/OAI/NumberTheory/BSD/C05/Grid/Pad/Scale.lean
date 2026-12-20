module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Scaling

Tensor any padded family on the left by a coefficient object. Definitionally
postcomposition by `X.tensLeft` at each tier.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor]

namespace Pads

section

variable {X X' Y Y' Z Z' : C.Obj}

/-- Scaling a split isomorphism. -/
def scaleSplit (W : C.Obj) (s : Z ≅ₒ X ⊗ₒ Y) :
    W ⊗ₒ Z ≅ₒ (W ⊗ₒ X) ⊗ₒ Y :=
  ((Iso.refl W).tens s).trans (Obj.assoc W X Y).symm

lemma assoc_scaleSplit (W : C.Obj) (s : Z ≅ₒ X ⊗ₒ Y) :
    (Obj.assoc W X Y).hom ∘ₒ (scaleSplit W s).hom = W.id ⊗ₕ s.hom := by
  ext z; exact (Obj.assoc W X Y).apply_symm_apply _

lemma scaleSplit_nat {W W' : C.Obj} (q : W ⟶ₒ W') (s : Z ≅ₒ X ⊗ₒ Y) (s' : Z' ≅ₒ X' ⊗ₒ Y')
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') (k : s'.hom ∘ₒ h = f ⊗ₕ g ∘ₒ s.hom) :
    (scaleSplit W' s').hom ∘ₒ q ⊗ₕ h = (q ⊗ₕ f) ⊗ₕ g ∘ₒ (scaleSplit W s).hom :=
  let e : Sq s.hom s'.hom h (f ⊗ₕ g) := ⟨k⟩
  (((Sq.vid q).tens e).vert (assoc_sq q f g).vinv).w

lemma scaleSplit_coherence (W : C.Obj) {A B D : C.Obj}
    (s : A ≅ₒ X ⊗ₒ Y) (t : D ≅ₒ A ⊗ₒ Z) (u : D ≅ₒ X ⊗ₒ B) (v : B ≅ₒ Y ⊗ₒ Z)
    (h : (Obj.assoc X Y Z).hom ∘ₒ s.hom ⊗ₕ Z.id ∘ₒ t.hom = X.id ⊗ₕ v.hom ∘ₒ u.hom) :
    (Obj.assoc (W ⊗ₒ X) Y Z).hom ∘ₒ (scaleSplit W s).hom ⊗ₕ Z.id ∘ₒ (scaleSplit W t).hom =
      (W ⊗ₒ X).id ⊗ₕ v.hom ∘ₒ (scaleSplit W u).hom := by
  apply (Hom.cancel_left (Obj.assoc W X (Y ⊗ₒ Z)).injective).mp
  rw [← id_tens_id W X, (assoc_sq W.id X.id v.hom).w_assoc,
      assoc_scaleSplit, Hom.tens_comp_tens, ← h]
  rw [← Hom.assoc, ← pentagon, Hom.assoc, Hom.assoc,
      Hom.tens_comp_tens_assoc, assoc_scaleSplit, Hom.id_comp,
      (assoc_sq W.id s.hom Z.id).w_assoc, assoc_scaleSplit, Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

end
end Pads

variable {Λ : PadShape} {Q : FamShape Λ} {Y : Padding Λ C}

def Pads.scale {d : ∀ t, Rep (Q.shape t) C} (p : Pads Q Y d) (X : C.Obj) :
    Pads Q Y (fun t => (d t).post X.tensLeft) where
  split e {_ _ _} s := scaleSplit X (p.split e s)
  naturality e {_ _ _ _ _ _ _ _ _} s s' h ha hb hc :=
    scaleSplit_nat X.id _ _ _ _ _ (p.naturality e s s' h ha hb hc)
  assoc s₁ s₂ s₃ s₄ := scaleSplit_coherence X _ _ _ _ (p.assoc s₁ s₂ s₃ s₄)

namespace Family

/-- Scale an entire padded family: tensor on the left by an arbitrary object. -/
@[implicit_reducible]
def scale (D : Family Q Y) (X : C.Obj) : Family Q Y where
  tier t := (D.tier t).post X.tensLeft
  pads := D.pads.scale X

lemma scale_tier (D : Family Q Y) (X : C.Obj) (t) :
    (D.scale X).tier t = (D.tier t).post X.tensLeft := rfl

def Hom.scale {D E : Family Q Y} (φ : D.Hom E) (X : C.Obj) :
    (D.scale X).Hom (E.scale X) where
  tier t := (φ.tier t).post X.tensLeft
  comm e {_ _ _} s := Pads.scaleSplit_nat X.id _ _ _ _ _ (φ.comm e s)

end Family
end OAI.NumberTheory.BSD.C05
