module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Leg.Slide

/-!
# The (X→Y) corner on X⊕Y
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open Leg

/-- A corner move. -/
def rise (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) :
    Mor (bip X Y ⊗ₒ B) (bip X Y ⊗ₒ B') :=
  bip.fst ▷ₐ B ≫ₐ f ≫ₐ bip.inr ▷ₐ B'

theorem rise_add (f g : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) :
    rise (f+g) = rise f + rise g := by simp only [rise, Mor.add_seq, Mor.seq_add]

theorem rise_zero : rise (0 : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) = 0 := by simp [rise]

theorem rise_pre (g : Mor B B') (f : Mor (X ⊗ₒ B') (Y ⊗ₒ B'')) :
    rise (X ◁ₐ g ≫ₐ f) = bip X Y ◁ₐ g ≫ₐ rise f := by
  simp only [rise, ← Mor.seq_assoc, wl_seq_wr, wr_seq_wl]

theorem rise_post (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) (g : Mor B' B'') :
    rise (f ≫ₐ Y ◁ₐ g) = rise f ≫ₐ bip X Y ◁ₐ g := by
  simp only [rise, Mor.seq_assoc, wl_seq_wr, wr_seq_wl]

theorem rise_kills (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) (g : Mor (X ⊗ₒ B') (Y ⊗ₒ B'')) :
    rise f ≫ₐ rise g = 0 := by
  simp only [rise, Mor.seq_assoc]
  rw [← Mor.seq_assoc (_ ⊗ₐ aid B'), ← wr_seq]
  simp

variable {W : C}

/-- Associate to the left. -/
def pack (f : Mor (W ⊗ₒ Z ⊗ₒ B) (W ⊗ₒ Z ⊗ₒ B')) :
    Mor ((W ⊗ₒ Z) ⊗ₒ B) ((W ⊗ₒ Z) ⊗ₒ B') :=
  (tAssoc _ _ _).hom ≫ₐ f ≫ₐ (tAssoc _ _ _).inv

variable (f g : Mor (W ⊗ₒ Z ⊗ₒ B) (W ⊗ₒ Z ⊗ₒ B'))

theorem pack_add : pack (f + g) = pack f + pack g := by
  rw [pack, Mor.add_seq, Mor.seq_add]; rfl

theorem pack_seq (h : Mor (W ⊗ₒ Z ⊗ₒ B') (W ⊗ₒ Z ⊗ₒ B'')) :
    pack (f ≫ₐ h) = pack f ≫ₐ pack h := by simp only [pack, Mor.seq_assoc, IsoA.inv_hom_seq]

theorem pack_pure (h : Mor B B') :
    pack (W ◁ₐ (Z ◁ₐ h)) = (W ⊗ₒ Z) ◁ₐ h := by
  rw [pack, ← Mor.seq_assoc, ← tAssoc_nat, tMap_aid, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

section Step

variable (a : Mor (X ⊗ₒ B) (Y ⊗ₒ B')) (p : Mor (Z ⊗ₒ B) (Z ⊗ₒ B'))

def pair : Mor (bip X Y ⊗ₒ Z ⊗ₒ B) (bip X Y ⊗ₒ Z ⊗ₒ B') :=
  bip X Y ◁ₐ p + rise (slide Z a)

/-- Stack a new move in front of an old one. -/
def step : Mor ((bip X Y ⊗ₒ Z) ⊗ₒ B) ((bip X Y ⊗ₒ Z) ⊗ₒ B') :=
  pack (pair a p)

theorem step_add (a' p') :
    step (a+a') (p+p') = step a p + step a' p' := by
  rw [step, step, step, ← pack_add]
  congr 1
  simp only [pair, tMap_add, map_add, rise_add]
  exact add_add_add_comm ..

theorem step_pre (h : Mor B'' B) :
    step (X ◁ₐ h ≫ₐ a) (Z ◁ₐ h ≫ₐ p) = (bip X Y ⊗ₒ Z) ◁ₐ h ≫ₐ step a p := by
  simp only [step, pair, wl_seq, slide_seq, slide_tensor, rise_pre, ← Mor.seq_add]
  rw [pack_seq, pack_pure]

theorem step_post (h : Mor B' B'') :
    step (a ≫ₐ Y ◁ₐ h) (p ≫ₐ Z ◁ₐ h) = step a p ≫ₐ (bip X Y ⊗ₒ Z) ◁ₐ h := by
  simp only [step, pair, wl_seq, slide_seq, slide_tensor, rise_post, ← Mor.add_seq]
  rw [pack_seq, pack_pure]

end Step

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
