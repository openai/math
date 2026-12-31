module

public import OAI.CategoryTheory.Langlands.Shoes
public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Active shoes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C}

namespace Active

variable (A : Active F)

/-- Right whiskering. -/
def wrShoes (Z : N) : Shoes F (fun X => F (X ⊗ₒ Z)) where
  send f := A.wr f Z
  send_aid _ := A.wr_aid ..
  send_seq _ _ := A.wr_seq ..
  send_add _ _ := A.wr_add ..

/-- Left whiskering. -/
def wlShoes (Z : N) : Shoes F (fun X => F (Z ⊗ₒ X)) where
  send f := A.wl Z f
  send_aid _ := A.wl_aid ..
  send_seq _ _ := A.wl_seq ..
  send_add _ _ := A.wl_add ..

variable {r : ∀ ⦃X Y⦄, Mor (F X) (F Y) → Prop}

/-- Verify mutual commutation of operations on a clearing family. -/
theorem commute_shoes (cl : Shoes.Clears @r)
    (L R : Shoes F F)
    (h : ∀ ⦃X Y U V⦄ (f : Mor (F X) (F Y)) (g : Mor (F U) (F V)),
      r f → r g → A.Commute (L.send f) (R.send g))
    {X Y U V} (f : Mor (F X) (F Y)) (g : Mor (F U) (F V)) :
    A.Commute (L.send f) (R.send g) := by
  refine Shoes.square cl (L.comp (A.wrShoes U)) (L.comp (A.wrShoes V))
    (fun Z => A.wl Z (R.send g)) ?_ f
  intro S T a ha
  symm
  refine Shoes.square cl (R.comp (A.wlShoes S)) (R.comp (A.wlShoes T))
    (fun Z => A.wr (L.send a) Z) ?_ g
  intro _ _ b hb
  symm
  exact h a b ha hb

def swapShoes {E} (s : Mor (F E) (F E)) (h : s ≫ₐ s = aid (F E)) :
    Shoes F (fun X => F (X ⊗ₒ E)) where
  send {X Y} f := A.wl X s ≫ₐ A.wr f E ≫ₐ A.wl Y s
  send_aid _ := by rw [A.wr_aid, Mor.aid_seq, ← A.wl_seq, h, A.wl_aid]
  send_seq {X Y Z} f g := by
    simp only [A.wr_seq, Mor.seq_assoc]
    rw [← Mor.seq_assoc (A.wl Y s), ← A.wl_seq, h, A.wl_aid, Mor.aid_seq]
  send_add _ _ := by rw [A.wr_add, Mor.add_seq, Mor.seq_add]

end Active

namespace Stored

variable {S : Store} {A : Active F} (D : Stored S A)

def moveShoes (m : S.Move) : Shoes F F where
  send := D.move m
  send_aid := D.move_aid m
  send_seq := D.move_seq m
  send_add := D.move_add m

theorem handle_of_clearing {r : ∀ ⦃X Y⦄, Mor (F X) (F Y) → Prop}
    (cl : Shoes.Clears @r)
    {E} {s : Mor (F E) (F E)} {t : S.Region}
    (supp : D.Supports t s)
    (invol : s ≫ₐ s = aid (F E))
    (h : ∀ ⦃X Y⦄ (f : Mor (F X) (F Y)), r f →
      D.Supports tᶜ (A.wl X s ≫ₐ A.wr f E ≫ₐ A.wl Y s)) :
    D.IsHandle t s where
  supports := supp
  invol := invol
  release f := by
    intro m n e
    let q (k) := (A.swapShoes s invol).comp ((D.moveShoes k).reindex fun X => X ⊗ₒ E)
    exact Shoes.same cl (q m) (q n) (fun _ _ g hg => h g hg e) f

end Stored

end OAI.NumberTheory.Langlands
