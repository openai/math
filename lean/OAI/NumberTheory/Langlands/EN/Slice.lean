module

public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.FPi

/-!
# Slicing product coordinates at a predicate

In finiteKit, view any subset of coordinates as a piece. Tensor splits accordingly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN

open Lab Canvas

variable {ι : Type} [Fintype ι] {A : Lab finiteKit} {L : ι → Lab finiteKit}
  (p : Parts A L) (S : ι → Prop) [DecidablePred S]

/-- The subproduct as a piece. -/
def Piece.slice : Piece A (Lab.fpi (fun i : Subtype S => L i.val)) where
  rest := Lab.fpi (fun i : { i // ¬ S i } => L i.val)
  coord := ⟨p.equiv.trans (Equiv.piEquivPiSubtypeProd S (fun i => L i)), trivial⟩

@[simp] lemma Piece.slice_apply (a : A) (i : Subtype S) :
    slice p S a i = p.get i.val a := rfl

lemma Piece.slice_eq (a b : A) :
    slice p S a = slice p S b ↔ ∀ i, S i → p.get i a = p.get i b :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h _ i.property⟩

lemma tensPi_slice {G : Geo finiteKit} (x : ∀ i, State G (L i)) :
    tensPi p x = push (Piece.slice p S).coord.symm
      (tensPi (.fpi (fun i : Subtype S => L i.val)) (fun i => x i.val) ⊗ₑ
       tensPi (.fpi (fun i : { i // ¬ S i } => L i.val)) (fun i => x i.val)) := by
  erw [← tile_id_eq, tile_id_tensPi, tile_push, tile_tens, tile_tensPi, tile_tensPi]
  exact (Fintype.prod_subtype_mul_prod_subtype S (fun i => tile (p.get i) (x i))).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma readLine_slice (G : Geo finiteKit) (t : ℝ) :
    readLine G (Piece.slice p S) t =
      tensPi p (fun i => if S i then anchor G _ t else 0) := by
  rw [tensPi_slice p S]
  have hp (i : Subtype S) := i.property
  have hn (i : { i // ¬ S i }) := i.property
  simp only [hp, hn, ↓reduceIte, tensPi_anchor, tensPi_zero]
  rfl

end OAI.NumberTheory.Langlands.EN
