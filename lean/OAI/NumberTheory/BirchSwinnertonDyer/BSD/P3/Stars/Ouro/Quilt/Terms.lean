module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Loop

/-!
# Matrix of the self-join differential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

namespace Quilt

variable [HasFiniteBiproducts C] (Q : Quilt M d)

/-- Add a source vertex. -/
def d0 (i j) : Q.X i ⟶ Q.X j :=
  (Q.p i).diag (Q.p j) (fun a => (Q.R a).d i j)

/-- Add target vertex to nonempty target part. -/
def d1 (i j) :=
  (Q.head i ≫ (Mixed M d).d i j ≫ Q.proj j) - Q.d0 i j

/-- Copy and add first target vertex. -/
def d2 (i j) := Q.copy i ≫ (Mixed M d).d i j ≫ Q.proj j

lemma decomp (i j) : Q.δ i j = Q.d0 i j + Q.d1 i j + Q.d2 i j := by
  rw [δ, incl, assoc, add_comp, d1, add_sub_cancel]
  rfl

omit [HasFiniteBiproducts C] in
lemma edge_row (M : Mix J J ⥤ C) (d) (a : Faces J) (s t) :
    (mc J d).edge M (row J a s) (row J a t) =
      (rc a d).edge (rowDiag M a) s t := by
  unfold Cell.edge
  split
  next h =>
    rw [_root_.dite_eq_left ((row J a).le_iff_le.mp h)]
    rfl
  next h =>
    rw [_root_.dite_eq_right (mt (row J a).le_iff_le.mpr h)]

section

variable {i : ℤ} {a b : Faces J} {s t}
  (hs : (rc a d).deg s = i) (ht : (rc b d).deg t = i+1)
include hs ht

lemma d1_entry :
    Q.ι i a s ≫ Q.d1 i (i+1) ≫ Q.π (i+1) b t =
      if a = b then 0 else (mc J d).edge M (row J a s) (row J b t) := by
  rw [d1, sub_comp, comp_sub, assoc, assoc, proj_π _ ht, ι_head_assoc _ hs,
    Cell.ι_d_π _ _ (show (mc J d).deg (row J a s) = i from hs)]
  erw [d0, ι, π, assoc, Parts.ι_diag_assoc]
  split
  · subst b
    erw [Parts.ι_π_assoc, Cell.Frame.matrix _ _ _ _ hs, edge_row, sub_self]
  · next h =>
    erw [Parts.ι_π_ne_assoc _ h, zero_comp, comp_zero, comp_zero, sub_zero]

end

/-- Entries via the copy operation. -/
def leap (i : ℤ) (x y) : M.obj x ⟶ M.obj y :=
  (mc J d).ι M i x ≫ Q.tgt.f i ≫ back M d i ≫
    (Mixed M d).d i (i+1) ≫ (mc J d).π M (i+1) y

lemma d2_entry {i} {a b : Faces J} {s t}
    (hs : (rc a d).deg s = i) (ht : (rc b d).deg t = i+1) :
    Q.ι i a s ≫ Q.d2 i (i+1) ≫ Q.π (i+1) b t =
      Q.leap i (row J a s) (row J b t) := by
  simp only [d2, copy, assoc, ι_head_assoc _ hs, proj_π _ ht, leap]

lemma leap_target {i} {a : Faces J} (ha : (sc J d).deg a = i) (y) :
    Q.leap i (target J J a) y =
      Q.e.app a ≫ (mc J d).edge M (source J J a) y := by
  have h : (mc J d).ι M i (target J J a) ≫ Q.tgt.f i =
      Q.e.app a ≫ (sc J d).ι _ i a := by
    apply Cell.π_ext
    intro b _
    erw [assoc, tgt_π, assoc]
    rcases eq_or_ne a b with rfl|hne
    · erw [Cell.ι_π_assoc _ _ (show (mc J d).deg (target J J a) = i from ha),
        Cell.ι_π _ _ ha, comp_id]
    · erw [Cell.ι_π_ne_assoc _ _ _ ((target J J).injective.ne hne),
        Cell.ι_π_ne _ _ _ hne, zero_comp, comp_zero]
  erw [leap, ← assoc, h, assoc, ι_back_assoc ha,
    Cell.ι_d_π _ _ (show (mc J d).deg (source J J a) = i from ha)]

lemma leap_zero (i) {x} (hx : x ∉ Set.range (target J J)) (y) :
    Q.leap i x y = 0 := by
  have h : (mc J d).ι M i x ≫ Q.tgt.f i = 0 := by
    apply Cell.π_ext
    intro b _
    have hne : x ≠ target J J b := fun e => hx ⟨b,e.symm⟩
    erw [assoc, tgt_π, Cell.ι_π_ne_assoc _ _ _ hne, zero_comp, zero_comp]
  rw [leap, ← assoc, h, zero_comp]

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
