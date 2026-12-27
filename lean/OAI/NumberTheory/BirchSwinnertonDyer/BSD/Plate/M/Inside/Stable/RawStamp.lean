module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Arrows

/-!
# Including the raw graded arrows

Represent a raw arrow of any degree between two shift pads,
using the π's of the corresponding suspensions to compare
the padded objects with the originals. Changing the shift pads
produces the same stable arrow: we can add another shift pad
on the left, and use coherence of π.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

open Pad

variable {X Y Z : Obj} {i j k t : ℤ}

abbrev Susp (i : ℤ) := L (shift i)

def π (i : ℤ) (X : Obj) : Jump (X ⟦ᵖ shift i⟧) X i := (suspension i).π X

lemma b_π (i : ℤ) (X : Obj) (x) :
    Raw.b (π i X).up x = (line (shift i)).insert X x := by
  rw [π,Suspension.b_π,gen_suspension,Line.insert_apply]
  rfl

/-- Raw merger for shift pads. -/
def rawMerge (a : Fuse (shift t) (shift i) (shift j)) :
    Susp t ⊗ Susp i ⟶ᵈ Susp j :=
  ((suspension t).tensor (suspension i)).swap (suspension j) a.d

lemma put_rawMerge (a : Fuse (shift t) (shift i) (shift j)) :
    put (rawMerge a) = (merge a).hom := by
  apply ((line (shift t)).tensor (line (shift i))).ext (line (shift j)) a.d
  change see _ (gen (shift j)) = see _ (gen (shift j))
  rw [see_merge, ← gen_suspension,rawMerge,Suspension.swap_gen,Suspension.gen_tensor,
    gen_suspension,gen_suspension]


def collapse (a : Fuse (shift t) (shift i) (shift j)) (X : Obj) :
    Susp t ⊗ (X ⟦ᵖ shift i⟧) ⟶ᵈ X ⟦ᵖ shift j⟧ :=
  (Dia.associator (Susp t) (Susp i) X).inv ≫ᵈ (rawMerge a).tensorRight X

lemma put_collapse (a : Fuse (shift t) (shift i) (shift j)) (X) :
    put (collapse a X) = (gather a X).hom := by
  erw [collapse,put_post,put_assoc_inv, put_right,put_rawMerge,gather_hom]

lemma collapse_π (a : Fuse (shift t) (shift i) (shift j)) (X : Obj) :
    (collapse a X).mat ≫ₘ (π j X).up.mat =
    (π t (X ⟦ᵖ shift i⟧)).up.mat ≫ₘ (π i X).up.mat := by
  rw [collapse,Dia.Hom.mat_post,DMat.seq_assoc,π,rawMerge,Suspension.swap_π,
    Suspension.π_tensor, ← DMat.seq_assoc, ← Dia.Hom.mat_post,
    Dia.Iso.inv_hom, Dia.Hom.mat_id,DMat.id_seq]
  rfl

def box (i j) (h : i+k=j) :
    X.Hom Y k →+ (X ⟦ᵖ shift i⟧ ⟶ᵈ Y ⟦ᵖ shift j⟧) :=
  (π i X).wrap (π j Y) h

lemma box_mat (h : i+k=j) (f : X.Hom Y k) :
    (box i j h f).mat ≫ₘ (π j Y).up.mat = (π i X).up.mat ≫ₘ f.mat :=
  Jump.wrap_mat ..

lemma collapse_box {i' j'} (a : Fuse (shift t) (shift i) (shift i'))
    (b : Fuse (shift t) (shift j) (shift j'))
    (h : i+k=j) (h' : i'+k=j') (f : X.Hom Y k) :
    collapse a X ≫ᵈ box i' j' h' f =
      (box i j h f).tensorLeft (Susp t) ≫ᵈ collapse b Y := by
  apply Dia.Hom.ext
  apply (π j' Y).right_cancel
  rw [Dia.Hom.mat_post,Dia.Hom.mat_post,DMat.seq_assoc,box_mat, ← DMat.seq_assoc,
    collapse_π, DMat.seq_assoc, DMat.seq_assoc, collapse_π]
  conv_rhs => rw [← DMat.seq_assoc,π,Suspension.natural,DMat.seq_assoc,box_mat]
  rfl

lemma up_box {i' j'} (a : Fuse (shift t) (shift i) (shift i'))
    (b : Fuse (shift t) (shift j) (shift j'))
    (h : i+k=j) (h' : i'+k=j') (f : X.Hom Y k) :
    up a b (put (box i j h f)) = put (box i' j' h' f) := by
  erw [up_def,migrate_eq,← put_collapse, ← put_collapse, ← put_left, ← put_post,
    ← put_post,collapse_box a b h]

lemma put_box_seen (h : i+k=j) (f : X.Hom Y k) (y) :
    see (put (box i j h f)) ((line (shift j)).insert Y y) =
      (line (shift i)).insert X (f.BQ y) := by
  rw [← b_π, ← b_π, see_put,box,← CM.comp_apply,Jump.wrap_b]
  rfl

lemma box_right (h : i+k=j) (f : X.Hom Y k) (Z : Obj) :
    ((Dia.associator (Susp i) X Z).hom ≫ᵈ box i j h (f.tensorRight Z)) =
      (box i j h f).tensorRight Z ≫ᵈ (Dia.associator (Susp j) Y Z).hom := by
  apply Dia.Hom.ext
  apply (π j (Y.tensor Z)).right_cancel
  rw [Dia.Hom.mat_post,Dia.Hom.mat_post,DMat.seq_assoc,box_mat,← DMat.seq_assoc]
  conv_rhs => rw [DMat.seq_assoc]
  erw [π,π,Suspension.assoc,Suspension.assoc]
  exact ((π i X).natural_right (box_mat h f) Z).symm

lemma put_box_right (h : i+k=j) (f : X.Hom Y k) (Z : Obj) :
    migrate (α_ (Susp i) X Z) (α_ (Susp j) Y Z) (put (box i j h f) ▷ Z) =
      put (box i j h (f.tensorRight Z)) := by
  erw [migrate_eq,← put_assoc,← put_assoc, ← put_right,
    ← put_post,← put_post,box_right]

/-- Including raw graded arrows. -/
def carry : X.Hom Y k →+ (X ⟶ˢ Y) :=
  stamp.comp (put.comp (box 0 k (zero_add _)))

lemma carry_eq (i j) (h : i+k=j) (f : X.Hom Y k) :
    carry f = stamp (put (box i j h f)) := by
  have a : Fuse (shift i) (shift 0) (shift i) := fuse_zero _
  have b : Fuse (shift i) (shift k) (shift j) := Prod.ext h rfl
  rw [← up_box a b (zero_add k),stamp_up]
  rfl

lemma carry_pure (f : X.Hom Y k) : Pure (k,0) (carry f) := by
  rw [carry_eq 0 k (zero_add k),show (k,0) = (shift k).pt - (shift 0).pt from (sub_zero _).symm]
  exact pure _

lemma carry_seq (f : X.Hom Y i) (g : Y.Hom Z j) :
    carry (f.seq g) = carry f ≫ˢ carry g := by
  rw [carry_eq 0 (i+j) (zero_add _), carry_eq 0 i (zero_add _), carry_eq i (i+j) rfl,
    stamp_seq,← put_post,box,box,box,Jump.wrap_seq _ (π i Y) _ _ _ (zero_add i) rfl]

lemma carry_eff (f : X ⟶ᵈ Y) : carry f = eff (put f) := by
  have e : box 0 0 (zero_add 0) f = f.tensorLeft (Susp 0) :=
    Jump.wrap_unique _ _ _ _ _ ((suspension 0).natural f)
  erw [carry_eq 0 0 (zero_add _),e,put_left]
  rfl

lemma carry_id (X : Obj) : carry X.id = eff (𝟙 X) := by rw [carry_eff,put_id]

def cell : Cell where
  hom := hom
  lift := carry
  comp := seqS
  lift_pure := carry_pure
  lift_seq := carry_seq
  assoc := seq_assoc
  id_comp x := by rw [carry_id,id_seq]
  comp_id x := by rw [carry_id,seq_id]
  pure_comp := pure_seq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
