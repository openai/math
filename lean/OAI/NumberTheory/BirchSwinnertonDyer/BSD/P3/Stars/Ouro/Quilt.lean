module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# Independent terms in a self-join
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

abbrev mc (J : Finset I) (d : ℤ) := (cell J J).offset d
abbrev sc (J : Finset I) (d : ℤ) := (simplex J).offset d
abbrev rc (a : Faces J) (d : ℤ) := (rowCell J a).offset d

/-- Bookkeeping for a self-join. Besides the copy instruction on pure faces,
specify how the cochain modules split up (we will want zero-delay summands). -/
structure Quilt (M : Mix J J ⥤ C) (d : ℤ) where
  e : targetDiag M ⟶ sourceDiag M
  R : Faces J → CochainComplex C ℤ
  frame (a) : (rc a d).Frame (rowDiag M a) (R a)
  X : ℤ → C
  p (n) : Parts (fun a => (R a).X n) (X n)

lemma source_not_row (a b : Faces J) (t) : source J J a ≠ row J b t :=
  fun e => b.2.2.ne_empty (congrArg Mix.tgt e.symm)

lemma source_not_target (a b : Faces J) : source J J a ≠ target J J b :=
  fun e => b.2.2.ne_empty (congrArg Mix.tgt e.symm)

variable [HasFiniteBiproducts C]

abbrev Mixed (M : Mix J J ⥤ C) (d : ℤ) := (mc J d).cochain M
abbrev Pure (M : Mix J J ⥤ C) (d : ℤ) := (sc J d).cochain (sourceDiag M)

/-- Source restriction. -/
abbrev src (M : Mix J J ⥤ C) (d : ℤ) : Mixed M d ⟶ Pure M d :=
  ((sourceMap J J).offset d).res M

@[reassoc] lemma src_π (n a) :
    (src M d).f n ≫ (sc J d).π _ n a = (mc J d).π M n (source J J a) :=
  Cell.FaceMap.res_π ..

/-- Reinsert pure source. -/
def back (M : Mix J J ⥤ C) (d n : ℤ) : (Pure M d).X n ⟶ (Mixed M d).X n :=
  (sc J d).desc _ n (fun a _ => (mc J d).ι M n (source J J a))

@[reassoc] lemma ι_back {n} {a} (ha : (sc J d).deg a = n) :
    (sc J d).ι (sourceDiag M) n a ≫ back M d n = (mc J d).ι M n (source J J a) :=
  (sc J d).ι_desc _ _ _ ha

@[reassoc] lemma ι_src_source {n} {a} (ha : (sc J d).deg a = n) :
    (mc J d).ι M n (source J J a) ≫ (src M d).f n = (sc J d).ι (sourceDiag M) n a := by
  apply Cell.π_ext
  intro b _
  rw [assoc, src_π]
  rcases eq_or_ne a b with rfl|hne
  · erw [Cell.ι_π _ _ ha, Cell.ι_π _ _ (show (mc J d).deg (source J J a) = _ from ha)]
    rfl
  · erw [Cell.ι_π_ne _ _ _ hne, Cell.ι_π_ne _ _ _ ((source J J).injective.ne hne)]

lemma ι_src_row (n a s) :
    (mc J d).ι M n (row J a s) ≫ (src M d).f n = 0 := by
  apply Cell.π_ext
  intro b _
  erw [assoc, src_π, Cell.ι_π_ne _ _ _ (source_not_row _ _ _).symm, zero_comp]

@[reassoc] lemma back_src (M : Mix J J ⥤ C) (d n : ℤ) :
    back M d n ≫ (src M d).f n = 𝟙 _ := by
  apply Cell.ι_ext
  intro a ha
  erw [ι_back_assoc ha, ι_src_source ha, comp_id]

namespace Quilt

variable (Q : Quilt M d)

/-- Restriction to target followed by copy. -/
def tgt : Mixed M d ⟶ Pure M d :=
  ((targetMap J J).offset d).resWith (X := M) Q.e

@[reassoc] lemma tgt_π (n a) :
    Q.tgt.f n ≫ (sc J d).π _ n a =
      (mc J d).π M n (target J J a) ≫ Q.e.app a :=
  ((targetMap J J).offset d).resWith_π (X := M) Q.e n a

lemma back_tgt (n) : back M d n ≫ Q.tgt.f n = 0 := by
  apply Cell.ι_ext
  intro a ha
  erw [ι_back_assoc ha, comp_zero]
  apply Cell.π_ext
  intro b _
  erw [assoc, tgt_π, Cell.ι_π_ne_assoc _ _ _ (source_not_target _ _), zero_comp, zero_comp]

omit [HasFiniteBiproducts C] in
section
-- Combined coordinates.

def ι (n a s) : M.obj (row J a s) ⟶ Q.X n :=
  (Q.frame a).ι n s ≫ (Q.p n).ι a

def π (n a s) : Q.X n ⟶ M.obj (row J a s) :=
  (Q.p n).π a ≫ (Q.frame a).π n s

lemma ι_ext {A : C} {n} {f g : Q.X n ⟶ A}
    (h : ∀ a s, (rc a d).deg s = n → Q.ι n a s ≫ f = Q.ι n a s ≫ g) : f = g := by
  refine (Q.p n).ι_ext fun a => (Q.frame a).ι_ext fun s hs => ?_
  rw [← assoc, ← assoc]
  exact h a s hs

lemma π_ext {A : C} {n} {f g : A ⟶ Q.X n}
    (h : ∀ a s, (rc a d).deg s = n → f ≫ Q.π n a s = g ≫ Q.π n a s) : f = g := by
  refine (Q.p n).π_ext fun a => (Q.frame a).π_ext fun s hs => ?_
  rw [assoc, assoc]
  exact h a s hs

end

/-- Projection onto independent terms. -/
def proj (n) : (Mixed M d).X n ⟶ Q.X n :=
  (Q.p n).lift fun a => (Q.frame a).lift n fun s => (mc J d).π M n (row J a s)

@[reassoc] lemma proj_π {n a s} (hs : (rc a d).deg s = n) :
    Q.proj n ≫ Q.π n a s = (mc J d).π M n (row J a s) := by
  erw [proj, π, Parts.lift_π_assoc, Cell.Frame.lift_π _ _ hs]

lemma proj_source (n a) :
    (mc J d).ι M n (source J J a) ≫ Q.proj n = 0 :=
  Q.π_ext fun _ _ hs => by
    rw [assoc, Q.proj_π hs, Cell.ι_π_ne _ _ _ (source_not_row _ _ _), zero_comp]

@[reassoc] lemma back_proj (n) : back M d n ≫ Q.proj n = 0 :=
  Cell.ι_ext _ _ fun _ ha => by
    erw [ι_back_assoc ha, Q.proj_source, comp_zero]

@[reassoc] lemma proj_row (n a s) :
    (mc J d).ι M n (row J a s) ≫ Q.proj n = Q.ι n a s := by
  apply Q.π_ext
  intro b t ht
  rw [assoc, Q.proj_π ht]
  unfold ι π
  erw [assoc]
  rcases eq_or_ne a b with rfl|hne
  · erw [Parts.ι_π_assoc]
    rcases eq_or_ne s t with rfl|hn
    · erw [Cell.Frame.ι_π _ ht,
        Cell.ι_π _ _ (show (mc J d).deg (row J a s) = _ from ht)]
      rfl
    · erw [Cell.Frame.ι_π_ne _ _ hn, Cell.ι_π_ne _ _ _ ((row J a).injective.ne hn)]
  · have he : row J a s ≠ row J b t := fun e => hne (Subtype.ext (congrArg Mix.tgt e))
    erw [Parts.ι_π_ne_assoc _ hne, zero_comp, comp_zero, Cell.ι_π_ne _ _ _ he]

/-- Reinsertion (zero at pure source). -/
def head (n) : Q.X n ⟶ (Mixed M d).X n :=
  (Q.p n).desc fun a =>
    (Q.frame a).comparison.hom.f n ≫
      (rc a d).desc (rowDiag M a) n (fun s _ => (mc J d).ι M n (row J a s))

@[reassoc] lemma ι_head {n a s} (hs : (rc a d).deg s = n) :
    Q.ι n a s ≫ Q.head n = (mc J d).ι M n (row J a s) := by
  erw [ι, head, assoc, Parts.ι_desc, Cell.Frame.ι_comparison_hom_assoc, Cell.ι_desc _ _ _ _ hs]

lemma head_proj (n) : Q.head n ≫ Q.proj n = 𝟙 _ :=
  Q.ι_ext fun _ _ hs => by rw [ι_head_assoc _ hs, proj_row, comp_id]

lemma head_src (n) : Q.head n ≫ (src M d).f n = 0 :=
  Q.ι_ext fun _ _ hs => by rw [ι_head_assoc _ hs, ι_src_row, comp_zero]

lemma total (n) :
    Q.proj n ≫ Q.head n + (src M d).f n ≫ back M d n = 𝟙 _ := by
  apply Cell.ι_ext
  intro x hx
  rw [comp_add, ← assoc, ← assoc, comp_id]
  rcases Finset.eq_empty_or_nonempty x.tgt with he|hne
  · obtain ⟨a,rfl⟩ := mem_range_source.mpr he
    have ha : (sc J d).deg a = n := hx
    erw [proj_source, zero_comp, zero_add, ι_src_source ha, ι_back ha]
  · obtain ⟨a,ha⟩ : ∃ a : Faces J, x.tgt = a.1 := ⟨⟨_,x.tgt_sub,hne⟩,rfl⟩
    obtain ⟨s,rfl⟩ := (mem_range_row ..).mpr ha
    rw [proj_row, ι_src_row, zero_comp, add_zero]
    exact Q.ι_head hx

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
