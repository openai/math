module

public import OAI.NumberTheory.Langlands.Backstage.BackstageBasic
public import OAI.NumberTheory.Langlands.AbelBipro

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Backstage.Lift

open scoped Ac

variable {C M : Ac} [Tensor C] {W : Backstage C M}
  {X Y Z : C}

/-- This arrow is witnessed by the given lift arrow. -/
@[expose] def Shows (A : W.Lift X) (B : W.Lift Y) (g : Mor A.obj B.obj) (f : Mor X Y) : Prop :=
  W.see.map g ≫ₐ B.iso.hom = A.iso.hom ≫ₐ f

variable {A : W.Lift X} {B : W.Lift Y} {D : W.Lift Z}

lemma shows_iff {g : Mor A.obj B.obj} {f : Mor X Y} :
    A.Shows B g f ↔ f = A.iso.inv ≫ₐ W.see.map g ≫ₐ B.iso.hom := by
  rw [Shows, eq_comm, A.iso.hom_seq_eq_iff]

lemma shows_aid (A : W.Lift X) : A.Shows A (aid _) (aid _) := by simp [Shows]

lemma Shows.seq {g : Mor A.obj B.obj} {f : Mor X Y}
    {h : Mor B.obj D.obj} {k : Mor Y Z}
    (h₁ : A.Shows B g f) (h₂ : B.Shows D h k) : A.Shows D (g ≫ₐ h) (f ≫ₐ k) := by
  rw [Shows, AF.map_seq, Mor.seq_assoc, h₂, ← Mor.seq_assoc, h₁, Mor.seq_assoc]

lemma Shows.pad [Abel C] [Abel M] {g : Mor A.obj B.obj} {f : Mor X Y}
    (h : A.Shows B g f) {Z' : C} (hw : W.Good) (k : Mor Z Z') :
    (A.pad Z).Shows (B.pad Z') (W.act.map k g) (k ⊗ₐ f) := by
  rw [Shows, iso_pad, iso_pad, ← Mor.seq_assoc, hw.natural, Mor.seq_assoc, Mor.seq_assoc,
    tMap_seq_tMap, h, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

lemma shows_of_family {I : Type*} {Z : I → C}
    (E : ∀ i, W.Lift (Z i)) (a : ∀ i, Mor (E i).obj A.obj) (b : ∀ i, Mor (Z i) X)
    (ext : ∀ u v : Mor X Y, (∀ i, b i ≫ₐ u = b i ≫ₐ v) → u = v)
    (h : ∀ i, (E i).Shows A (a i) (b i)) {g : Mor A.obj B.obj} {f : Mor X Y}
    (k : ∀ i, (E i).Shows B (a i ≫ₐ g) (b i ≫ₐ f)) :
    A.Shows B g f := by
  rw [shows_iff]
  refine ext _ _ fun i => ?_
  rw [shows_iff.mp (k i), AF.map_seq, shows_iff.mp (h i)]
  simp [Mor.seq_assoc]

variable {I : Type*} [Finite I] {U V : I → C}

@[expose, instance_reducible]
def sum (E : ∀ i, W.Lift (U i)) : W.Lift (bipro U) where
  obj := bipro fun i => (E i).obj
  iso := (W.see.biproIso _).trans (bipro.iso (fun i => (E i).iso))

lemma shows_incl (E : ∀ i, W.Lift (U i)) (i : I) :
    (E i).Shows (sum E) (bipro.incl (fun j => (E j).obj) i) (bipro.incl U i) := by
  simp [Shows, sum]

lemma shows_proj (E : ∀ i, W.Lift (U i)) (i : I) :
    (sum E).Shows (E i) (bipro.proj (fun j => (E j).obj) i) (bipro.proj U i) := by
  simp [Shows, sum, Mor.seq_assoc]

variable {E : ∀ i, W.Lift (U i)} {F : ∀ i, W.Lift (V i)}

lemma shows_of_incl {g : Mor (sum E).obj B.obj} {f : Mor (bipro U) Y}
    (h : ∀ i, (E i).Shows B (bipro.incl (fun j => (E j).obj) i ≫ₐ g)
      (bipro.incl U i ≫ₐ f)) :
    (sum E).Shows B g f :=
  shows_of_family E _ _ (fun _ _ => bipro.ext_out) (shows_incl E) h

lemma shows_map {g : ∀ i, Mor (E i).obj (F i).obj} {f : ∀ i, Mor (U i) (V i)}
    (h : ∀ i, (E i).Shows (F i) (g i) (f i)) :
    (sum E).Shows (sum F) (bipro.map g) (bipro.map f) := by
  refine shows_of_incl fun i => ?_
  rw [bipro.incl_map, bipro.incl_map]
  exact (h i).seq (shows_incl F i)

lemma has_sum {f : ∀ i, IsoA (U i) (V i)}
    (h : ∀ i, (E i).Has (F i) (f i)) :
    (sum E).Has (sum F) (bipro.iso f) := by
  choose g hg using h
  exact ⟨bipro.iso g, shows_map (show ∀ i, (E i).Shows (F i) (g i).hom (f i).hom from hg)⟩

lemma has_distribute [Abel C] [Abel M] (hw : W.Good) (E : ∀ i, W.Lift (U i)) (X : C) :
    ((sum E).pad X).Has (sum fun i => (E i).pad X) ((tLeft X).biproIso U) := by
  suffices (sum fun i => (E i).pad X).Has ((sum E).pad X) ((tLeft X).biproIso U).symm
    from this.symm
  refine ⟨((W.act.left X).biproIso (fun i => (E i).obj)).symm, ?_⟩
  apply shows_of_incl
  intro i
  erw [IsoA.symm_hom, IsoA.symm_hom, (W.act.left X).incl_biproIso_inv (fun i => (E i).obj),
    (tLeft X).incl_biproIso_inv U]
  exact (shows_incl E i).pad hw (aid X)

end OAI.NumberTheory.Langlands.Backstage.Lift
