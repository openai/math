module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.Algebra.Group.Subgroup.Basic

/-
The basic API (e.g., ext, sum_f) adapts, with changes,
Mathlib.CategoryTheory.Idempotents.Karoubi.
Credit notice for that source only (not authorship of this file);
copy of its license: `LICENSE` at the repository root.

Copyright (c) 2022 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Fast Karoubi envelope

Only idempotents of delay ≥0. A fully faithful map into the Karoubi envelope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits Idempotents

namespace BSD.SharedCat

variable (C : Type*) [Category* C] [Preadditive C] [FDel C]

/-- Fast Karoubi envelope. -/
structure FKar where
  X : C
  p : X ⟶ X
  idem : p ≫ p = p
  fast : Del 0 p

namespace FKar

attribute [reassoc (attr := simp)] idem
attribute [simp] fast

variable {C} {P Q R : FKar C}

/-- Underlying object of Karoubi. -/
@[simps]
def raw (P : FKar C) : Karoubi C where
  X := P.X
  p := P.p
  idem := P.idem

@[ext (iff := false)]
lemma ext (h : P.X = Q.X) (e : P.p ≫ eqToHom h = eqToHom h ≫ Q.p) : P = Q := by
  cases P; cases Q; dsimp at h e
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e
  subst e; rfl

def subgroup (P Q : FKar C) : AddSubgroup (P.X ⟶ Q.X) where
  carrier := {f | P.p ≫ f = f ∧ f ≫ Q.p = f}
  zero_mem' := by simp
  add_mem' := by rintro _ _ ⟨h,j⟩ ⟨h',j'⟩; simp [*]
  neg_mem' := by rintro _ ⟨h,j⟩; simp [*]

/-- Morphisms in fast Karoubi envelope. -/
def Hom (P Q : FKar C) := ↥(subgroup P Q) deriving AddCommGroup

namespace Hom

/-- Underlying morphism. -/
def f (g : Hom P Q) : P.X ⟶ Q.X := g.1

@[reassoc (attr := simp)] lemma pre (g : Hom P Q) : P.p ≫ g.f = g.f := g.2.1

@[reassoc (attr := simp)] lemma post (g : Hom P Q) : g.f ≫ Q.p = g.f := g.2.2

lemma ext {f g : Hom P Q} (h : f.f = g.f) : f = g := Subtype.ext h

end Hom

instance : Category (FKar C) where
  Hom := Hom
  id P := ⟨P.p, P.idem, P.idem⟩
  comp f g := ⟨f.f ≫ g.f, Hom.pre_assoc f g.f, by simp⟩
  id_comp f := Hom.ext (Hom.pre f)
  comp_id f := Hom.ext (Hom.post f)
  assoc f g h := Hom.ext (Category.assoc ..)

@[simp] lemma id_f (P : FKar C) : Hom.f (𝟙 P) = P.p := rfl

@[simp] lemma comp_f (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).f = f.f ≫ g.f := rfl

@[ext] lemma hom_ext {f g : P ⟶ Q} (h : f.f = g.f) : f = g := Hom.ext h

instance : Preadditive (FKar C) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (Hom _ _))
  add_comp _ _ _ _ _ _ := hom_ext (add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (comp_add ..)

@[simp] lemma zero_f : (0 : P ⟶ Q).f = 0 := rfl
@[simp] lemma add_f (f g : P ⟶ Q) : (f + g).f = f.f + g.f := rfl
@[simp] lemma neg_f (f : P ⟶ Q) : (-f).f = -f.f := rfl
@[simp] lemma sub_f (f g : P ⟶ Q) : (f - g).f = f.f - g.f := rfl
@[simp] lemma zsmul_f (f : P ⟶ Q) (n : ℤ) : (n • f).f = n • f.f := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (f : ι → (P ⟶ Q)) :
    (∑ i ∈ s, f i).f = ∑ i ∈ s, (f i).f :=
  map_sum (subgroup P Q).subtype f s

lemma eqToHom_f (h : P = Q) :
    (eqToHom h).f = P.p ≫ eqToHom (congrArg X h) := by subst h; simp

def mkHom (f : P.X ⟶ Q.X) (pre : P.p ≫ f = f) (post : f ≫ Q.p = f) : P ⟶ Q :=
  ⟨f, pre, post⟩

@[simp] lemma mkHom_f (f : P.X ⟶ Q.X) (pre : P.p ≫ f = f) (post : f ≫ Q.p = f) :
    (mkHom f pre post).f = f := rfl

instance : FDel (FKar C) where
  del a f := Del a f.f
  mono := Del.mono
  zero := Del.zero
  neg := Del.neg
  add := Del.add
  id P := P.fast
  comp := Del.comp
  exists_del f := exists_del f.f

lemma del_iff {a : ℝ} {f : P ⟶ Q} : Del a f ↔ Del a f.f := Iff.rfl

variable (C) in
/-- Into the full Karoubi envelope. -/
def forget : FKar C ⥤ Karoubi C where
  obj := raw
  map f := ⟨f.f, by change _ ≫ f.f ≫ _ = f.f; simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget C).Additive where map_add := rfl

instance : (forget C).Faithful where
  map_injective h := hom_ext (congrArg Karoubi.Hom.f h)

instance : (forget C).Full where
  map_surjective f := ⟨⟨f.f, Karoubi.p_comp f, Karoubi.comp_p f⟩, rfl⟩

variable (C) in
/-- Canonical inclusion. -/
def of : C ⥤ FKar C where
  obj X := ⟨X, 𝟙 X, Category.id_comp _, Del.id X⟩
  map f := ⟨f, Category.id_comp _, Category.comp_id _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (of C).Additive where map_add := rfl

instance : PreservesDel (of C) where map_del h := h

instance : (of C).Faithful where map_injective h := congrArg Hom.f h

instance : (of C).Full where map_surjective f := ⟨f.f, rfl⟩

@[simp] lemma of_obj_X (X : C) : ((of C).obj X).X = X := rfl
@[simp] lemma of_obj_p (X : C) : ((of C).obj X).p = 𝟙 X := rfl
@[simp] lemma of_map_f {X Y : C} (f : X ⟶ Y) : ((of C).map f).f = f := rfl
@[simp] lemma of_map_del {a : ℝ} {X Y : C} {f : X ⟶ Y} :
    Del a ((of C).map f) ↔ Del a f := Iff.rfl

/-- Inclusion of summand. -/
def ι (P : FKar C) : P ⟶ (of C).obj P.X :=
  ⟨P.p, P.idem, Category.comp_id _⟩

/-- Projection onto summand. -/
def π (P : FKar C) : (of C).obj P.X ⟶ P :=
  ⟨P.p, Category.id_comp _, P.idem⟩

@[simp] lemma ι_f : P.ι.f = P.p := rfl
@[simp] lemma π_f : P.π.f = P.p := rfl

@[simp] lemma ι_del : Del 0 P.ι := P.fast
@[simp] lemma π_del : Del 0 P.π := P.fast

@[reassoc (attr := simp)] lemma ι_π : P.ι ≫ P.π = 𝟙 _ := hom_ext P.idem
@[reassoc] lemma π_ι : P.π ≫ P.ι = (of C).map P.p := hom_ext P.idem

@[reassoc] lemma via_f (f : P ⟶ Q) : P.ι ≫ (of C).map f.f ≫ Q.π = f :=
  hom_ext (by change P.p ≫ f.f ≫ Q.p = _; simp)

/-- Split an idempotent in the envelope. -/
def split (q : P ⟶ P) (h : q ≫ q = q) (d : Del 0 q) : FastSplit q :=
  have h' : q.f ≫ q.f = q.f := congrArg Hom.f h
  { obj := ⟨P.X, q.f, h', d⟩
    ι := ⟨q.f, h', q.post⟩
    π := ⟨q.f, q.pre, h'⟩
    ι_π := hom_ext h'
    π_ι := hom_ext h'
    ι_del := d
    π_del := d }

instance : HasFastSplitting (FKar C) where
  exists_split _ h d := ⟨split _ h d⟩

section map

variable {D : Type*} [Category* D] [Preadditive D] [FDel D] (F : C ⥤ D) [PreservesDel F]

/-- Apply a delay-preserving functor. -/
def map : FKar C ⥤ FKar D where
  obj P :=
    { X := F.obj P.X
      p := F.map P.p
      idem := by rw [← F.map_comp, P.idem]
      fast := P.fast.map F }
  map {P Q} f := ⟨F.map f.f,
    by change F.map P.p ≫ F.map f.f = _; rw [← F.map_comp, Hom.pre],
    by change F.map f.f ≫ F.map Q.p = _; rw [← F.map_comp, Hom.post]⟩
  map_id _ := rfl
  map_comp _ _ := hom_ext (F.map_comp ..)

instance : PreservesDel (map F) where map_del h := (del_iff.mp h).map F

instance [F.Additive] : (map F).Additive where map_add := hom_ext (F.map_add ..)

@[simp] lemma map_obj_X (P : FKar C) : ((map F).obj P).X = F.obj P.X := rfl
@[simp] lemma map_obj_p (P : FKar C) : ((map F).obj P).p = F.map P.p := rfl
@[simp] lemma map_map_f (f : P ⟶ Q) : ((map F).map f).f = F.map f.f := rfl

end map

section sums

variable {J : Type*} [Finite J] (G : J → FKar C) (S : FastSum fun j => (G j).X)

/-- Diagonal projector for a fast sum. -/
def diag : S.obj ⟶ S.obj := S.lift fun j => S.π j ≫ (G j).p

@[reassoc] lemma diag_π (j) : diag G S ≫ S.π j = S.π j ≫ (G j).p := S.lift_π ..

@[reassoc] lemma ι_diag (i) : S.ι i ≫ diag G S = (G i).p ≫ S.ι i := by
  apply S.ext_to
  intro j
  rw [Category.assoc, diag_π, Category.assoc, ← Category.assoc (S.ι i)]
  by_cases h : i = j
  · subst h; simp
  · simp [S.ι_π_ne h]

lemma diag_idem : diag G S ≫ diag G S = diag G S := by
  apply S.ext_to
  intro j
  rw [Category.assoc, diag_π, diag_π_assoc, idem]

lemma diag_total [Fintype J] :
    ∑ j, (S.π j ≫ (G j).p) ≫ ((G j).p ≫ S.ι j) = diag G S := by
  simp only [Category.assoc, idem_assoc]
  unfold diag FastSum.lift
  simp only [Category.assoc]
  congr!

/-- Fast sum in envelope using a fast sum in base category. -/
def sum : FastSum G where
  obj :=
    { X := S.obj
      p := diag G S
      idem := diag_idem G S
      fast := S.del_lift fun j => (S.π_del j).comp_zero (G j).fast }
  ι j := ⟨(G j).p ≫ S.ι j, idem_assoc _ _, by
    change ((G j).p ≫ S.ι j) ≫ diag G S = _
    rw [Category.assoc, ι_diag, idem_assoc]⟩
  π j := ⟨S.π j ≫ (G j).p, by
    change diag G S ≫ S.π j ≫ (G j).p = _
    rw [diag_π_assoc, idem],
    by rw [Category.assoc, idem]⟩
  ι_π_self j := hom_ext (by
    change ((G j).p ≫ S.ι j) ≫ S.π j ≫ (G j).p = (G j).p
    simp)
  ι_π_ne {i j} h := hom_ext (by
    change ((G i).p ≫ S.ι i) ≫ S.π j ≫ (G j).p = 0
    simp [S.ι_π_ne_assoc h])
  total := by intro _; apply hom_ext; rw [sum_f]; exact diag_total G S
  ι_del j := (G j).fast.comp_zero (S.ι_del j)
  π_del j := (S.π_del j).comp_zero (G j).fast

@[simp] lemma sum_obj_X : (sum G S).obj.X = S.obj := rfl
@[simp] lemma sum_obj_p : (sum G S).obj.p = diag G S := rfl
@[simp] lemma sum_ι_f (j) : ((sum G S).ι j).f = (G j).p ≫ S.ι j := rfl
@[simp] lemma sum_π_f (j) : ((sum G S).π j).f = S.π j ≫ (G j).p := rfl

end sums

instance [HasFastSums C] : HasFastSums (FKar C) where
  exists_sum G := ⟨sum G (fastSum _)⟩

instance [HasFastSums C] : HasFiniteBiproducts (FKar C) :=
  HasFastSums.hasFiniteBiproducts

end FKar
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
