module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES

/-!
# Sums of arrows from the different places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat

/-- A family of arrows toward one centre, and their direct sum source. -/
structure Manifest (V : Type) (C : Type*) [Category* C] [Preadditive C] where
  slot : V → C
  sum : C
  Y : C
  parts : Parts slot sum
  map (v : V) : slot v ⟶ Y
  arrow : sum ⟶ Y
  ι_arrow (v : V) : parts.ι v ≫ arrow = map v

namespace Manifest
attribute [reassoc (attr := simp)] ι_arrow

variable {V : Type} {C D : Type*} [Category* C] [Category* D]

section
variable [Preadditive C] [Preadditive D] {A B P : Manifest V C}

def of [Finite V] [HasFiniteProducts C]
    (slot : V → C) (Y : C) (f : ∀ v, slot v ⟶ Y) : Manifest V C :=
  ⟨slot, _, Y, Parts.pi slot, f, (Parts.pi slot).desc f, (Parts.pi slot).ι_desc f⟩

def post (A : Manifest V C) (F : C ⥤ D) [F.Additive] : Manifest V D where
  slot v := F.obj (A.slot v)
  sum := F.obj A.sum
  Y := F.obj A.Y
  parts := A.parts.map F
  map v := F.map (A.map v)
  arrow := F.map A.arrow
  ι_arrow v := (F.map_comp _ _).symm.trans (congrArg F.map (A.ι_arrow v))

structure Hom (A B : Manifest V C) where
  left (v : V) : A.slot v ⟶ B.slot v
  right : A.Y ⟶ B.Y
  comm (v : V) : left v ≫ B.map v = A.map v ≫ right

namespace Hom

attribute [reassoc] comm

def total (f : A.Hom B) : A.sum ⟶ B.sum :=
  A.parts.diag B.parts f.left

@[reassoc (attr := simp)]
lemma ι_total (f : A.Hom B) (v) :
    A.parts.ι v ≫ f.total = f.left v ≫ B.parts.ι v := A.parts.ι_diag ..

@[reassoc (attr := simp)]
lemma total_π (f : A.Hom B) (v) :
    f.total ≫ B.parts.π v = A.parts.π v ≫ f.left v := A.parts.diag_π ..

@[reassoc]
lemma square (f : A.Hom B) : f.total ≫ B.arrow = A.arrow ≫ f.right :=
  A.parts.ι_ext (by simp [f.comm])

def post (f : A.Hom B) (F : C ⥤ D) [F.Additive] : (A.post F).Hom (B.post F) where
  left v := F.map (f.left v)
  right := F.map f.right
  comm v := (F.map_comp _ _).symm.trans <|
    (congrArg F.map (f.comm v)).trans (F.map_comp _ _)

lemma total_post (f : A.Hom B) (F : C ⥤ D) [F.Additive] :
    (f.post F).total = F.map f.total :=
  (A.post F).parts.ι_ext fun v =>
    ((f.post F).ι_total v).trans <|
      (F.map_comp _ _).symm.trans <|
        (congrArg F.map (f.ι_total v).symm).trans (F.map_comp _ _)

end Hom
end

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable [Abelian C]

variable {A B P R : Manifest V (CochainComplex C ℤ)}

def fiber (A : Manifest V (CochainComplex C ℤ)) := mappingFiber A.arrow

namespace Hom

def fiber (f : A.Hom B) : A.fiber ⟶ B.fiber :=
  mappingFiber.map _ _ _ _ f.square

lemma fiber_id (f : A.Hom A)
    (l : ∀ v, f.left v = 𝟙 _) (r : f.right = 𝟙 _) : f.fiber = 𝟙 _ := by
  have e : f.total = 𝟙 _ := A.parts.ι_ext (by simp [l])
  simp [fiber, e, r, Manifest.fiber]

lemma fiber_comp (f : A.Hom B) (g : B.Hom R) (h : A.Hom R)
    (l : ∀ v, f.left v ≫ g.left v = h.left v) (r : f.right ≫ g.right = h.right) :
    f.fiber ≫ g.fiber = h.fiber := by
  have e : f.total ≫ g.total = h.total :=
    A.parts.ι_ext fun v => by simp [← l]
  simp [fiber, Manifest.fiber, ← mappingFiber.map_comp, e, r]

lemma fiber_sq (f : A.Hom B) (g : B.Hom R) (s : A.Hom P) (t : P.Hom R)
    (l : ∀ v, f.left v ≫ g.left v = s.left v ≫ t.left v)
    (r : f.right ≫ g.right = s.right ≫ t.right) :
    f.fiber ≫ g.fiber = s.fiber ≫ t.fiber := by
  have e : f.total ≫ g.total = s.total ≫ t.total :=
    A.parts.ι_ext fun v => by simpa using congrArg (· ≫ R.parts.ι v) (l v)
  simp [fiber, Manifest.fiber, ← mappingFiber.map_comp, e, r]

end Hom
end Manifest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
