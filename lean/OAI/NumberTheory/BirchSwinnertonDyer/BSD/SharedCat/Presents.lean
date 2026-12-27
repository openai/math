module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore

/-!
Predicate: a family of maps presents its source as sparse biproduct.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat


open _root_.CategoryTheory CategoryTheory Limits

variable {I J : Type*} {C D : Type*} [Category* C] [Category* D]

section
variable [Preadditive C] {X : I → C} {A B : C}

def Presents (f : ∀ i, A ⟶ X i) : Prop :=
  ∃ p : Parts X A, p.π = f

lemma Parts.presents (p : Parts X A) : Presents p.π := ⟨p,rfl⟩

namespace Presents

variable {f : ∀ i, A ⟶ X i} (h : Presents f)

def oldParts : Parts X A :=
  (show ∃ p : Parts X A, p.π = f from h).choose

lemma old_parts_spec : h.oldParts.π = f :=
  (show ∃ p : Parts X A, p.π = f from h).choose_spec

abbrev parts : Parts X A where
  π := f
  ι := h.oldParts.ι
  ι_π i := (congrArg (h.oldParts.ι i ≫ ·) (congrFun h.old_parts_spec.symm i)).trans
    (h.oldParts.ι_π i)
  ι_π_ne {i j} n := (congrArg (h.oldParts.ι i ≫ ·) (congrFun h.old_parts_spec.symm j)).trans
    (h.oldParts.ι_π_ne n)
  sum_id := by
    have e := h.oldParts.sum_id
    rw [h.old_parts_spec] at e
    exact e

abbrev incl (i : I) : X i ⟶ A := h.parts.ι i

@[reassoc] lemma incl_proj (i) : h.incl i ≫ f i = 𝟙 _ := h.parts.ι_π i

@[reassoc] lemma incl_proj_ne {i j} (n : i ≠ j) : h.incl i ≫ f j = 0 := h.parts.ι_π_ne n

include h

lemma hom_ext {u v : B ⟶ A} (e : ∀ i, u ≫ f i = v ≫ f i) : u = v :=
  h.parts.π_ext e

lemma incl_natural {Y : I → C} {g : ∀ i, B ⟶ Y i} (k : Presents g)
    (v : A ⟶ B) (w : ∀ i, X i ⟶ Y i)
    (e : ∀ i, v ≫ g i = f i ≫ w i) (i) :
    h.incl i ≫ v = w i ≫ k.incl i :=
  (h.parts.comm_ι_iff_comm_π k.parts _ _).mpr e i

lemma isIso (p : Parts X B) {v : A ⟶ B} (e : ∀ i, v ≫ p.π i = f i) : IsIso v :=
  (h.parts.isIso_iff_of_π p _ (fun _ => 𝟙 _) (fun i => (e i).trans (Category.comp_id _).symm)).mpr
    fun _ => by infer_instance

lemma map [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Presents (fun i => F.map (f i)) :=
  (h.parts.map F).presents

lemma incl_map [Preadditive D] (F : C ⥤ D) [F.Additive] (i) :
    (h.map F).incl i = F.map (h.incl i) := by
  refine (h.map F).hom_ext fun j => ?_
  by_cases e : i = j
  · subst j
    rw [← F.map_comp, incl_proj, incl_proj, F.map_id]
  rw [← F.map_comp, incl_proj_ne _ e, incl_proj_ne _ e, F.map_zero]

lemma isIso_lift [Finite I] [HasProduct X] : IsIso (Pi.lift f) :=
  h.isIso (Parts.pi X) fun _ => Pi.lift_comp_π _ _

end Presents

/-- Predicate: for each i, X i presents the family over that fiber. -/
def SplitsOver (X : I → C) {Y : J → C} (k : J → I) (g : ∀ j, X (k j) ⟶ Y j) : Prop :=
  ∀ i, Presents (fun j : {j // k j = i} =>
    eqToHom (congrArg X j.property.symm) ≫ g j.val)

namespace SplitsOver

variable {Y : J → C} {k : J → I} {g : ∀ j, X (k j) ⟶ Y j} (h : SplitsOver X k g)

abbrev incl (j : J) : Y j ⟶ X (k j) :=
  (h (k j)).incl ⟨j,rfl⟩

@[reassoc] lemma incl_proj (j : J) : h.incl j ≫ g j = 𝟙 _ := by
  change (h (k j)).incl ⟨j,rfl⟩ ≫ _ = _
  simpa using (h (k j)).incl_proj ⟨j,rfl⟩

def parts (p : Parts X A) : Parts Y A :=
  (p.nest (fun i => (h i).parts)).reindex (Equiv.sigmaFiberEquiv k).symm

lemma parts_π (p : Parts X A) (j) : (h.parts p).π j = p.π (k j) ≫ g j := by
  change p.π (k j) ≫ 𝟙 _ ≫ g j = _
  rw [Category.id_comp]

lemma parts_ι (p : Parts X A) (j) : (h.parts p).ι j = h.incl j ≫ p.ι (k j) := rfl

include h

lemma presents (p : Parts X A) : Presents (fun j => p.π (k j) ≫ g j) :=
  ⟨h.parts p, funext (h.parts_π p)⟩

lemma map [Preadditive D] (F : C ⥤ D) [F.Additive] :
    SplitsOver (fun i => F.obj (X i)) k (fun j => F.map (g j)) := by
  intro i
  simpa only [F.map_comp, eqToHom_map] using (h i).map F

lemma incl_natural {X' : I → C} {Y' : J → C} {g' : ∀ j, X' (k j) ⟶ Y' j}
    (h' : SplitsOver X' k g') (u : ∀ i, X i ⟶ X' i) (v : ∀ j, Y j ⟶ Y' j)
    (e : ∀ j, u (k j) ≫ g' j = g j ≫ v j) (j) :
    h.incl j ≫ u (k j) = v j ≫ h'.incl j := by
  suffices ∀ i (s : {j // k j = i}), (h i).incl s ≫ u i = v s.val ≫ (h' i).incl s from
    this (k j) ⟨j,rfl⟩
  intro i
  refine (h i).incl_natural (h' i) _ _ ?_
  rintro ⟨l,rfl⟩
  simpa using e l

end SplitsOver

end

lemma Presents.of_app [Preadditive D] [Finite I]
    {X : I → C ⥤ D} {A : C ⥤ D} {f : ∀ i, A ⟶ X i}
    (h : ∀ c, Presents (fun i => (f i).app c)) : Presents f := by
  let u (i) : X i ⟶ A := {
    app := fun c => (h c).incl i
    naturality := fun c d w => ((h c).incl_natural (h d) (A.map w) (fun j => (X j).map w)
      (fun j => (f j).naturality w) i).symm
  }
  refine ⟨Parts.ofMono u f ?_ ?_ .finite ?_, rfl⟩
  · intro i; ext c; exact (h c).incl_proj i
  · intro i j n; ext c; exact (h c).incl_proj_ne n
  · intro a b e; ext c; exact (h c).hom_ext fun i => NatTrans.congr_app (e i) c

lemma SplitsOver.of_app [Preadditive D] [Finite J]
    {X : I → C ⥤ D} {Y : J → C ⥤ D} {k : J → I} {g : ∀ j, X (k j) ⟶ Y j}
    (h : ∀ c, SplitsOver (fun i => (X i).obj c) k (fun j => (g j).app c)) : SplitsOver X k g := by
  intro i
  refine Presents.of_app fun c => ?_
  simp only [NatTrans.comp_app, eqToHom_app]
  exact h c i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
