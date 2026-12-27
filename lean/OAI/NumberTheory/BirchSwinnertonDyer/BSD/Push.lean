module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Transactions from sheaf-level comparisons

Pushing coefficients, precomposing charts, and sheaf isos induce
transactions. Any Sat arrows compatible before taking sections are
also compatible with the transactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {X X' : Sh I T C} {d : T}

namespace SharedCat.Sat

omit [Finite I] [LinearOrder I] [Abelian C] [Abelian D]

def push (f : Sat X X' d) (F : C ⥤ D) : Sat ((Sh.push F).obj X) ((Sh.push F).obj X') d :=
  f.map ((Functor.whiskeringRight _ _ _).obj F)

lemma push_app (f : Sat X X' d) (F : C ⥤ D) (x y) (h : x + d ≤ y) :
    (f.push F).app x y h = Functor.whiskerRight (f.app x y h) F := rfl

end SharedCat.Sat

namespace P2.Txn

section

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def push (X : Sh I T C) : Txn F (TMap.id T) X ((Sh.push F).obj X) where
  app := (Sh.Γpush F X).app
  naturality h := (Sh.Γpush F X).hom.naturality (homOfLE h)
  conc := Concentrated.push F

@[simp] lemma push_app (x : T) : (push F X).app x = Sh.secPush F (X.obj x) := rfl

lemma rel_push (f : Sat X X' d) : (push F X).Rel (push F X') f (f.push F) :=
  ⟨Fee.eq _ _, fun x y h => Sh.secPush_naturality F (f.app x y h)⟩

lemma natRel_push (f : X ⟶ X') :
    (push F X).NatRel (push F X') f ((Sh.push F).map f) :=
  fun x => Sh.secPush_naturality F (f.app x)

/-- Naturality under coefficient change. -/
lemma natural_push (G : C ⥤ D) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : F ⟶ G) (x : T) :
    η.app _ ≫ ((push G X).app x).hom =
      ((push F X).app x).hom ≫
        (sections I D).map (Functor.whiskerLeft (X.obj x) η) := by
  apply Γ_hom_ext
  intro c
  change (η.app _ ≫ (Sh.Γpush G X).hom.app _) ≫ _ =
    ((Sh.Γpush F X).hom.app _ ≫ limMap _) ≫ limit.π _ _
  erw [Category.assoc, Sh.Γpush_hom_π, Category.assoc, limMap_π]
  change _ = _ ≫ Γπ ((Sh.push F).obj X) x c ≫ _
  erw [Sh.Γpush_hom_π_assoc]
  exact (η.naturality (Γπ X _ _)).symm

lemma push_trans (G : D ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)] :
    push (F ⋙ G) X = (push F X).trans (push G _) := by
  apply Txn.ext
  intro x
  apply Iso.ext
  apply Γ_hom_ext
  intro c
  rw [trans_app]
  change (Sh.Γpush (F ⋙ G) X).hom.app _ ≫ _ =
    (G.map ((Sh.Γpush F X).hom.app _) ≫ (Sh.Γpush G _).hom.app _) ≫ _
  erw [Sh.Γpush_hom_π, Category.assoc, Sh.Γpush_hom_π, ← G.map_comp, Sh.Γpush_hom_π]
  rfl

end

section

variable {Y Y' : Sh I U C} {e : U}

def precomp (τ : TMap T U) (Y : Sh I U C) :
    Txn (𝟭 C) τ (τ.functor ⋙ Y) Y where
  app _ := Iso.refl _
  naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm
  conc h := h

@[simp] lemma precomp_app (τ : TMap T U) (x : T) : (precomp τ Y).app x = Iso.refl _ := rfl

lemma rel_precomp₂ (τ σ : TMap T U) (f : Sat Y Y' e) (h : Fee τ σ d e) :
    (precomp τ Y).Rel (precomp σ Y') (f.reindex₂ (e := d) _ _ (fun _ => h le_rfl)) f :=
  ⟨h, fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end

section

variable {Y Y' : Sh I T C} (e : X ≅ Y) (e' : X' ≅ Y')

def ofIso : Txn (𝟭 C) (TMap.id T) X Y where
  app := (Γiso e).app
  naturality h := (Γiso e).hom.naturality (homOfLE h)
  conc h := h.of_iso e

@[simp] lemma ofIso_app (x : T) : (ofIso e).app x = (Γiso e).app x := rfl

lemma rel_ofIso (f : Sat X X' d) (g : Sat Y Y' d)
    (h : f.append e'.hom = g.prepend e.hom) :
    (ofIso e).Rel (ofIso e') f g := by
  have h := congrArg Sat.Γ h
  rw [Sat.Γ_append,Sat.Γ_prepend] at h
  exact ⟨Fee.eq _ _, fun x y a => congrArg (fun k => k.app x y a) h⟩

end

end P2.Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
