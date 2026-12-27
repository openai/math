module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Batch adjunction pairs

Abstract API for an ambidextrous adjunction as used for batches.
Pullback/repetition `p : C ⥤ D`, total `t : D ⥤ C`. Includes morphisms
of such data along a pair of functors, commuting with repetition and
total and respecting batch coordinate inclusion and projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD
variable {C D : Type*} [Category* C] [Category* D]

structure BatchAdj (pull : C ⥤ D) (total : D ⥤ C) where
  left : total ⊣ pull
  right : pull ⊣ total
  split (X) : left.unit.app X ≫ right.counit.app X = 𝟙 X

namespace BatchAdj
variable {p : C ⥤ D} {t : D ⥤ C} (a : BatchAdj p t)
  {X X' : D} {Y Y' : C}

def incl (X : D) : X ⟶ p.obj (t.obj X) := a.left.unit.app X
def proj (X : D) : p.obj (t.obj X) ⟶ X := a.right.counit.app X

def fold (Y : C) : t.obj (p.obj Y) ⟶ Y := a.left.counit.app Y
def diag (Y : C) : Y ⟶ t.obj (p.obj Y) := a.right.unit.app Y

@[reassoc (attr := simp)] theorem incl_proj :
    a.incl X ≫ a.proj X = 𝟙 _ := a.split X

@[reassoc] theorem incl_nat (f : X ⟶ X') :
    f ≫ a.incl X' = a.incl X ≫ p.map (t.map f) :=
  a.left.unit.naturality f

@[reassoc] theorem proj_nat (f : X ⟶ X') :
    p.map (t.map f) ≫ a.proj X' = a.proj X ≫ f :=
  a.right.counit.naturality f

@[reassoc] theorem fold_nat (f : Y ⟶ Y') :
    t.map (p.map f) ≫ a.fold Y' = a.fold Y ≫ f :=
  a.left.counit.naturality f

@[reassoc] theorem diag_nat (f : Y ⟶ Y') :
    f ≫ a.diag Y' = a.diag Y ≫ t.map (p.map f) :=
  a.right.unit.naturality f

@[reassoc (attr := simp)] theorem incl_fold :
    a.incl _ ≫ p.map (a.fold Y) = 𝟙 _ := a.left.right_triangle_components Y
@[reassoc (attr := simp)] theorem total_incl_fold :
    t.map (a.incl X) ≫ a.fold _ = 𝟙 _ := a.left.left_triangle_components X
@[reassoc (attr := simp)] theorem diag_proj :
    p.map (a.diag Y) ≫ a.proj _ = 𝟙 _ := a.right.left_triangle_components Y
@[reassoc (attr := simp)] theorem diag_total_proj :
    a.diag _ ≫ t.map (a.proj X) = 𝟙 _ := a.right.right_triangle_components X

theorem incl_ext {f g : t.obj X ⟶ Y}
    (h : a.incl X ≫ p.map f = a.incl X ≫ p.map g) : f = g :=
  (a.left.homEquiv X Y).injective (by simpa only [Adjunction.homEquiv_unit])

theorem proj_ext {f g : Y ⟶ t.obj X}
    (h : p.map f ≫ a.proj X = p.map g ≫ a.proj X) : f = g :=
  (a.right.homEquiv Y X).symm.injective (by simpa only [Adjunction.homEquiv_counit])

def desc (f : X ⟶ p.obj Y) : t.obj X ⟶ Y :=
  (a.left.homEquiv X Y).symm f

def lift (f : p.obj Y ⟶ X) : Y ⟶ t.obj X :=
  a.right.homEquiv Y X f

theorem desc_eq (f : X ⟶ p.obj Y) :
    a.desc f = t.map f ≫ a.fold Y :=
  a.left.homEquiv_counit X Y f

theorem lift_eq (f : p.obj Y ⟶ X) :
    a.lift f = a.diag Y ≫ t.map f :=
  a.right.homEquiv_unit Y X f

@[reassoc (attr := simp)] theorem incl_desc (f : X ⟶ p.obj Y) :
    a.incl X ≫ p.map (a.desc f) = f := by
  rw [desc_eq, p.map_comp, ← Category.assoc, ← incl_nat, Category.assoc]
  simp

@[reassoc (attr := simp)] theorem lift_proj (f : p.obj Y ⟶ X) :
    p.map (a.lift f) ≫ a.proj X = f := by
  rw [lift_eq, p.map_comp, Category.assoc, proj_nat, diag_proj_assoc]

@[simp] theorem desc_incl_pull (f : t.obj X ⟶ Y) :
    a.desc (a.incl X ≫ p.map f) = f := a.incl_ext (by simp)
@[simp] theorem lift_pull_proj (f : Y ⟶ t.obj X) :
    a.lift (p.map f ≫ a.proj X) = f := a.proj_ext (by simp)

@[reassoc] theorem total_desc (f : X ⟶ X') (g : X' ⟶ p.obj Y) :
    t.map f ≫ a.desc g = a.desc (f ≫ g) := by simp [desc_eq]
@[reassoc] theorem lift_total (f : p.obj Y ⟶ X) (g : X ⟶ X') :
    a.lift f ≫ t.map g = a.lift (f ≫ g) := by simp [lift_eq]
@[reassoc] theorem desc_comp (f : X ⟶ p.obj Y) (g : Y ⟶ Y') :
    a.desc f ≫ g = a.desc (f ≫ p.map g) := a.incl_ext (by simp)
@[reassoc] theorem comp_lift (f : Y ⟶ Y') (g : p.obj Y' ⟶ X) :
    f ≫ a.lift g = a.lift (p.map f ≫ g) := a.proj_ext (by simp)

def sum (f : p.obj Y ⟶ p.obj Y') : Y ⟶ Y' :=
  a.diag Y ≫ t.map f ≫ a.fold Y'

@[reassoc] theorem lift_desc (f : p.obj Y ⟶ X) (g : X ⟶ p.obj Y') :
    a.lift f ≫ a.desc g = a.sum (f ≫ g) := by simp [sum, lift_eq, desc_eq]

def blocks (f : t.obj X ⟶ t.obj X') : X ⟶ X' :=
  a.incl X ≫ p.map f ≫ a.proj X'

@[simp] theorem blocks_total (f : X ⟶ X') : a.blocks (t.map f) = f := by
  simp [blocks, proj_nat]

@[simp] theorem blocks_id : a.blocks (𝟙 (t.obj X)) = 𝟙 X := by simp [blocks]

theorem blocks_pre {X'' : D} (f : X ⟶ X') (g : t.obj X' ⟶ t.obj X'') :
    a.blocks (t.map f ≫ g) = f ≫ a.blocks g := by
  simp [blocks, incl_nat_assoc]

theorem blocks_post {X'' : D} (f : t.obj X ⟶ t.obj X') (g : X' ⟶ X'') :
    a.blocks (f ≫ t.map g) = a.blocks f ≫ g := by
  simp [blocks, proj_nat]

include a in
theorem faithful : t.Faithful where
  map_injective h := by simpa using congrArg a.blocks h

include a in
theorem reflectsIsomorphisms : t.ReflectsIsomorphisms where
  reflects f h :=
    ⟨a.blocks (inv (t.map f)), by rw [← blocks_pre]; simp, by rw [← blocks_post]; simp⟩

variable {C' D' : Type*} [Category* C'] [Category* D']
    {p' : C' ⥤ D'} {t' : D' ⥤ C'}

/-- Compatibility of batch adjunctions across functors on both sides,
commuting up to (specified) natural isomorphisms. -/
structure Hom (a : BatchAdj p t) (b : BatchAdj p' t') (F : C ⥤ C') (G : D ⥤ D') where
  pull (Y : C) : G.obj (p.obj Y) ≅ p'.obj (F.obj Y)
  total (X : D) : F.obj (t.obj X) ≅ t'.obj (G.obj X)
  pull_nat {Y Y' : C} (f : Y ⟶ Y') :
    G.map (p.map f) ≫ (pull _).hom = (pull _).hom ≫ p'.map (F.map f)
  total_nat {X X' : D} (f : X ⟶ X') :
    F.map (t.map f) ≫ (total _).hom = (total _).hom ≫ t'.map (G.map f)
  incl (X : D) :
    G.map (a.incl X) ≫ (pull _).hom ≫ p'.map (total _).hom = b.incl _
  proj (X : D) :
    (pull _).hom ≫ p'.map (total X).hom ≫ b.proj _ = G.map (a.proj X)

namespace Hom
variable {a} {b : BatchAdj p' t'} {F : C ⥤ C'} {G : D ⥤ D'}
    (H : Hom a b F G)

attribute [reassoc] pull_nat total_nat incl proj

def pullIso : p ⋙ G ≅ F ⋙ p' :=
  NatIso.ofComponents H.pull (fun f => H.pull_nat f)
def totalIso : t ⋙ F ≅ G ⋙ t' :=
  NatIso.ofComponents H.total (fun f => H.total_nat f)

@[reassoc] theorem desc_inv (f : X ⟶ p.obj Y) :
    (H.total X).inv ≫ F.map (a.desc f) = b.desc (G.map f ≫ (H.pull Y).hom) := by
  apply b.incl_ext
  rw [incl_desc, ← H.incl, Category.assoc, Category.assoc, ← p'.map_comp,
    Iso.hom_inv_id_assoc, ← H.pull_nat, ← G.map_comp_assoc, incl_desc]

@[reassoc] theorem map_desc (f : X ⟶ p.obj Y) :
    F.map (a.desc f) = (H.total X).hom ≫ b.desc (G.map f ≫ (H.pull Y).hom) := by
  rw [← H.desc_inv, Iso.hom_inv_id_assoc]

@[reassoc] theorem lift_total (f : p.obj Y ⟶ X) :
    F.map (a.lift f) ≫ (H.total X).hom = b.lift ((H.pull Y).inv ≫ G.map f) := by
  apply b.proj_ext
  rw [lift_proj, ← cancel_epi (H.pull Y).hom, Iso.hom_inv_id_assoc, p'.map_comp,
    Category.assoc, ← H.pull_nat_assoc, H.proj, ← G.map_comp, lift_proj]

@[reassoc] theorem map_lift (f : p.obj Y ⟶ X) :
    F.map (a.lift f) = b.lift ((H.pull Y).inv ≫ G.map f) ≫ (H.total X).inv := by
  rw [← H.lift_total]
  simp

@[reassoc] theorem map_fold (Y : C) :
    F.map (a.fold Y) = (H.total _).hom ≫ t'.map (H.pull Y).hom ≫ b.fold _ := by
  simpa [desc_eq] using H.map_desc (𝟙 (p.obj Y))

@[reassoc] theorem map_diag (Y : C) :
    F.map (a.diag Y) = b.diag _ ≫ t'.map (H.pull Y).inv ≫ (H.total _).inv := by
  simpa [lift_eq] using H.map_lift (𝟙 (p.obj Y))

@[reassoc] theorem map_sum (f : p.obj Y ⟶ p.obj Y') :
    F.map (a.sum f) = b.sum ((H.pull Y).inv ≫ G.map f ≫ (H.pull Y').hom) := by
  rw [← Category.id_comp f, ← lift_desc, F.map_comp, H.map_lift, H.map_desc,
    Category.assoc, Iso.inv_hom_id_assoc, lift_desc]
  simp

@[reassoc] theorem map_blocks (f : t.obj X ⟶ t.obj X') :
    G.map (a.blocks f) = b.blocks ((H.total X).inv ≫ F.map f ≫ (H.total X').hom) := by
  rw [blocks, blocks, ← H.incl, Category.assoc, Category.assoc, ← p'.map_comp_assoc,
    Iso.hom_inv_id_assoc, p'.map_comp, Category.assoc, ← H.pull_nat_assoc, H.proj]
  simp

/-- The total comparison is determined by the pull comparison. -/
theorem total_inv (X : D) :
    (H.total X).inv = b.desc (G.map (a.incl X) ≫ (H.pull _).hom) := by
  apply b.incl_ext
  rw [incl_desc, ← H.incl]
  simp

theorem total_hom (X : D) :
    (H.total X).hom = b.lift ((H.pull _).inv ≫ G.map (a.proj X)) := by
  apply b.proj_ext
  rw [lift_proj, ← H.proj, Iso.inv_hom_id_assoc]

theorem ext {H K : Hom a b F G} (h : ∀ Y, H.pull Y = K.pull Y) : H = K := by
  have h' : ∀ X, H.total X = K.total X := by
    intro X
    ext
    rw [H.total_hom, K.total_hom, h]
  cases H; cases K
  congr
  · exact funext h
  · exact funext h'

variable {C'' D'' : Type*} [Category* C''] [Category* D'']
  {p'' : C'' ⥤ D''} {t'' : D'' ⥤ C''} {c : BatchAdj p'' t''}
  {F' : C' ⥤ C''} {G' : D' ⥤ D''}
  (K : Hom b c F' G')

set_option backward.isDefEq.respectTransparency false in
def trans : Hom a c (F ⋙ F') (G ⋙ G') where
  pull Y := G'.mapIso (H.pull Y) ≪≫ K.pull _
  total X := F'.mapIso (H.total X) ≪≫ K.total _
  pull_nat f := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, Category.assoc]
    rw [← G'.map_comp_assoc, H.pull_nat, G'.map_comp, Category.assoc, K.pull_nat]
  total_nat f := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, Category.assoc]
    rw [← F'.map_comp_assoc, H.total_nat, F'.map_comp, Category.assoc, K.total_nat]
  incl X := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
      Functor.map_comp, Category.assoc]
    rw [← K.pull_nat_assoc, ← G'.map_comp_assoc (H.pull _).hom, ← G'.map_comp_assoc,
      H.incl, K.incl]
    rfl
  proj X := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
      Functor.map_comp, Category.assoc]
    erw [← K.pull_nat_assoc, K.proj, ← G'.map_comp, ← G'.map_comp, H.proj]

end Hom
end BatchAdj
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
