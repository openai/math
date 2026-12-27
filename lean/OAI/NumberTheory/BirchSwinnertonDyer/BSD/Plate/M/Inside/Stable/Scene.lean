module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Right
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Assoc
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Effective symmetric monoidal category

The laws follow from the laws on diagrams,
using extension of naturality from raw arrows to all arrows.

Here we switch to mathlib category notation. Instances are
scoped to namespace `Stable` (for use in stabilization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory

scoped instance : Category Obj where
  Hom := Eff
  id := Eff.id
  comp := Eff.comp
  id_comp := Eff.id_comp
  comp_id := Eff.comp_id
  assoc := Eff.assoc

scoped instance : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (Eff X Y))
  add_comp := by intros; exact Eff.add_comp ..
  comp_add := by intros; exact Eff.comp_add ..

variable {X Y Z W : Obj}


scoped instance : Module ℚ (X ⟶ Y) := Eff.rat ..

def see : (X ⟶ Y) →+ H Y ⇒ᶜ H X := Eff.realize

@[simp] lemma see_id (X : Obj) : see (𝟙 X) = CM.id _ := Eff.b_id X

@[simp] lemma see_comp (f : X ⟶ Y) (g : Y ⟶ Z) : see (f ≫ g) = (see f) ⊚ see g :=
  Eff.b_comp ..

def put : (X ⟶ᵈ Y) →+ (X ⟶ Y) := Eff.raw

@[simp] lemma see_put (s : X ⟶ᵈ Y) : see (put s) = Raw.b s := Eff.b_raw s

lemma put_id (X : Obj) : put X.id = 𝟙 X := Eff.raw_id X

lemma put_post (s : X ⟶ᵈ Y) (t : Y ⟶ᵈ Z) :
    put (s ≫ᵈ t) = put s ≫ put t :=
  Eff.raw_post ..

def putIso (e : X.Iso Y) : X ≅ Y where
  hom := put e.hom
  inv := put e.inv
  hom_inv_id := by rw [← put_post,e.hom_inv,put_id]
  inv_hom_id := by rw [← put_post,e.inv_hom,put_id]

def Strong (f : X ⟶ Y) := (see f).Sect

lemma Strong.cancel {f : X ⟶ Y} (h : Strong f) {g k : Y ⟶ Z} (e : f ≫ g = f ≫ k) :
    g = k := by
  apply sub_eq_zero.mp
  apply Eff.epi h
  change f ≫ (g-k) = 0
  rw [Preadditive.comp_sub,e,sub_self]

lemma Strong.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Strong f) (hg : Strong g) :
    Strong (f ≫ g) := by
  rw [Strong,see_comp]
  exact CM.Sect.comp hf hg

lemma strong_iso (f : X ⟶ Y) [IsIso f] : Strong f :=
  ⟨see (inv f),by rw [← see_comp,IsIso.inv_hom_id,see_id]⟩

lemma present (f : X ⟶ Y) :
    ∃ A : Obj, ∃ s : A ⟶ᵈ X, ∃ t : A ⟶ᵈ Y, Strong (put s) ∧ put s ≫ f = put t := by
  obtain ⟨A,s,t,c,p⟩ := Eff.rep f
  obtain ⟨s,rfl⟩ := Red.surj s
  obtain ⟨t,rfl⟩ := Red.surj t
  rw [Red.Cover,Red.b_q] at c
  exact ⟨A,s,t,by rwa [Strong,see_put],p.eq⟩

/-- Extending naturality using a denominator. -/
lemma stretch {F G : Obj → Obj}
    (m : ∀ {X Y : Obj}, (X ⟶ Y) → (F X ⟶ F Y))
    (n : ∀ {X Y : Obj}, (X ⟶ Y) → (G X ⟶ G Y))
    (α : ∀ X, F X ⟶ G X)
    (mc : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), m (f ≫ g) = m f ≫ m g)
    (nc : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), n (f ≫ g) = n f ≫ n g)
    (strong : ∀ {X Y} {f : X ⟶ Y}, Strong f → Strong (m f))
    (raw : ∀ {X Y} (s : X ⟶ᵈ Y), m (put s) ≫ α Y = α X ≫ n (put s))

    (f : X ⟶ Y) :
    m f ≫ α Y = α X ≫ n f := by
  obtain ⟨_,s,_,c,e⟩ := present f
  apply (strong c).cancel
  rw [← assoc,← mc,e,raw,← e,nc,← assoc (m (put s)),raw,assoc]

abbrev term := QP.trivialIsTerminal ℚ

@[instance_reducible] def swap (X Y : Obj) : X.tensor Y ≅ Y.tensor X :=
  putIso (Dia.braiding X Y)

@[instance_reducible] def structureSM : MonoidalCategoryStruct Obj where
  tensorObj := Dia.tensor
  tensorUnit := point
  whiskerRight := Eff.right
  whiskerLeft X {Y Z} f :=
    (swap X Y).hom ≫ (Eff.right f X : Y.tensor X ⟶ Z.tensor X) ≫ (swap X Z).inv
  associator X Y Z := putIso (Dia.associator X Y Z)
  leftUnitor X := putIso (Dia.leftUnitor term X)
  rightUnitor X := putIso (Dia.rightUnitor term X)

section
attribute [local instance] structureSM

lemma see_right (f : X ⟶ Y) (Z) :
    see (f ▷ Z) = (see f).right Z := Eff.b_right ..

lemma put_right (s : X ⟶ᵈ Y) (Z) :
    put (s.tensorRight Z) = put s ▷ Z :=
  (Eff.raw_right ..).symm

lemma left_def (f : X ⟶ Y) (Z : Obj) :
    Z ◁ f = (swap Z X).hom ≫ f ▷ Z ≫ (swap Z Y).inv := rfl

lemma put_swap (X Y) : put (Dia.braiding X Y).hom = (swap X Y).hom := rfl

lemma put_left (s : X ⟶ᵈ Y) (Z) :
    put (s.tensorLeft Z) = Z ◁ put s := by
  rw [left_def,← assoc]
  apply (cancel_mono (swap Z Y).hom).mp
  rw [assoc, Iso.inv_hom_id,comp_id,← put_swap,← put_swap,← put_right]
  erw [← put_post, ← put_post,Dia.tensorLeft_braiding₀]
  rfl

lemma cr (f : X ⟶ Y) (g : Y ⟶ Z) (W) : (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W :=
  Eff.comp_right ..

lemma cl (f : X ⟶ Y) (g : Y ⟶ Z) (W : Obj) : W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  simp [left_def,cr]

lemma Strong.right {f : X ⟶ Y} (h : Strong f) (Z) : Strong (f ▷ Z) := by
  rw [Strong,see_right]; exact CM.Sect.right h Z

lemma Strong.left {f : X ⟶ Y} (h : Strong f) (Z : Obj) : Strong (Z ◁ f) := by
  rw [left_def]
  exact (strong_iso _).comp ((h.right Z).comp (strong_iso _))

lemma exchange (f : X ⟶ Y) (g : Z ⟶ W) :
    X ◁ g ≫ f ▷ W = f ▷ Z ≫ Y ◁ g := by
  refine stretch (F := (X ⊗ ·)) (G := (Y ⊗ ·))
    (X ◁ ·) (Y ◁ ·) (f ▷ ·)
    (cl · · _) (cl · · _) (fun h => h.left _) ?_ g
  intro A B s
  symm
  refine stretch (F := (· ⊗ A)) (G := (· ⊗ B))
    (· ▷ A) (· ▷ B) (· ◁ put s)
    (cr · · _) (cr · · _) (fun h => h.right _) ?_ f
  intro U V t
  rw [← put_left, ← put_right, ← put_left, ← put_right]
  erw [← put_post, ← put_post]
  simp [Dia.Hom.tensorLeft_eq,Dia.Hom.tensorRight_eq]

lemma tensor_def (f : X ⟶ Y) (g : Z ⟶ W) :
    f ⊗ₘ g = f ▷ Z ≫ Y ◁ g := rfl

lemma put_tensor (s : X ⟶ᵈ Y) (t : Z ⟶ᵈ W) : put (s.tensor t) = put s ⊗ₘ put t := by
  rw [Dia.Hom.tensor_def,put_post,put_right,put_left,tensor_def]

lemma tc {X' Z' : Obj} (f : X ⟶ Y) (g : Z ⟶ W) (j : Y ⟶ X') (k : W ⟶ Z') :
    (f ⊗ₘ g) ≫ (j ⊗ₘ k) = (f ≫ j) ⊗ₘ (g ≫ k) := by
  rw [tensor_def, tensor_def, tensor_def, cr, cl, assoc, ← assoc _ (j ▷ W),
    exchange, assoc,assoc]

lemma Strong.tensor {f : X ⟶ Y} {g : Z ⟶ W} (h : Strong f) (k : Strong g) :
    Strong (f ⊗ₘ g) :=
  (h.right _).comp (k.left _)

lemma put_assoc (X Y Z : Obj) :
    put (Dia.associator X Y Z).hom = (α_ X Y Z).hom := rfl

lemma put_assoc_inv (X Y Z : Obj) :
    put (Dia.associator X Y Z).inv = (α_ X Y Z).inv := rfl

lemma put_lu (X : Obj) : put (Dia.leftUnitor term X).hom = (λ_ X).hom := rfl
lemma put_ru (X : Obj) : put (Dia.rightUnitor term X).hom = (ρ_ X).hom := rfl

private lemma assoc_sq {X' Y' Z' : Obj} (f : X ⟶ᵈ X') (g : Y ⟶ᵈ Y') (k : Z ⟶ᵈ Z') :
    ((put f ⊗ₘ put g) ⊗ₘ put k) ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).hom ≫ (put f ⊗ₘ put g ⊗ₘ put k) := by
  simpa only [put_post,put_tensor,put_assoc] using congrArg put (Dia.associator_natural f g k)

scoped instance monoidal : MonoidalCategory Obj where
  toMonoidalCategoryStruct := structureSM
  tensorHom_def := tensor_def
  id_tensorHom_id X Y := by
    rw [← put_id,← put_id Y,← put_tensor,Dia.Hom.tensor_id,put_id]; rfl
  tensorHom_comp_tensorHom := tc
  whiskerLeft_id X Y := by rw [← put_id, ← put_left,Dia.Hom.tensorLeft_id,put_id]; rfl
  id_whiskerRight X Y := by rw [← put_id, ← put_right,Dia.Hom.tensorRight_id,put_id]; rfl
  associator_naturality f g k := by
    obtain ⟨_,s,s',cs,es⟩ := present f
    obtain ⟨_,t,t',ct,et⟩ := present g
    obtain ⟨_,u,u',cu,eu⟩ := present k
    apply ((cs.tensor ct).tensor cu).cancel
    rw [← assoc,tc,tc,es,et,eu,assoc_sq]
    rw [← assoc _ (α_ _ _ _).hom,assoc_sq,assoc,tc,tc,es,et,eu]
  leftUnitor_naturality f := by
    refine stretch (F := (𝟙_ Obj ⊗ ·)) (G := id)
      (𝟙_ Obj ◁ ·) (fun g => g) (fun X => (λ_ X).hom)
      (cl · · _) (fun _ _ => rfl) (fun h => h.left _) ?_ f
    intro _ _ s
    simpa only [put_post,put_left,put_lu] using! congrArg put (Dia.leftUnitor_natural term s)
  rightUnitor_naturality f := by
    refine stretch (F := (· ⊗ 𝟙_ Obj)) (G := id)
      (· ▷ 𝟙_ Obj) (fun g => g) (fun X => (ρ_ X).hom)
      (cr · · _) (fun _ _ => rfl) (fun h => h.right _) ?_ f
    intro _ _ s
    simpa only [put_post,put_right,put_ru] using! congrArg put (Dia.rightUnitor_natural term s)
  pentagon X Y Z W := by
    simpa only [put_post,put_right,put_left,put_assoc] using! congrArg put (Dia.pentagon X Y Z W)
  triangle X Y := by
    simpa only [put_post,put_left,put_right,put_assoc,put_lu,put_ru]
      using! congrArg put (Dia.triangle term X Y)

end

scoped instance : SymmetricCategory Obj where
  braiding := swap
  braiding_naturality_left f Z := by
    refine stretch (F := (· ⊗ Z)) (G := (Z ⊗ ·))
      (· ▷ Z) (Z ◁ ·) (fun X => (swap X Z).hom)
      (cr · · Z) (cl · · Z) (fun h => h.right _) ?_ f
    intro _ _ s
    simpa only [put_post,put_left,put_right,put_swap] using!
      congrArg put (Dia.tensorRight_braiding₀ s Z)
  braiding_naturality_right X _ _ f := by
    rw [left_def, assoc, assoc, Iso.inv_hom_id, comp_id]
  hexagon_forward X Y Z := by
    simpa only [put_post,put_left,put_right,put_swap,put_assoc]
      using! congrArg put (Dia.hexagon_forward X Y Z)
  hexagon_reverse X Y Z := by
    simpa only [put_post,put_left,put_right,put_swap,put_assoc_inv]
      using! congrArg put (Dia.hexagon_reverse X Y Z)
  symmetry X Y := by
    simpa only [put_post,put_swap,put_id] using! congrArg put (Dia.symmetry X Y)

lemma put_braid (X Y : Obj) : put (Dia.braiding X Y).hom = (β_ X Y).hom := rfl

private lemma ar (f g : X ⟶ Y) (Z) : (f+g) ▷ Z = f ▷ Z + g ▷ Z := Eff.add_right ..
private lemma al (f g : X ⟶ Y) (Z : Obj) : Z ◁ (f+g) = Z ◁ f + Z ◁ g := by
  simp only [left_def,ar,Preadditive.add_comp,Preadditive.comp_add]

scoped instance : MonoidalPreadditive Obj where
  add_whiskerRight _ _ := ar ..
  whiskerLeft_add _ _ := al ..
  zero_whiskerRight {X _ _} := map_zero (AddMonoidHom.mk' (· ▷ X) (ar · · X))
  whiskerLeft_zero {X _ _} := map_zero (AddMonoidHom.mk' (X ◁ ·) (al · · X))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
