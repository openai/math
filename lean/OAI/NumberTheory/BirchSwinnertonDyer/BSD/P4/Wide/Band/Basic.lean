module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP

/-!
# The Laurent object of a band (`Band`)

Complete to the right and take union to the left. We have
* `X.tail k` in IP, coming from `X.tailPro k` in Pro, with projections
  `X.tailπ k l` to finite bands `X.B k l`. It's the limit in both categories.
* `X.head l` in IP with injections `X.headι k l` from the bands; colimit.
* `X.laur` in IP with injections `X.tailι k` from tails (colimit),
  and projections `X.headπ l` to heads.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Wide.Band

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
variable (X : Band C)

open Opposite

/-- Vary the right endpoint. -/
@[simps]
def tailDiagram (k : ℝ) : ℝᵒᵖ ⥤ C where
  obj l := X.B k l.unop
  map u := X.tr le_rfl (leOfHom u.unop)
  map_id _ := X.tr_refl _ _
  map_comp _ _ := (X.tr_tr ..).symm

def tailPro (k : ℝ) : Pro C := limit (X.tailDiagram k ⋙ Pro.const)

def tailπPro (k l : ℝ) : X.tailPro k ⟶ Pro.const.obj (X.B k l) :=
  limit.π (X.tailDiagram k ⋙ Pro.const) (op l)

def tail (k : ℝ) : IP C := Ind.yoneda.obj (X.tailPro k)

def tailπ (k l : ℝ) : X.tail k ⟶ IP.const.obj (X.B k l) :=
  Ind.yoneda.map (X.tailπPro k l)

def tailCone (k : ℝ) : Cone (X.tailDiagram k ⋙ IP.const) :=
  Ind.yoneda.mapCone (limit.cone (X.tailDiagram k ⋙ Pro.const))

def isLimitTail (k : ℝ) : IsLimit (X.tailCone k) :=
  isLimitOfPreserves Ind.yoneda (limit.isLimit (X.tailDiagram k ⋙ Pro.const))

@[reassoc]
lemma tailπ_tr (k : ℝ) {l l' : ℝ} (hl : l' ≤ l) :
    X.tailπ k l ≫ IP.const.map (X.tr le_rfl hl) = X.tailπ k l' :=
  (X.tailCone k).w (homOfLE hl).op

section
variable {k : ℝ} {Z : IP C}

lemma tail_ext {f g : Z ⟶ X.tail k} (h : ∀ l, f ≫ X.tailπ k l = g ≫ X.tailπ k l) :
    f = g :=
  (X.isLimitTail k).hom_ext fun l => h l.unop

variable (p : ∀ l, Z ⟶ IP.const.obj (X.B k l))
    (hp : ∀ (l l' : ℝ) (hl : l' ≤ l), p l ≫ IP.const.map (X.tr le_rfl hl) = p l')

def tailLift : Z ⟶ X.tail k :=
  (X.isLimitTail k).lift
    { pt := Z
      π := {
        app := fun l => p l.unop
        naturality := by
          intro _ _ u
          exact (Category.id_comp _).trans (hp _ _ (leOfHom u.unop)).symm } }

@[reassoc]
lemma tailLift_π (l : ℝ) : X.tailLift p hp ≫ X.tailπ k l = p l :=
  (X.isLimitTail k).fac _ (op l)

end

def tailDiagramTr {k k' : ℝ} (hk : k' ≤ k) : X.tailDiagram k ⟶ X.tailDiagram k' where
  app _ := X.tr hk le_rfl
  naturality _ _ _ := (X.tr_tr ..).trans (X.tr_tr ..).symm

def tailTrPro {k k' : ℝ} (hk : k' ≤ k) : X.tailPro k ⟶ X.tailPro k' :=
  limMap (Functor.whiskerRight (X.tailDiagramTr hk) Pro.const)

@[reassoc]
lemma tailTrPro_π {k k' : ℝ} (hk : k' ≤ k) (l : ℝ) :
    X.tailTrPro hk ≫ X.tailπPro k' l =
      X.tailπPro k l ≫ Pro.const.map (X.tr hk le_rfl) :=
  limMap_π (Functor.whiskerRight (X.tailDiagramTr hk) Pro.const) (op l)

def tailTr {k k' : ℝ} (hk : k' ≤ k) : X.tail k ⟶ X.tail k' :=
  Ind.yoneda.map (X.tailTrPro hk)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma tailTr_π {k k' : ℝ} (hk : k' ≤ k) (l : ℝ) :
    X.tailTr hk ≫ X.tailπ k' l = X.tailπ k l ≫ IP.const.map (X.tr hk le_rfl) := by
  unfold tailTr tailπ
  erw [← Functor.map_comp, tailTrPro_π, Functor.map_comp]
  rfl

@[simp]
lemma tailTr_refl (k : ℝ) : X.tailTr (le_refl k) = 𝟙 _ := by
  apply X.tail_ext
  intro l
  rw [tailTr_π, X.tr_refl, IP.const.map_id, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
lemma tailTr_tailTr {k k' k'' : ℝ} (h : k' ≤ k) (h' : k'' ≤ k') :
    X.tailTr h ≫ X.tailTr h' = X.tailTr (h'.trans h) := by
  apply X.tail_ext
  intro l
  rw [Category.assoc, tailTr_π, tailTr_π_assoc, ← Functor.map_comp, X.tr_tr, tailTr_π]

/-- Vary the left endpoint. -/
@[simps]
def headDiagram (l : ℝ) : ℝᵒᵖ ⥤ C where
  obj k := X.B k.unop l
  map u := X.tr (leOfHom u.unop) le_rfl
  map_id _ := X.tr_refl _ _
  map_comp _ _ := (X.tr_tr ..).symm

def head (l : ℝ) : IP C := colimit (X.headDiagram l ⋙ IP.const)

def headι (k l : ℝ) : IP.const.obj (X.B k l) ⟶ X.head l :=
  colimit.ι (X.headDiagram l ⋙ IP.const) (op k)

def headCocone (l : ℝ) : Cocone (X.headDiagram l ⋙ IP.const) :=
  colimit.cocone _

def isColimitHead (l : ℝ) : IsColimit (X.headCocone l) :=
  colimit.isColimit _

@[reassoc]
lemma tr_headι {k k' : ℝ} (hk : k' ≤ k) (l : ℝ) :
    IP.const.map (X.tr hk le_rfl) ≫ X.headι k' l = X.headι k l :=
  (X.headCocone l).w (homOfLE hk).op

section
variable {l : ℝ} {Z : IP C}

lemma head_ext {f g : X.head l ⟶ Z} (h : ∀ k, X.headι k l ≫ f = X.headι k l ≫ g) :
    f = g :=
  (X.isColimitHead l).hom_ext fun k => h k.unop

variable (p : ∀ k, IP.const.obj (X.B k l) ⟶ Z)
    (hp : ∀ (k k' : ℝ) (hk : k' ≤ k), IP.const.map (X.tr hk le_rfl) ≫ p k' = p k)

def headDesc : X.head l ⟶ Z :=
  (X.isColimitHead l).desc
    { pt := Z
      ι := {
        app := fun k => p k.unop
        naturality := by
          intro _ _ u
          exact (hp _ _ (leOfHom u.unop)).trans (Category.comp_id _).symm } }

@[reassoc]
lemma headι_desc (k : ℝ) : X.headι k l ≫ X.headDesc p hp = p k :=
  (X.isColimitHead l).fac _ (op k)

end

def headDiagramTr {l l' : ℝ} (hl : l' ≤ l) : X.headDiagram l ⟶ X.headDiagram l' where
  app _ := X.tr le_rfl hl
  naturality _ _ _ := (X.tr_tr ..).trans (X.tr_tr ..).symm

def headTr {l l' : ℝ} (hl : l' ≤ l) : X.head l ⟶ X.head l' :=
  colimMap (Functor.whiskerRight (X.headDiagramTr hl) IP.const)

@[reassoc]
lemma headι_tr (k : ℝ) {l l' : ℝ} (hl : l' ≤ l) :
    X.headι k l ≫ X.headTr hl = IP.const.map (X.tr le_rfl hl) ≫ X.headι k l' :=
  ι_colimMap (Functor.whiskerRight (X.headDiagramTr hl) IP.const) (op k)

@[simp]
lemma headTr_refl (l : ℝ) : X.headTr (le_refl l) = 𝟙 _ := by
  apply X.head_ext
  intro k
  rw [headι_tr, X.tr_refl, IP.const.map_id, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
lemma headTr_headTr {l l' l'' : ℝ} (h : l' ≤ l) (h' : l'' ≤ l') :
    X.headTr h ≫ X.headTr h' = X.headTr (h'.trans h) := by
  apply X.head_ext
  intro k
  rw [headι_tr_assoc, headι_tr, ← IP.const.map_comp_assoc, X.tr_tr, headι_tr]

@[simps]
def tails : ℝᵒᵖ ⥤ IP C where
  obj k := X.tail k.unop
  map u := X.tailTr (leOfHom u.unop)
  map_id _ := X.tailTr_refl _
  map_comp _ _ := (X.tailTr_tailTr ..).symm

@[simps]
def heads : ℝᵒᵖ ⥤ IP C where
  obj l := X.head l.unop
  map u := X.headTr (leOfHom u.unop)
  map_id _ := X.headTr_refl _
  map_comp _ _ := (X.headTr_headTr ..).symm

def laur : IP C := colimit X.tails

def tailι (k : ℝ) : X.tail k ⟶ X.laur := colimit.ι X.tails (op k)

def ipLaurCocone : Cocone X.tails := colimit.cocone _

def isColimitLaur : IsColimit X.ipLaurCocone := colimit.isColimit _

@[reassoc (attr := simp)]
lemma tailTr_ι {k k' : ℝ} (hk : k' ≤ k) :
    X.tailTr hk ≫ X.tailι k' = X.tailι k :=
  X.ipLaurCocone.w (homOfLE hk).op

section
variable {Z : IP C}

lemma laurIP_ext {f g : X.laur ⟶ Z} (h : ∀ k, X.tailι k ≫ f = X.tailι k ≫ g) :
    f = g :=
  X.isColimitLaur.hom_ext fun k => h k.unop

variable (p : ∀ k, X.tail k ⟶ Z)
    (hp : ∀ (k k' : ℝ) (hk : k' ≤ k), X.tailTr hk ≫ p k' = p k)

def laurIPDesc : X.laur ⟶ Z :=
  X.isColimitLaur.desc
    { pt := Z
      ι := {
        app := fun k => p k.unop
        naturality := by
          intro _ _ u
          exact (hp _ _ (leOfHom u.unop)).trans (Category.comp_id _).symm } }

@[reassoc]
lemma tailι_desc (k : ℝ) : X.tailι k ≫ X.laurIPDesc p hp = p k :=
  X.isColimitLaur.fac _ (op k)

end

def headπ (l : ℝ) : X.laur ⟶ X.head l :=
  X.laurIPDesc (fun k => X.tailπ k l ≫ X.headι k l) (by
    intro k k' hk
    rw [X.tailTr_π_assoc, X.tr_headι])

@[reassoc]
lemma tailι_headπ (k l : ℝ) :
    X.tailι k ≫ X.headπ l = X.tailπ k l ≫ X.headι k l := by
  rw [headπ, tailι_desc]

@[reassoc (attr := simp)]
lemma headπ_tr {l l' : ℝ} (hl : l' ≤ l) :
    X.headπ l ≫ X.headTr hl = X.headπ l' := by
  apply X.laurIP_ext
  intro k
  rw [X.tailι_headπ_assoc, X.headι_tr, X.tailπ_tr_assoc, X.tailι_headπ]

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
