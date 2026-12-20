module

public import OAI.NumberTheory.BSD.C12.BLex.XPProperties
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.RelMap
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Existence of bundle-valued external products

* `CanXP.of_over`: in suitable geometry, existence over suffices.
* `ProductOK.canBXP` for linear modules (also binary).
* `ProductOK₂.canBXP_balanced`.
* `FParts.canBBox`, `FParts₂.canBBox`, `FParts₂.canBBox_balanced`.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG
open RankCircuits.EC (Geo)

variable [LexCogenAPI]
variable {A : AC} [A.Tensor]

section Nary

section
variable {T : LexChart}
variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F : ∀ i, BLex (S i) A}

namespace XP

variable (F)
variable {X : LexMod T A.C} {Y : LexMod T A.G}
variable (x : LexMod.XP p (fun i => (F i).over) X)
variable (y : LexMod.XP p (fun i => (F i).gen) Y)
variable (d : LexMod.DenseFor p (X.push A.η) Y)

/-- Glue external products with prescribed generic fiber. -/
@[implicit_reducible] def glue : BLex T A :=
  ⟨X, Y, x.mapLink y (fun i => (F i).link) d,
    free_of_over F x d.toSplitCogen⟩

@[acproj] theorem glue_over : (glue F x y d).over = X := rfl
@[acproj] theorem glue_gen : (glue F x y d).gen = Y := rfl

def glueXP : XP p F (glue F x y d) :=
  ⟨x, y, x.rel_mapLink y (fun i => (F i).link) d⟩

@[simp] theorem glueXP_over : (glueXP F x y d).over = x := rfl
@[simp] theorem glueXP_gen : (glueXP F x y d).gen = y := rfl

end XP

variable {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X]

section

variable {k : A.KLin K} (h : LexMod.ProductOK K p)
include h

theorem CanXP.of_over
    (x : LexMod.CanXP T k.C p fun i => (F i).over) :
    CanXP T k p F := by
  have hx := x.isLinear.push k.linear
  have y : LexMod.CanXP T k.G p fun i => (F i).gen :=
    ⟨_, ⟨x.xp.pushAlong (fun i => (F i).link) (.refl _)⟩, hx⟩
  exact ⟨x, y, XP.free_of_over F x.xp h.cogen,
    x.xp.exists_rel y.xp (fun i => (F i).link) (h.denseFor hx y.isLinear)⟩

theorem XP.canXP {G : BLex T A} (x : XP p F G)
    (lin : G.IsLinear k) : CanXP T k p F :=
  .of_over h ⟨_, ⟨x.over⟩, lin.over⟩

end

variable [LexMod.XPAPI] (h : LexMod.ProductOK K p)
include h

theorem _root_.OAI.NumberTheory.BSD.LexMod.ProductOK.canBXP
    (k : A.KLin K) (lin : ∀ i, (F i).IsLinear k) :
    BLex.CanXP T k p F :=
  .of_over h (h.canXP k.C (fun i => (lin i).over)
    (fun i U => ((F i).obj U).flat))

end

variable [LexMod.XPAPI] [LexMod.XPStageAPI] {E : Geo}
variable {ι : Type} [Finite ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) A}
variable (h : FParts s t)
include h

theorem _root_.OAI.NumberTheory.BSD.FParts.canBBox (k : A.KLin Kalg)
    (lin : ∀ i, (F i).IsLinear k) :
    CanBox k t F :=
  (h.boxOK E).canBXP k lin

end Nary

section Binary

section
variable {T : LexChart}
variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ : BLex S₁ A} {F₂ : BLex S₂ A}

namespace XP₂

variable (F₁ F₂)
variable {X : LexMod T A.C} {Y : LexMod T A.G}
variable (x : LexMod.XP₂ p₁ p₂ F₁.over F₂.over X)
variable (y : LexMod.XP₂ p₁ p₂ F₁.gen F₂.gen Y)
variable (d : LexMod.SplitDense₂ p₁ p₂)

/-- Glue external products with prescribed generic fiber. -/
@[implicit_reducible] def glue : BLex T A :=
  ⟨X, Y, x.mapLink y F₁.link F₂.link d,
    free_of_over F₁ F₂ x d.toSplitCogen₂⟩

@[acproj] theorem glue_over : (glue F₁ F₂ x y d).over = X := rfl
@[acproj] theorem glue_gen : (glue F₁ F₂ x y d).gen = Y := rfl

def glueXP : XP₂ p₁ p₂ F₁ F₂ (glue F₁ F₂ x y d) :=
  ⟨x, y, x.rel_mapLink y F₁.link F₂.link d⟩

@[simp] theorem glueXP_over : (glueXP F₁ F₂ x y d).over = x := rfl
@[simp] theorem glueXP_gen : (glueXP F₁ F₂ x y d).gen = y := rfl

end XP₂

section
variable (d : LexMod.SplitDense₂ p₁ p₂)
include d

theorem CanXP₂.of_over
    (x : LexMod.CanXP₂ T p₁ p₂ F₁.over F₂.over) : CanXP₂ T p₁ p₂ F₁ F₂ := by
  have y : LexMod.CanXP₂ T p₁ p₂ F₁.gen F₂.gen :=
    ⟨_, ⟨x.xp.pushAlong F₁.link F₂.link (.refl _)⟩⟩
  exact ⟨x, y, XP₂.free_of_over F₁ F₂ x.xp d.toSplitCogen₂,
    x.xp.exists_rel y.xp F₁.link F₂.link d⟩

theorem XP₂.canXP {G : BLex T A} (x : XP₂ p₁ p₂ F₁ F₂ G) : CanXP₂ T p₁ p₂ F₁ F₂ :=
  .of_over d ⟨_, ⟨x.over⟩⟩

end

variable {K : Type} [CommRing K] [Over K T.X] [Over K S₁.X] [Over K S₂.X]

variable [LexMod.XPAPI] (h : LexMod.ProductOK₂ K p₁ p₂)
include h

theorem _root_.OAI.NumberTheory.BSD.LexMod.ProductOK₂.canBXP_balanced (bal : BLex.Balanced K F₁ F₂) :
    BLex.CanXP₂ T p₁ p₂ F₁ F₂ :=
  .of_over h.dense (h.canXP_balanced bal (fun U => (F₁.obj U).flat) (fun U => (F₂.obj U).flat))

theorem _root_.OAI.NumberTheory.BSD.LexMod.ProductOK₂.canBXP
    (k : A.KLin K) (lin₁ : F₁.IsLinear k) (lin₂ : F₂.IsLinear k) :
    BLex.CanXP₂ T p₁ p₂ F₁ F₂ :=
  h.canBXP_balanced (BLex.Balanced.of_linear k lin₁ lin₂)

end

variable [LexMod.XPAPI] [LexMod.XPStageAPI] {E : Geo}
variable {s₁ s₂ : Scope} {t : Scope}
variable {F₁ : BLex (widthChart E s₁) A} {F₂ : BLex (widthChart E s₂) A}
variable (h : FParts₂ s₁ s₂ t)
include h

theorem _root_.OAI.NumberTheory.BSD.FParts₂.canBBox_balanced (bal : Balanced Kalg F₁ F₂) :
    CanBox₂ t F₁ F₂ :=
  (h.boxOK E).canBXP_balanced bal

theorem _root_.OAI.NumberTheory.BSD.FParts₂.canBBox (k : A.KLin Kalg)
    (lin₁ : F₁.IsLinear k) (lin₂ : F₂.IsLinear k) :
    CanBox₂ t F₁ F₂ :=
  (h.boxOK E).canBXP k lin₁ lin₂

end Binary

end OAI.NumberTheory.BSD.BLex
