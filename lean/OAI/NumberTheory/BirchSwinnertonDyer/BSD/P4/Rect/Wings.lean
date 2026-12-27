module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Truss.Truss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PlateEpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermTests

/-!
# Wide systems at each star

All living in PIP. See Truss. Letter 'w' for value at the wide star,
'b' for the test system on its actual short trims.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

open Truss

namespace QuickProLimit

/- Shortcuts for instance search for limits of small shape when there
are a lot of such diagrams in a pro-category. -/
scoped instance (priority := high) {I : Type} [SmallCategory I]
    {A : Type*} [Category.{v} A] [Abelian A] : HasLimitsOfShape I (Pro A) := inferInstance
scoped instance (priority := high) {I : Type} [SmallCategory I]
    {A : Type*} [Category.{v} A] [Abelian A] (F : I ⥤ Pro A) : HasLimit F := inferInstance

end QuickProLimit
open scoped QuickProLimit

namespace Valid

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X)

section
variable (s : Scene) {I : Slab} {a : ℝ}

abbrev bG := test (x.g ⋙ Pro.const) s
abbrev bL := test (x.l ⋙ Pro.const) s
abbrev bK := test x.k s
abbrev bC (a) := x.restricted (p.crew s) a ⋙ Pro.const
abbrev bE (a) := x.eMove.stripe (p.crew s) a ⋙ Pro.const
abbrev bStep (I) := x.sight.slice (p.crew s) I ⋙ PIP.const

def bGL : x.bG s ⟶ x.bL s :=
  (restrict (p.crew s).ok).map (Functor.whiskerRight x.gl Pro.const)

def bCG (a) : x.bC s a ⟶ x.bG s :=
  Functor.whiskerRight (x.restrictedIn _ a) Pro.const

def bGS (I) : x.bG s ⟶ x.bStep s I :=
  Functor.whiskerRight (x.optMap _ I) Pro.const

def bGE (a) : x.bG s ⟶ x.bE s a :=
  Functor.whiskerRight
    (show (restrict (p.crew s).ok).obj x.g ⟶ x.eMove.stripe _ a from
      ⟨fun j => x.beamer.tail (p.hand j) a, fun _ _ _ =>
        (x.beamer.tail_go _).symm⟩) Pro.const

def bES (i : a ≤ I.lo) : x.bE s a ⟶ x.bStep s I where
  app j := x.EvGet (p.hand j) i
  naturality _ _ _ := x.EvGo_get _ i i _

def bKE (a) : x.bK s ⟶ x.bE s a where
  app j := (x.panel (p.hand j)).inc a
  naturality _ _ f := x.k_map_inc (homOfLE f.le) _

abbrev wG := limit (x.bG s)
abbrev wL := limit (x.bL s)
abbrev wK := limit (x.bK s)
abbrev wC (a) := limit (x.bC s a)
abbrev wE (a) := limit (x.bE s a)
abbrev wStep (I) := limit (x.bStep s I)

abbrev wGL : x.wG s ⟶ x.wL s := limMap (x.bGL s)
abbrev wCG (a) : x.wC s a ⟶ x.wG s := limMap (x.bCG s a)
abbrev wGS (I) : x.wG s ⟶ x.wStep s I := limMap (x.bGS s I)
abbrev wGE (a) : x.wG s ⟶ x.wE s a := limMap (x.bGE s a)
abbrev wES (i : a ≤ I.lo) : x.wE s a ⟶ x.wStep s I := limMap (x.bES s i)
abbrev wKE (a) : x.wK s ⟶ x.wE s a := limMap (x.bKE s a)

def bRaise {a b} (h : a ≤ b) : x.bC s a ⟶ x.bC s b :=
  Functor.whiskerRight (x.restrictedMap _ h) Pro.const

abbrev wRaise {a b} (h : a ≤ b) : x.wC s a ⟶ x.wC s b := limMap (x.bRaise s h)

variable {s} {t : Scene}

abbrev wGtrim (k : Trim s t) : x.wG s ⟶ x.wG t :=
  limit.pre (x.bG s) (trim k)
abbrev wCtrim (k : Trim s t) (a) : x.wC s a ⟶ x.wC t a :=
  limit.pre (x.bC s a) (trim k)
variable (s) {i : Finset ℝ}

/-- Read at a wide star. -/
abbrev wGG (h : i ⊆ s.face) : x.G.diagram.obj i ⟶ x.wG s :=
  project x.G s h

/-- The wide step observation. -/
abbrev wSee (h : i ⊆ s.face) (I) : x.G.diagram.obj i ⟶ x.wStep s I :=
  x.wGG s h ≫ x.wGS s I

end

variable (s : Scene) {i : Finset ℝ} {a : ℝ} {I : Slab}

@[reassoc]
lemma wSee_π (h : i ⊆ s.face) (I) (j) :
    x.wSee s h I ≫ limit.π (x.bStep s I) j =
      x.opt (p.hand j) (h.trans j.property.2.face.le) I := by
  unfold wSee wGG wGS
  rw [Category.assoc,limMap_π,project_π_assoc]
  rfl

@[reassoc]
lemma wGE_S (i : a ≤ I.lo) :
    x.wGE s a ≫ x.wES s i = x.wGS s I := by
  apply limit.hom_ext
  intro j
  unfold wGE wES wGS
  rw [Category.assoc, limMap_π, limMap_π_assoc, limMap_π]
  exact congrArg _ ((Pro.const.map_comp ..).symm.trans
    (congrArg Pro.const.map (x.beamer.tail_get (p.hand j) i)))

@[reassoc]
lemma wCG_S (i : a ≤ I.lo) : x.wCG s a ≫ x.wGS s I = 0 := by
  apply limit.hom_ext
  intro j
  unfold wCG wGS
  rw [Category.assoc, limMap_π, limMap_π_assoc, zero_comp]
  change _ ≫ Pro.const.map (x.gcIn _ _) ≫ Pro.const.map (x.gSee _ _) = _
  rw [← Pro.const.map_comp, x.gcIn_see, x.gcSee_low _ _ i,
    Functor.map_zero, comp_zero]

@[reassoc]
lemma wRaise_G {a b} (h : a ≤ b) : x.wRaise s h ≫ x.wCG s b = x.wCG s a := by
  apply limit.hom_ext
  intro j
  unfold wRaise wCG
  rw [Category.assoc, limMap_π, limMap_π_assoc, limMap_π]
  have e : x.g.map (homOfLE (le_refl (p.hand j))) = 𝟙 _ := x.g.map_id _
  have k := x.gcIn_map (le_refl (p.hand j)) (Aster.canSwitch_same rfl h)
  erw [e,Category.comp_id] at k
  exact congrArg _ ((Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map k.symm))

variable {s} {t : Scene}

@[reassoc]
lemma wGG_trim (h : i ⊆ s.face) (k : Trim s t) :
    x.wGG s h ≫ x.wGtrim k = x.wGG t (h.trans k.le.1) := by
  apply limit.hom_ext
  intro j
  unfold wGG wGtrim
  erw [Category.assoc, limit.pre_π, project_π, project_π]
  rfl

@[reassoc]
lemma wCG_trim (k : Trim s t) (a) :
    x.wCG s a ≫ x.wGtrim k = x.wCtrim k a ≫ x.wCG t a := by
  apply limit.hom_ext
  intro j
  unfold wCG wGtrim wCtrim
  erw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limMap_π,
    limit.pre_π_assoc]
  rfl

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
