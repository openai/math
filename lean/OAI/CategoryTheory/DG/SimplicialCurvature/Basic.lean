import OAI.CategoryTheory.DG.SimplicialDGCat.Potentials
import OAI.CategoryTheory.DG.SplitColimits
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Simplicial potentials determine split diagrams with curvature and comparison maps under reversal and
rescaling.
-/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved SimplicialDGCat SimplicialTotal

abbrev SimplicialCurvedCat := SimplexOp ⥤ WithPotential

abbrev twist := WithPotential.Tw false

variable (V : DG.DGCat ⥤ DG.DGCat) [V.Braided] (H : WithPotential ⥤ WithPotential) [H.Braided]

structure TwistComparison where
  base : H ⋙ WithPotential.forget ⟶ WithPotential.forget ⋙ V
  twisted : H ⋙ twist ⟶ twist ⋙ V
  compatible (P : WithPotential) :
    twisted.app P ≫ V.map (WithPotential.specialize.app P) = WithPotential.specialize.app (H.obj P) ≫ base.app P

structure RealizationComparison (r : TwistComparison V H) where
  lift : post H ⋙ realizePotential ⟶ realizePotential ⋙ H
  monoidal : lift.IsMonoidal
  base : r.base.IsMonoidal
  twisted : r.twisted.IsMonoidal
  lift_includeVertex (P : SimplicialCurvedCat) :
    vertexMap.app ((post H).obj P) ≫ lift.app P = H.map (vertexMap.app P)

attribute [instance] RealizationComparison.monoidal

scoped instance postBraided : (post H).Braided :=
  .mk (Functor.LaxBraided.braided (F := post H))

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved SimplicialDGCat SimplicialTotal

open Functor.LaxMonoidal (μ ε)

section
universe v w u t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type t} [Category.{w} D] [MonoidalCategory D]

/-- Twist the identity across a lax functor. -/
abbrev identitySquare (F : C ⥤ D) : 𝟭 C ⋙ F ⟶ F ⋙ 𝟭 D :=
  𝟙 _

lemma identitySquare_monoidal (F : C ⥤ D) [F.LaxMonoidal] :
    (identitySquare F).IsMonoidal where
  unit := by
    change (ε F ≫ F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε F
    rw [F.map_id]
    simp
  tensor X Y := by
    change (μ F X Y ≫ F.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ F X Y
    rw [F.map_id, id_tensorHom_id]
    simp

end

namespace TwistComparison

def identity : TwistComparison (𝟭 DG.DGCat) (𝟭 WithPotential) where
  base := identitySquare WithPotential.forget
  twisted := identitySquare twist
  compatible _ := (id_comp _).trans (comp_id _).symm

abbrev identitySquareS (F : SimplicialCurvedCat ⥤ WithPotential) :
    post (𝟭 WithPotential) ⋙ F ⟶ F ⋙ 𝟭 WithPotential :=
  𝟙 _

lemma identitySquareS_monoidal (F : SimplicialCurvedCat ⥤ WithPotential) [F.LaxMonoidal] :
    (identitySquareS F).IsMonoidal where
  unit := by
    change (ε F ≫ F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε F
    rw [F.map_id]
    simp
  tensor X Y := by
    change (μ F X Y ≫ F.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ F X Y
    rw [F.map_id, id_tensorHom_id]
    simp

lemma identitySquareS_includeVertex (F : SimplicialCurvedCat ⥤ WithPotential)
    (p : vertex WithPotential ⟶ F) (P) :
    p.app ((post (𝟭 WithPotential)).obj P) ≫ (identitySquareS F).app P = (𝟭 WithPotential).map
      (p.app P) :=
  comp_id _

def identityRealization : RealizationComparison _ _ identity where
  lift := identitySquareS realizePotential
  monoidal := identitySquareS_monoidal realizePotential
  base := identitySquare_monoidal WithPotential.forget
  twisted := identitySquare_monoidal twist
  lift_includeVertex := identitySquareS_includeVertex _ _

def opposite : TwistComparison DGCat.opp WithPotential.opposite where
  base := 𝟙 _
  twisted := WithPotential.oppositeTw false
  compatible P := (WithPotential.oppositeTw_specialize (X := P)).trans (comp_id _).symm

def oppositeRealization : RealizationComparison _ _ opposite where
  lift := opComparisonLift
  monoidal := inferInstanceAs opComparisonLift.IsMonoidal
  twisted := inferInstanceAs (WithPotential.oppositeTw _).IsMonoidal
  base := {
    unit := by
      change (𝟙 _ ≫ ε (WithPotential.forget ⋙ DGCat.opp)) ≫ 𝟙 _ =
        ε (WithPotential.forget ⋙ DGCat.opp)
      rw [comp_id, id_comp]
    tensor P Q := by
      change (𝟙 _ ≫ μ (WithPotential.forget ⋙ DGCat.opp) P Q) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (WithPotential.forget ⋙ DGCat.opp) P Q
      rw [comp_id, id_tensorHom_id] }
  lift_includeVertex P := opComparisonLift_vertexMap P

variable (k : ℂˣ)

local instance : IsIso (WithPotential.sigmaTw k false) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun _ => inferInstance

def scale : TwistComparison (𝟭 DG.DGCat) (WithPotential.scale k) where
  base := 𝟙 _
  twisted := (asIso (WithPotential.sigmaTw k false)).inv ≫ (Functor.rightUnitor twist).inv
  compatible P := by
    change (((asIso (WithPotential.sigmaTw k false)).inv).app P ≫ 𝟙 _) ≫
      WithPotential.specialize.app P =
      WithPotential.specialize.app ((WithPotential.scale k).obj P) ≫ 𝟙 _
    erw [comp_id, comp_id, ← WithPotential.sigmaTw_specialize k,
      ← Category.assoc, (asIso (WithPotential.sigmaTw k false)).inv_hom_id_app, id_comp]

local instance : (asIso (WithPotential.sigmaTw k false)).hom.IsMonoidal := inferInstanceAs (WithPotential.sigmaTw k false).IsMonoidal

def scaleRealization : RealizationComparison _ _ (TwistComparison.scale k) where
  lift := (scaleIso k).hom
  monoidal := inferInstanceAs (scaleIso k).hom.IsMonoidal
  twisted := inferInstanceAs
    ((asIso (WithPotential.sigmaTw k false)).inv ≫ (Functor.rightUnitor twist).inv).IsMonoidal
  base := {
    unit := by
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 (𝟙_ DG.DGCat) = 𝟙 _ ≫ 𝟙 _
      rw [comp_id]
    tensor P Q := by
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 (P.cat ⊗ Q.cat) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      rw [comp_id, id_tensorHom_id, id_comp, id_comp] }
  lift_includeVertex P := by
    rw [← SimplicialDGCat.scale_vertexMap k P]
    change (_ ≫ (scaleIso k).inv.app P) ≫ _ = _
    rw [Category.assoc, (scaleIso k).inv_hom_id_app, comp_id]

end TwistComparison

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved SimplicialDGCat SimplicialTotal _root_.OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {G G' G'' : SplitDiagram J DG.DGCat}

abbrev vertexBase : SimplicialCurvedCat ⥤ DGCat := vertex WithPotential ⋙ WithPotential.forget

structure Resolution (G : SplitDiagram J DG.DGCat) where
  diagram : SplitDiagram J SimplicialCurvedCat
  vertexMap : G ⟶ SplitDiagram.postObj vertexBase diagram

namespace Resolution

def entry (X : Resolution G) (x : J) :
    G.obj x ⟶ WithPotential.forget.obj (realizePotential.obj (X.diagram.obj x)) :=
  X.vertexMap.app x ≫ WithPotential.forget.map (SimplicialDGCat.vertexMap.app _)

structure SegalResolution (X : Resolution G) : Prop where
  segal : G.Segal
  dk : ∀ x, DKEquivalence (X.entry x)

def pre (X : Resolution G) (f : G' ⟶ G) : Resolution G' :=
  ⟨X.diagram, f ≫ X.vertexMap⟩

lemma entry_pre (X : Resolution G) (f : G' ⟶ G) (x : J) :
    (X.pre f).entry x = f.app x ≫ X.entry x :=
  Category.assoc ..

lemma SegalResolution.pre {X : Resolution G} (h : X.SegalResolution)
    {f : G' ⟶ G} (s : G'.Segal) (w : WeakEq f) : (X.pre f).SegalResolution :=
  ⟨s, fun x => entry_pre X f x ▸ WeakEq.comp (w x) (h.dk x)⟩

universe w t
variable {K : Type t} [Category.{w} K] [HasProjections K] {R : K ⥤ J}

def pull (X : Resolution G) (s : PreservesCuts R) : Resolution (s.pullObj G) :=
  ⟨s.pullObj X.diagram, (s.pull _).map X.vertexMap⟩

lemma SegalResolution.pull {X : Resolution G} (h : X.SegalResolution) (s : PreservesCuts R) :
    (X.pull s).SegalResolution :=
  ⟨h.segal.pull s, fun _ => h.dk _⟩

structure Map (X : Resolution G) (Y : Resolution G') where
  base : G ⟶ G'
  diagramMap : X.diagram ⟶ Y.diagram
  square (x : J) :
    X.vertexMap.app x ≫ vertexBase.map (diagramMap.app x) =
      base.app x ≫ Y.vertexMap.app x

namespace Map
variable {X : Resolution G} {Y : Resolution G'} {Z : Resolution G''}

lemma ext {f g : Map X Y} (a : f.base = g.base)
    (b : f.diagramMap = g.diagramMap) : f = g := by
  cases f; cases g; congr

def id (X : Resolution G) : Map X X :=
  ⟨𝟙 _, 𝟙 _, fun x => by
    exact (congrArg (X.vertexMap.app x ≫ ·) (vertexBase.map_id _)).trans
      ((comp_id _).trans (id_comp _).symm)⟩

def comp (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨f.base ≫ g.base, f.diagramMap ≫ g.diagramMap, fun x => by
    change X.vertexMap.app x ≫ vertexBase.map (_ ≫ _) = (_ ≫ _) ≫ _
    erw [vertexBase.map_comp, ← Category.assoc, f.square, Category.assoc, g.square, Category.assoc]⟩

end Map
end Resolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved

open SimplicialDGCat SimplicialTotal _root_.OAI.CategoryTheory.DG.DGCat
attribute [local instance] relativeDK
open Functor.LaxMonoidal

abbrev IsoTransitions (P : SimplicialCurvedCat) : Prop :=
  ∀ {m n : SimplexOp} (f : m ⟶ n), IsIso (P.map f)

abbrev ZeroAtVertex (P : SimplicialCurvedCat) : Prop :=
  (P.obj root).P.IsZero

variable {P Q : SimplicialCurvedCat}

lemma realization_curvatureZero (h : ZeroAtVertex P) : (realizePotential.obj P).P.IsZero := by
  intro i
  have e := (vertexMap.app P).sends i
  erw [h, Algebra.BigradedComplex.CochainMap.map_zero] at e
  exact e.symm

lemma IsoTransitions.tensor (p : IsoTransitions P) (q : IsoTransitions Q) :
    IsoTransitions (P ⊗ Q) := by
  intro _ _ f
  have := p f; have := q f
  change IsIso (P.map f ⊗ₘ Q.map f)
  infer_instance

lemma includeVertex_const_isIso (A : WithPotential) :
    IsIso (vertexMap.app ((Functor.const SimplexOp).obj A)) := by
  let g := vertexMap.app ((Functor.const SimplexOp).obj A)
  have : IsIso (WithPotential.forget.map g) := SimplicialDGCat.entry_const_isIso A.cat
  exact isIso_of_reflects_iso g WithPotential.forget

lemma IsoTransitions.includeVertex_isIso (p : IsoTransitions P) :
    IsIso (vertexMap.app P) := by
  have : IsIso (vertexCone P) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun _ => p _
  have := includeVertex_const_isIso (P.obj root)
  suffices hh : IsIso ((vertex WithPotential).map (vertexCone P) ≫ vertexMap.app P) from
    IsIso.of_isIso_comp_left ((vertex WithPotential).map (vertexCone P)) (vertexMap.app P)
  rw [vertexMap.naturality]
  infer_instance

lemma IsoTransitions.μ_isIso (p : IsoTransitions P) (q : IsoTransitions Q) :
    IsIso (μ realizePotential P Q) := by
  have := p.includeVertex_isIso; have := q.includeVertex_isIso
  suffices hh : IsIso ((vertexMap.app P ⊗ₘ vertexMap.app Q) ≫ μ realizePotential P Q) from
    IsIso.of_isIso_comp_left (vertexMap.app P ⊗ₘ vertexMap.app Q) (μ realizePotential P Q)
  rw [← NatTrans.IsMonoidal.tensor]
  have := IsoTransitions.includeVertex_isIso (p.tensor q)
  infer_instance

section
open OAI.Algebra.BigradedComplex

private lemma preserves_zero {A B : DG.DGCat} {p : Potential A} {q : Potential B}
    (hp : p.IsZero) (hq : q.IsZero) (f : A ⟶ B) : PreservesPotential p q f := by
  intro i; rw [hp, hq, CochainMap.map_zero]

private def zeroPotential : WithPotential.MonoidalPotential (𝟭 DG.DGCat) where
  P := Potential.zero
  map f := preserves_zero (.none _) (.none _) f
  unit := preserves_zero (.none _) (.none _) _
  tensor _ _ := preserves_zero (.externalTensor (.none _) (.none _)) (.none _) _

local instance : zeroPotential.lift.Braided := zeroPotential.strong

def constantZero : DG.DGCat ⥤ SimplicialCurvedCat := zeroPotential.lift ⋙ Functor.const SimplexOp

instance : constantZero.Braided := by unfold constantZero; infer_instance

end

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace Resolution

def constant (G : SplitDiagram J DG.DGCat) : Resolution G where
  diagram := SplitDiagram.postObj constantZero G
  vertexMap := {
    app x := 𝟙 (G.obj x)
    natural _ := rfl
    unit _ := rfl
    split {x a b p q} d := by
      change G.split d = G.split d ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      rw [id_tensorHom_id, comp_id] }

variable {G G' : SplitDiagram J DG.DGCat}

lemma constant_zeroAtVertex (G : SplitDiagram J DG.DGCat) (x : J) :
    ZeroAtVertex ((constant G).diagram.obj x) :=
  Potential.IsZero.none _

lemma constant_isoTransitions (G : SplitDiagram J DG.DGCat) (x : J) :
    IsoTransitions ((constant G).diagram.obj x) :=
  fun _ => inferInstanceAs (IsIso (𝟙 (zeroPotential.lift.obj (G.obj x))))

lemma constant_segalResolution (g : G.Segal) : (constant G).SegalResolution := by
  refine ⟨g, fun x => ?_⟩
  have := IsoTransitions.includeVertex_isIso (constant_isoTransitions G x)
  exact WeakEq.iso (WithPotential.forget.map (SimplicialDGCat.vertexMap.app ((constant G).diagram.obj x)))

lemma from_isoTransitions_ext (p : IsoTransitions P) {f g : P ⟶ Q}
    (h : vertexBase.map f = vertexBase.map g) : f = g := by
  have k : f.app root = g.app root := WithPotential.Hom.ext h
  refine NatTrans.ext (funext fun i => ?_)
  have := p (path i)
  rw [← cancel_epi (P.map (path i)), f.naturality, g.naturality, k]

private def fromZero {A : DG.DGCat} (f : A ⟶ vertexBase.obj P) (p : ZeroAtVertex P) :
    constantZero.obj A ⟶ P :=
  let a : zeroPotential.lift.obj A ⟶ P.obj root := ⟨f, preserves_zero (.none _) p f⟩
  (Functor.const SimplexOp).map a ≫ vertexCone P

private lemma vertexBase_fromZero {A : DG.DGCat} (f : A ⟶ vertexBase.obj P) (p : ZeroAtVertex P) :
    vertexBase.map (fromZero f p) = f := by
  change f ≫ WithPotential.forget.map (P.map (path root)) = f
  erw [path_root, P.map_id, WithPotential.forget.map_id, comp_id]

lemma vertexBase_tensor {P' Q' : SimplicialCurvedCat} (f : P ⟶ P') (g : Q ⟶ Q') :
    vertexBase.map (f ⊗ₘ g) = vertexBase.map f ⊗ₘ vertexBase.map g :=
  rfl

attribute [local irreducible] fromZero
private def fromConstantDiagramMap {E : SplitDiagram J SimplicialCurvedCat}
    (u : G ⟶ SplitDiagram.postObj vertexBase E)
    (h : ∀ x, ZeroAtVertex (E.obj x)) :
    (constant G).diagram ⟶ E where
  app x := fromZero (u.app x) (h x)
  natural e := by
    apply from_isoTransitions_ext (constant_isoTransitions G _)
    conv_rhs => erw [vertexBase.map_comp, vertexBase_fromZero]
    erw [vertexBase.map_comp, vertexBase_fromZero]
    exact u.natural e
  unit e := by
    apply from_isoTransitions_ext (constant_isoTransitions G _)
    erw [vertexBase.map_comp, vertexBase_fromZero]
    exact u.unit e
  split d := by
    apply from_isoTransitions_ext (constant_isoTransitions G _)
    conv_rhs => erw [vertexBase.map_comp, vertexBase_tensor, vertexBase_fromZero, vertexBase_fromZero]
    erw [vertexBase.map_comp, vertexBase_fromZero]
    exact u.split d

def fromConstant (X : Resolution G') (u : G ⟶ G')
    (h : ∀ x, ZeroAtVertex (X.diagram.obj x)) :
    Map (constant G) X where
  base := u
  diagramMap := fromConstantDiagramMap (u ≫ X.vertexMap) h
  square x := vertexBase_fromZero ((u ≫ X.vertexMap).app x) (h x)

end Resolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved SimplicialDGCat SimplicialTotal

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {G G' G'' : SplitDiagram J DG.DGCat}

universe w t
variable {K : Type t} [Category.{w} K] [HasProjections K] {R : K ⥤ J}

section
universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    {S : K ⥤ J}

def pullMapOfActive (t : PreservesCuts R) (s : PreservesCuts S) {η : R ⟶ S}
    (h : ∀ x, Active (η.app x)) (G : SplitDiagram J C) :
    t.pullObj G ⟶ s.pullObj G where
  app x := G.map (h x)
  natural hf := (G.map_comp (t.active hf) (h _)).symm.trans (by
    convert G.map_comp (h _) (s.active hf) using 1
    congr 1
    exact η.naturality _
    rfl)
  unit _ := G.unit_natural _ _ _
  split c := G.natural (t.cuts c) (s.cuts c) (h _) (h _) (h _)
    (η.naturality _).symm (η.naturality _).symm

end

namespace Resolution

variable {V : DG.DGCat ⥤ DG.DGCat} {H : WithPotential ⥤ WithPotential}

def vertexComparison (r : TwistComparison V H) : post H ⋙ vertexBase ⟶ vertexBase ⋙ V where
  app P := r.base.app ((vertex WithPotential).obj P)
  naturality _ _ f := r.base.naturality ((vertex WithPotential).map f)

variable [V.Braided] [H.Braided]

structure MapOver (r : TwistComparison V H) (X : Resolution G) (Y : Resolution G') where
  base : G ⟶ SplitDiagram.postObj V G'
  diagramMap : X.diagram ⟶ SplitDiagram.postObj (post H) Y.diagram
  square (x : J) :
    X.vertexMap.app x ≫ vertexBase.map (diagramMap.app x) ≫ (vertexComparison r).app (Y.diagram.obj x) =
      base.app x ≫ V.map (Y.vertexMap.app x)

namespace MapOver

variable {r : TwistComparison V H}
  {X : Resolution G} {Y : Resolution G'} {Z : Resolution G''}

def pull (f : MapOver r X Y) (s : PreservesCuts R) :
    MapOver r (X.pull s) (Y.pull s) :=
  ⟨(s.pull _).map f.base, (s.pull _).map f.diagramMap,
    fun x => f.square (R.obj x)⟩

def pre {A B : SplitDiagram J DG.DGCat} (f : MapOver r X Y)
    {a : A ⟶ G} {b : B ⟶ G'} (u : A ⟶ SplitDiagram.postObj V B)
    (h : a ≫ f.base = u ≫ (SplitDiagram.post J V).map b) :
    MapOver r (X.pre a) (Y.pre b) :=
  ⟨u, f.diagramMap, fun x => by
    have sq : a.app x ≫ f.base.app x = u.app x ≫ V.map (b.app x) :=
      congrArg (·.app x) h
    change (a.app x ≫ X.vertexMap.app x) ≫ vertexBase.map (f.diagramMap.app x) ≫
      (vertexComparison r).app (Y.diagram.obj x) =
      u.app x ≫ V.map (b.app x ≫ Y.vertexMap.app x)
    erw [Category.assoc, f.square, ← Category.assoc, sq, Category.assoc, V.map_comp]⟩

omit [V.Braided] [H.Braided] in
lemma vertexComparison_nat {P Q : SimplicialCurvedCat} (r : TwistComparison V H) (g : P ⟶ Q) :
    vertexBase.map ((post H).map g) ≫ (vertexComparison r).app Q =
      (vertexComparison r).app P ≫ V.map (vertexBase.map g) :=
  (vertexComparison r).naturality g

def after (f : MapOver r X Y) (g : Map Y Z) :
    MapOver r X Z :=
  ⟨f.base ≫ (SplitDiagram.post _ V).map g.base,
   f.diagramMap ≫ (SplitDiagram.post _ (post H)).map g.diagramMap,
   fun x => by
    change X.vertexMap.app x ≫ vertexBase.map
        (f.diagramMap.app x ≫ (post H).map (g.diagramMap.app x)) ≫ (vertexComparison r).app (Z.diagram.obj x) =
      (f.base.app x ≫ V.map (g.base.app x)) ≫ V.map (Z.vertexMap.app x)
    erw [vertexBase.map_comp, Category.assoc, vertexComparison_nat, ← Category.assoc
        (vertexBase.map _),
      ← Category.assoc, f.square, Category.assoc, ← V.map_comp, g.square,
      V.map_comp, Category.assoc]⟩

end MapOver

universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Append an identity post at the output. -/
def mapOverId {F G : SplitDiagram J C} (f : F ⟶ G) :
    F ⟶ SplitDiagram.postObj (𝟭 C) G where
  app := f.app
  natural hf := f.natural hf
  unit e := ((congrArg (f.app _ ≫ ·) (comp_id _))).trans (f.unit e)
  split c := ((congrArg (f.app _ ≫ ·) (comp_id _))).trans (f.split c)

/-- Append an identity simplicial post at the output. -/
def mapOverIdSeries {F G : SplitDiagram J SimplicialCurvedCat} (f : F ⟶ G) :
    F ⟶ SplitDiagram.postObj (post (𝟭 WithPotential)) G where
  app := f.app
  natural hf := f.natural hf
  unit e := ((congrArg (f.app _ ≫ ·) (comp_id _))).trans (f.unit e)
  split c := ((congrArg (f.app _ ≫ ·) (comp_id _))).trans (f.split c)

def Map.mapOver {X : Resolution G} {Y : Resolution G'} (f : Map X Y) :
    MapOver TwistComparison.identity X Y :=
  ⟨mapOverId f.base, mapOverIdSeries f.diagramMap, fun x =>
   ((congrArg (X.vertexMap.app x ≫ ·) (comp_id _))).trans (f.square x)⟩

end Resolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open SimplicialDGCat SimplicialTotal

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

abbrev SimplicialDiagram (J : Type u) [Category.{v} J] [HasProjections J] :=
  SimplexOp ⥤ SplitDiagram J DG.DGCat

structure CurvatureData (X : SimplicialDiagram J) where
  κ (n : SimplexOp) (x : J) : Potential ((X.obj n).obj x)
  simplex {n m : SimplexOp} (f : n ⟶ m) (x : J) :
    PreservesPotential (κ n x) (κ m x) ((X.map f).app x)
  active (n : SimplexOp) {x y : J} {f : x ⟶ y} (h : Active f) :
    PreservesPotential (κ n x) (κ n y) ((X.obj n).map h)
  split (n : SimplexOp) {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    PreservesPotential (κ n x) ((κ n a).externalTensor (κ n b)) ((X.obj n).split c)
  unit (n : SimplexOp) {x : J} (e : IsEmpty (Slot x)) : (κ n x).IsZero

namespace CurvatureData
variable {X Y : SimplicialDiagram J} (p : CurvatureData X) (q : CurvatureData Y)

def fiber (x : J) : SimplicialCurvedCat where
  obj n := ⟨_, p.κ n x⟩
  map f := ⟨_, p.simplex f x⟩
  map_id n := WithPotential.Hom.ext (congrArg (·.app x) (X.map_id n))
  map_comp f g := WithPotential.Hom.ext (congrArg (·.app x) (X.map_comp f g))

lemma hom_ext {A B : SimplicialCurvedCat} {f g : A ⟶ B}
    (h : ∀ n, (f.app n).hom = (g.app n).hom) : f = g :=
  NatTrans.ext (funext fun n => WithPotential.Hom.ext (h n))

lemma sends_empty {A : DG.DGCat} {P : Potential A} (e : P.IsZero)
    (f : A ⟶ 𝟙_ DG.DGCat) : PreservesPotential P (.zero _) f := by
  intro i
  rw [e i, Algebra.BigradedComplex.CochainMap.map_zero]
  rfl

def diagram : SplitDiagram J SimplicialCurvedCat where
  obj := p.fiber
  map h := {
    app n := ⟨_, p.active n h⟩
    naturality _ _ f := WithPotential.Hom.ext ((X.map f).natural h).symm }
  map_id x := hom_ext (fun n => (X.obj n).map_id x)
  map_comp h g := hom_ext (fun n => (X.obj n).map_comp h g)
  unit e :=
    NatIso.ofComponents
      (fun n => WithPotential.iso ((X.obj n).unit e) (sends_empty (p.unit n e) _))
      (fun f => (WithPotential.Hom.ext (((X.map f).unit e).trans (comp_id _).symm)))
  unit_natural h e d := hom_ext (fun n => (X.obj n).unit_natural h e d)
  split c := {
    app n := ⟨_, p.split n c⟩
    naturality _ _ f := WithPotential.Hom.ext ((X.map f).split c) }
  natural c d h l r a b := hom_ext (fun n => (X.obj n).natural c d h l r a b)
  flip c := hom_ext (fun n => (X.obj n).flip c)
  cons c h e := hom_ext (fun n => (X.obj n).cons c h e)
  coassoc d e f g a b c := hom_ext (fun n => (X.obj n).coassoc d e f g a b c)

open Functor.OplaxMonoidal

lemma vertexBase_unit : η vertexBase = 𝟙 (𝟙_ DG.DGCat) := comp_id _

lemma vertexBase_split (A B : SimplicialCurvedCat) : δ vertexBase A B = 𝟙 _ := comp_id _

lemma vertexBase_unit_comp {e : J} (h : IsEmpty (Slot e)) :
    ((SplitDiagram.postObj vertexBase p.diagram).unit h).hom = ((X.obj root).unit h).hom := by
  have z := congrArg (((X.obj root).unit h).hom ≫ ·) vertexBase_unit
  exact z.trans (comp_id _)

lemma vertexBase_split_comp {x a b : J} {u : x ⟶ a} {v : x ⟶ b} (c : Cuts u v) :
    (SplitDiagram.postObj vertexBase p.diagram).split c = (X.obj root).split c := by
  have z := congrArg ((X.obj root).split c ≫ ·) (vertexBase_split (p.fiber a) (p.fiber b))
  exact z.trans (comp_id _)

def resolution {G : SplitDiagram J DG.DGCat} (f : G ⟶ X.obj root) : Resolution G where
  diagram := p.diagram
  vertexMap := {
    app := f.app
    natural h := f.natural h
    unit e := ((congrArg (_ ≫ ·) (p.vertexBase_unit_comp e))).trans (f.unit e)
    split c := ((congrArg (_ ≫ ·) (p.vertexBase_split_comp c))).trans (f.split c) }

def diagramMap (f : X ⟶ Y)
    (s : ∀ n x, PreservesPotential (p.κ n x) (q.κ n x) ((f.app n).app x)) :
    p.diagram ⟶ q.diagram where
  app x := {
    app n := ⟨_, s n x⟩
    naturality _ _ g := WithPotential.Hom.ext (congrArg (·.app x) (f.naturality g)) }
  natural h := hom_ext (fun n => (f.app n).natural h)
  unit e := hom_ext (fun n => (f.app n).unit e)
  split c := hom_ext (fun n => (f.app n).split c)

section

variable (k : ℂˣ)

lemma scale_unit {a : J} (e : IsEmpty (Slot a)) (n : SimplexOp) :
    (((SplitDiagram.postObj (post (WithPotential.scale k)) p.diagram).unit e).hom.app n).hom =
      ((X.obj n).unit e).hom :=
  comp_id ((X.obj n).unit e).hom

lemma scale_split {x a b : J} {u : x ⟶ a} {v : x ⟶ b} (c : Cuts u v) (n : SimplexOp) :
    (((SplitDiagram.postObj (post (WithPotential.scale k)) p.diagram).split c).app n).hom =
      (X.obj n).split c :=
  comp_id ((X.obj n).split c)

def scaleMap (f : X ⟶ Y)
    (s : ∀ n x, PreservesPotential (p.κ n x) ((q.κ n x).scale k) ((f.app n).app x)) :
    p.diagram ⟶ SplitDiagram.postObj (post (WithPotential.scale k)) q.diagram where
  app x := {
    app n := ⟨_, s n x⟩
    naturality _ _ g := WithPotential.Hom.ext (congrArg (·.app x) (f.naturality g)) }
  natural h := hom_ext (fun n => (f.app n).natural h)
  unit e := hom_ext (fun n =>
    (congrArg ((f.app n).app _ ≫ ·) (q.scale_unit k e n)).trans ((f.app n).unit e))
  split c := hom_ext (fun n =>
    (congrArg ((f.app n).app _ ≫ ·) (q.scale_split k c n)).trans ((f.app n).split c))

end

section
open _root_.OAI.CategoryTheory.DG.DGCat

lemma opposite_η : (η WithPotential.opposite).hom = η opp :=
  (congrArg (· ≫ η opp) (opp.map_id _)).trans (id_comp _)

lemma opposite_δ (A B : WithPotential) : (δ WithPotential.opposite A B).hom = δ opp A.cat B.cat :=
  (congrArg (· ≫ δ opp A.cat B.cat) (opp.map_id _)).trans (id_comp _)

lemma opposite_unit {a : J} (e : IsEmpty (Slot a)) (n : SimplexOp) :
    (((SplitDiagram.postObj (post WithPotential.opposite) p.diagram).unit e).hom.app n).hom =
      ((SplitDiagram.postObj opp (X.obj n)).unit e).hom :=
  congrArg (opp.map ((X.obj n).unit e).hom ≫ ·) opposite_η

lemma opposite_split {x a b : J} {u : x ⟶ a} {v : x ⟶ b} (c : Cuts u v) (n : SimplexOp) :
    (((SplitDiagram.postObj (post WithPotential.opposite) p.diagram).split c).app n).hom =
      (SplitDiagram.postObj opp (X.obj n)).split c :=
  congrArg (opp.map ((X.obj n).split c) ≫ ·)
    (opposite_δ ((p.fiber a).obj n) ((p.fiber b).obj n))

def oppositeMap (f : X ⟶ Y ⋙ SplitDiagram.post _ opp)
    (s : ∀ n x, PreservesPotential (p.κ n x) (q.κ n x).opposite ((f.app n).app x)) :
    p.diagram ⟶ SplitDiagram.postObj (post WithPotential.opposite) q.diagram where
  app x := {
    app n := ⟨_, s n x⟩
    naturality _ _ g := WithPotential.Hom.ext (congrArg (·.app x) (f.naturality g)) }
  natural h := CurvatureData.hom_ext (fun n => (f.app n).natural h)
  unit e := CurvatureData.hom_ext (fun n =>
    (congrArg ((f.app n).app _ ≫ ·) (q.opposite_unit e n)).trans ((f.app n).unit e))
  split c := CurvatureData.hom_ext (fun n =>
    (congrArg ((f.app n).app _ ≫ ·) (q.opposite_split c n)).trans ((f.app n).split c))

end

variable {R : J ⥤ J} (s : PreservesCuts R)

def pull : CurvatureData (X ⋙ s.pull _) where
  κ n x := p.κ n (R.obj x)
  simplex f _ := p.simplex f _
  active n {_ _ _} h := p.active n (s.active h)
  split n {_ _ _ _ _} c := p.split n (s.cuts c)
  unit n {_} e := p.unit n (s.blank _ e)

end CurvatureData

end

end OAI.CategoryTheory.DG.SimplicialCurvature
