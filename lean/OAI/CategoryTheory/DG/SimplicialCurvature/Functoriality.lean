import OAI.CategoryTheory.DG.CoherentSections.SplitComparison
import OAI.CategoryTheory.DG.SimplicialCurvature.SegalResolution

/-!
Component maps respecting the split isomorphisms determine maps of section systems. The induced maps
on twisted systems preserve identities and composition.
-/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open BarGluing CoherentSections
open Functor.LaxMonoidal (μ ε)

universe w w' v v' v'' u u' u''

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {L : Type u''} [Category.{v''} L] [HasProjections L]
  {r s : Bool}
  {T : J ⥤ K} {S : K ⥤ L}

section

variable {G : SplitDiagram J DG.DGCat} {H : SplitDiagram K DG.DGCat} {I : SplitDiagram L DG.DGCat}
  {g : SegalCondition G} {h : SegalCondition H} {i : SegalCondition I}

lemma orientIso_iff {A : DG.DGCat} (u : BundledGrassmannHom ((variance r).obj A)) (b : Invertible u)
    (v : BundledGrassmannHom A) :
    v = CoherentSections.orientIso r u ↔ if r then InversePair (orientArrow r u) v else v =
      orientArrow r u := by
  cases r
  · rfl
  change v = _ ↔ InversePair _ v
  have p : InversePair (orientArrow true u) (CoherentSections.orientIso true u) :=
    InversePair.orientArrow true (Invertible.partner b)
  exact ⟨fun h => h.symm ▸ p, fun h => InversePair.unique h p⟩

lemma preservesSplitting_iff (c : SystemMap r T (sections g) (sections h)) :
    PreservesSplitting c ↔ ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
      (d : Cuts p q) (e : (sections g).LiftedObject x),
      (sectionSplit h (c.preservesSlots.cuts d)).splitIso (c.castLiftedObject e) =
        CoherentSections.orientIso r (((sectionSplit g d).splitIso e).map
            (tensorComponent c a b)) :=
  ⟨fun n {_ _ _ _ _} d e => (orientIso_iff _ (((sectionSplit g d).invertible e).pushforward _)
        _).mpr (n d e),
   fun k {_ _ _ _ _} d e => (orientIso_iff _ (((sectionSplit g d).invertible e).pushforward _) _).mp (k d e)⟩

lemma tensorComponent_comp (c : SystemMap r T (sections g) (sections h))
    (d : SystemMap s S (sections h) (sections i)) (a b : J) :
    tensorComponent (c.comp d) a b = compVariance r s (tensorComponent c a b)
      (tensorComponent d (T.obj a) (T.obj b)) :=
  (compVariance_laxTensor (c.app a) (d.app _) (c.app b) (d.app _)).symm

lemma PreservesSplitting.comp {c : SystemMap r T (sections g) (sections h)}
    {d : SystemMap s S (sections h) (sections i)} (nc : PreservesSplitting c)
      (nd : PreservesSplitting d) : PreservesSplitting (c.comp d) := by
  rw [preservesSplitting_iff] at *
  intro x a b p q k e
  rw [tensorComponent_comp, orientIso_compVariance _ _ _ _ ((sectionSplit g k).invertible e), ← nc]
  exact nd _ _

lemma section_ext_root {x : J}
    (p : PreservesSlots T) {e e' : (sections h).LiftedObject (T.obj x)}
    (av : ∀ {y : J} (f : x ⟶ y), (sections h).objectVal ((sections h).push e (T.map f)) =
      (sections h).objectVal ((sections h).push e' (T.map f)))
    (ap : ∀ {y a b : J} {l : y ⟶ a} {k : y ⟶ b} (f : x ⟶ y) (d : Cuts l k),
      (sectionSplit h (p.cuts d)).splitIso ((sections h).push e (T.map f)) =
      (sectionSplit h (p.cuts d)).splitIso ((sections h).push e' (T.map f))) :
    e = e' := by
  apply (Section.restrict_bijective p).injective
  apply Section.ext
  · funext y f
    have v : (Section.push e (T.map f)).head = (Section.push e' (T.map f)).head := av f
    rw [Section.head_push, Section.head_push] at v
    exact v
  · funext y a b l k f d
    have v : Section.splitIso e (T.map f ≫ 𝟙 _) (p.cuts d) =
        Section.splitIso e' (T.map f ≫ 𝟙 _) (p.cuts d) := ap f d
    rw [comp_id] at v
    exact v

lemma PreservesSplitting.ext {c d : SystemMap r T (sections g) (sections h)}
    (nc : PreservesSplitting c) (nd : PreservesSplitting d) (a : ∀ x, c.app x = d.app x) :
    c = d := by
  rw [preservesSplitting_iff] at *
  refine SystemMap.ext a fun e => section_ext_root c.preservesSlots ?_ ?_
  · intro y f
    rw [← c.cast_push, ← d.cast_push, c.cast_objectVal, d.cast_objectVal, a]
  · intro y b z l k f p
    rw [← c.cast_push, ← d.cast_push, nc p, nd p, tensorComponent, tensorComponent, a, a]

lemma PreservesSplitting.hExt {T' : J ⥤ K} {c : SystemMap r T (sections g) (sections h)}
    {d : SystemMap r T' (sections g) (sections h)}
    (nc : PreservesSplitting c) (nd : PreservesSplitting d) (p : T = T')
    (a : ∀ x, c.app x ≍ d.app x) :
    c ≍ d := by
  subst T'
  exact heq_of_eq (nc.ext nd (fun x => eq_of_heq (a x)))

end

universe vc vd uc ud
variable {C : Type uc} [Category.{vc} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type ud} [Category.{vd} D] [MonoidalCategory D] [SymmetricCategory D]
  {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]
  {Ψ : D ⥤ DG.DGCat} [Ψ.LaxBraided]

section

variable {F : SplitDiagram J C} {G : SplitDiagram K D} {f : TensorSegal F Φ} {g : TensorSegal G Ψ}

def replaceComponents (c : SplitSystemMap r T f g)
    (app : ∀ x, f.sectionSystem.dgFiber x ⟶ (variance r).obj (g.sectionSystem.dgFiber (T.obj x)))
    (h : ∀ x, c.app x = app x) :
    SplitSystemMap r T f g :=
  { c with
    app
    natural := by simpa only [← funext h] using @c.natural
    cast_objectVal := by simpa only [← funext h] using @c.cast_objectVal
    cast_arrowVal := by simpa only [← funext h] using @c.cast_arrowVal
    split := by simpa only [← funext h] using @c.split
    tensor := by simpa only [← funext h] using @c.tensor }

lemma sectionSplit_splitMap (c : SplitSystemMap r T f g)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    (e : f.sectionSystem.LiftedObject x) :
    (initialSectionSplit g (c.preservesSlots.cuts d)).splitIso (c.castLiftedObject e) =
      CoherentSections.orientIso r (((initialSectionSplit f d).splitIso e).map (c.pair a b)) := by
  have k := c.splitIso e (𝟙 x) d
  rw [T.map_id] at k
  exact k

end

section

variable {G : SplitDiagram J DG.DGCat} {g : SegalCondition G}

lemma sections_splitMap_ext {H : SplitDiagram K D} {h : TensorSegal H Ψ}
    {c d : SplitSystemMap r T (sections_tensorSegal g) h} (k : ∀ x, c.app x = d.app x) :
    c = d := by
  apply SplitSystemMap.ext k
  intro a b
  apply (cancel_epi (μ (𝟭 DG.DGCat) (G.obj a) (G.obj b))).mp
  rw [c.tensor, d.tensor, k, k]

variable {H : SplitDiagram K DG.DGCat} {h : SegalCondition H}

lemma tensorComponent_splitMap (c : SplitSystemMap r T (sections_tensorSegal g)
      (sections_tensorSegal h)) (a b : J) :
    c.pair a b = tensorComponent (g := g) (g' := h) c.toSystemMap a b := by
  have k := c.tensor a b
  erw [Functor.LaxMonoidal.id_μ, id_comp, Functor.LaxMonoidal.id_μ,
    (variance r).map_id, comp_id] at k
  exact k

lemma preservesSplitting_splitMap (c : SplitSystemMap r T (sections_tensorSegal g)
      (sections_tensorSegal h)) :
    PreservesSplitting (g := g) (g' := h) c.toSystemMap := by
  apply (preservesSplitting_iff _).mpr
  intro x a b p q d e
  rw [← tensorComponent_splitMap c]
  exact sectionSplit_splitMap c d e

lemma preservesSplitting_refl (g : SegalCondition G) :
    PreservesSplitting (SystemMap.refl (sections g)) :=
  preservesSplitting_splitMap (SplitSystemMap.refl (sections_tensorSegal g))

variable (g h)
  (p : PreservesSlots T) (u : G ⟶ SplitDiagram.postObj (variance r) (p.pullObj H))

def splitSectionMap : SplitSystemMap r T (sections_tensorSegal g) (sections_tensorSegal h) :=
  replaceComponents
    (inducedMap p u
      ((Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv)
      (sections_tensorSegal g) (sections_tensorSegal h))
    u.app
    (fun x => by
      rewrite [inducedMap_app]
      exact (comp_id (u.app x)))

def sectionMap : SystemMap r T (sections g) (sections h) :=
  (splitSectionMap g h p u).toSystemMap

lemma preservesSplitting_sectionMap : PreservesSplitting (sectionMap g h p u) :=
  preservesSplitting_splitMap _

def sectionMapOf (f : G ⟶ p.pullObj H) : SystemMap false T (sections g) (sections h) :=
  sectionMap g h p (Resolution.mapOverId f)

lemma preservesSplitting_sectionMapOf (f : G ⟶ p.pullObj H) :
    PreservesSplitting (sectionMapOf g h p f) :=
  preservesSplitting_sectionMap (r := false) g h p _

end

section

variable {Ω : C ⥤ DG.DGCat} [Ω.LaxBraided] (α : Φ ⟶ Ω) [α.IsMonoidal]
  {F : SplitDiagram J C} (f : TensorSegal F Φ) (g : TensorSegal F Ω)

def identityComparison : MonoidalComparison Φ Ω (𝟭 C) false :=
  ⟨(Functor.leftUnitor Φ).hom ≫ α ≫ (Functor.rightUnitor Ω).inv,
   inferInstanceAs
     ((Functor.leftUnitor Φ).hom ≫ α ≫ (Functor.rightUnitor Ω).inv).IsMonoidal⟩

lemma identityComparison_map (X : C) :
    (identityComparison α).map (U := X) (𝟙 X) = α.app X := by
  change Φ.map (𝟙 X) ≫ 𝟙 _ ≫ α.app X ≫ 𝟙 _ = α.app X
  rw [Φ.map_id, id_comp, id_comp, comp_id]

def inducedComparison :
    SplitSystemMap false (𝟭 J) f g :=
  replaceComponents ((LaxMap.ofHom (Resolution.mapOverId (𝟙 F))).splitSystemMap
      (identityComparison α) f g)
    (fun x => α.app (F.obj x))
    (fun _ => identityComparison_map α _)

lemma inducedComparison_pair (a b : J) :
    (inducedComparison α f g).pair a b = α.app (F.obj a ⊗ F.obj b) := by
  change (identityComparison α).map (U := F.obj a ⊗ F.obj b) ((𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _) = _
  erw [id_tensorHom_id, id_comp, identityComparison_map]

end

namespace Resolution.SegalResolution
open SimplicialDGCat SimplicialTotal

variable {G : SplitDiagram J DG.DGCat} {X : Resolution G} (k : X.SegalResolution)

def vertexComparison : MonoidalComparison (𝟭 DG.DGCat) realizedBase vertexBase false :=
  ⟨(Functor.rightUnitor vertexBase).hom ≫ vertexInclusion ≫ (Functor.rightUnitor realizedBase).inv,
   inferInstanceAs ((Functor.rightUnitor vertexBase).hom ≫ vertexInclusion ≫
     (Functor.rightUnitor realizedBase).inv).IsMonoidal⟩

lemma vertexComparison_map {A : DG.DGCat} {P : SimplicialCurvedCat} (a : A ⟶ vertexBase.obj P) :
    SegalResolution.vertexComparison.map a = a ≫ vertexInclusion.app P := by
  change a ≫ 𝟙 _ ≫ vertexInclusion.app P ≫ 𝟙 _ = _
  rw [id_comp, comp_id]

def lift : SplitSystemMap false (𝟭 J) (sections_tensorSegal k.segal) k.tensorSegal_realizedBase :=
  replaceComponents ((LaxMap.ofHom X.vertexMap).splitSystemMap SegalResolution.vertexComparison _ _)
    X.entry
    (fun x => vertexComparison_map (P := X.diagram.obj x) (X.vertexMap.app x))

def reduction : SplitSystemMap false (𝟭 J) k.tensorSegal_realizedTwist k.tensorSegal_realizedBase :=
  inducedComparison reduceTwist _ _

lemma reduction_pair (a b : J) :
    k.reduction.pair a b = reduceTwist.app (X.diagram.obj a ⊗ X.diagram.obj b) :=
  inducedComparison_pair reduceTwist k.tensorSegal_realizedTwist k.tensorSegal_realizedBase _ _

def systemLift : k.SystemLift where
  reductionOn := SystemMapOn.pack k.reduction.toSystemMap
  liftOn := SystemMapOn.pack k.lift.toSystemMap
  sectionSplit d e := by
    have h := sectionSplit_splitMap k.reduction d e
    rw [reduction_pair] at h
    exact h

def twistedSystem : TwistedSystem (sections k.segal) :=
  k.systemLift.twistedSystem

lemma compatible : k.twistedSystem.Compatible := k.systemLift.compatible

def split {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    (d : Cuts p q) (pa : IsoTransitions (X.diagram.obj a)) (pb : IsoTransitions (X.diagram.obj b)) :

    k.twistedSystem.Split p q :=
  k.systemLift.split d pa pb

lemma curvatureZero {x : J} (h : ZeroAtVertex (X.diagram.obj x)) :
    (k.twistedSystem.curvedFiber x).P.IsZero :=
  realization_curvatureZero h

lemma dk_activeMap {x y : J} {f : x ⟶ y} (h : Active f) (w : DGCat.DKEquivalence (G.map h)) :
    DGCat.DKEquivalence (k.twistedSystem.activeMap h).hom :=
  k.active_weakEq h w

end Resolution.SegalResolution

/-! ## Two rim square lemmas -/

universe ve vf ue uf

variable {E : Type ue} [Category.{ve} E] [MonoidalCategory E] [SymmetricCategory E]
  {F : Type uf} [Category.{vf} F] [MonoidalCategory F] [SymmetricCategory F]
  {Φ' : E ⥤ DG.DGCat} [Φ'.LaxBraided]
  {Ψ' : F ⥤ DG.DGCat} [Ψ'.LaxBraided]
  {A : SplitDiagram J C} {B : SplitDiagram J D} {A' : SplitDiagram K E} {B' : SplitDiagram K F}
  {a : TensorSegal A Φ} {b : TensorSegal B Ψ} {a' : TensorSegal A' Φ'} {b' : TensorSegal B' Ψ'}

/-- If component and pair squares commute, so does the cable square. -/
lemma lifted_square
    (u : SplitSystemMap false (𝟭 J) a b) (v : SplitSystemMap false (𝟭 K) a' b')
    (f : SplitSystemMap r T a a') (g : SplitSystemMap r T b b')
    (app : ∀ x, CoherentSections.RespectsMap (f.app x) (g.app x) (u.app x) (v.app (T.obj x)))
    (pair : ∀ x y, CoherentSections.RespectsMap (f.pair x y) (g.pair x y)
      (u.pair x y) (v.pair (T.obj x) (T.obj y))) :
    u.toSystemMap.comp g.toSystemMap ≍ f.toSystemMap.comp v.toSystemMap := by
  cases r
  · have e : u.comp g = f.comp v :=
      SplitSystemMap.ext (fun x => app x) (fun x y => pair x y)
    exact heq_of_eq (congrArg SplitSystemMap.toSystemMap e)
  · have e : u.comp g = f.comp v :=
      SplitSystemMap.ext (fun x => app x) (fun x y => pair x y)
    exact heq_of_eq (congrArg SplitSystemMap.toSystemMap e)

lemma sectionMap_square
    {G : SplitDiagram J DG.DGCat} (s : SegalCondition G)
    (u : SplitSystemMap false (𝟭 J) (sections_tensorSegal s) b) (v : SplitSystemMap false
        (𝟭 K) a' b')
    (f : SplitSystemMap r T (sections_tensorSegal s) a') (g : SplitSystemMap r T b b')
    (app : ∀ x, CoherentSections.RespectsMap (f.app x) (g.app x) (u.app x) (v.app (T.obj x))) :
    u.toSystemMap.comp g.toSystemMap ≍ f.toSystemMap.comp v.toSystemMap := by
  cases r
  · have e : u.comp g = f.comp v :=
      sections_splitMap_ext (g := s) (fun x => app x)
    exact heq_of_eq (congrArg SplitSystemMap.toSystemMap e)
  · have e : u.comp g = f.comp v :=
      sections_splitMap_ext (g := s) (fun x => app x)
    exact heq_of_eq (congrArg SplitSystemMap.toSystemMap e)

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open SimplicialTotal CoherentSections
open SimplicialDGCat
open Functor.LaxMonoidal (μ ε)

universe v v' u u'

section

/-! Whiskering a square with a square. -/

open Functor
universe v'' u''
variable {X : Type u} [Category.{v} X]
  {Y : Type u'} [Category.{v'} Y]
  {Z : Type u''} [Category.{v''} Z]
  {F : X ⥤ Y} {G : Y ⥤ Z}
  {U : X ⥤ X} {V : Y ⥤ Y} {W : Z ⥤ Z}
  (a : U ⋙ F ⟶ F ⋙ V) (b : V ⋙ G ⟶ G ⋙ W)

def compSquare : U ⋙ F ⋙ G ⟶ (F ⋙ G) ⋙ W :=
  (Functor.associator ..).inv ≫ whiskerRight a G ≫
    (Functor.associator ..).hom ≫ whiskerLeft F b ≫ (Functor.associator ..).inv

lemma compSquare_app (x : X) :
    (compSquare a b).app x = G.map (a.app x) ≫ b.app (F.obj x) := by
  change 𝟙 _ ≫ G.map (a.app x) ≫ 𝟙 _ ≫ b.app (F.obj x) ≫ 𝟙 _ = _
  rw [id_comp, id_comp, comp_id]

variable [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory Z]
  [F.LaxMonoidal] [G.LaxMonoidal] [U.LaxMonoidal] [V.LaxMonoidal] [W.LaxMonoidal]
  [a.IsMonoidal] [b.IsMonoidal]

instance : (compSquare a b).IsMonoidal := by
  unfold compSquare; infer_instance

end

namespace TwistComparison

variable {V : DG.DGCat ⥤ DG.DGCat} {H : WithPotential ⥤ WithPotential} (R : TwistComparison V H)
  {P Q : WithPotential}

def baseMap (u : P ⟶ H.obj Q) :
    P.cat ⟶ V.obj Q.cat :=
  u.hom ≫ R.base.app Q

def twistMap (u : P ⟶ H.obj Q) :
    twist.obj P ⟶ V.obj (twist.obj Q) :=
  twist.map u ≫ R.twisted.app Q

lemma reduction_square (u : P ⟶ H.obj Q) :
    WithPotential.specialize.app P ≫ R.baseMap u = R.twistMap u ≫
      V.map (WithPotential.specialize.app Q) := by
  change WithPotential.specialize.app P ≫ WithPotential.forget.map u ≫ R.base.app Q =
    (twist.map u ≫ R.twisted.app Q) ≫ V.map (WithPotential.specialize.app Q)
  rw [Category.assoc, R.compatible, ← Category.assoc, ← WithPotential.specialize.naturality,
      Category.assoc]

end TwistComparison

section

variable {V : DG.DGCat ⥤ DG.DGCat} {H : WithPotential ⥤ WithPotential} {R : TwistComparison V H}
  [V.Braided] [H.Braided]

namespace RealizationComparison

variable (ρ : RealizationComparison V H R) {P Q : SimplicialCurvedCat}

def realizedMap (u : P ⟶ (post H).obj Q) :
    SimplicialDGCat.realizePotential.obj P ⟶ H.obj (SimplicialDGCat.realizePotential.obj Q) :=
  SimplicialDGCat.realizePotential.map u ≫ ρ.lift.app Q

abbrev baseMap (u : P ⟶ (post H).obj Q) :
    realizedBase.obj P ⟶ V.obj (realizedBase.obj Q) :=
  R.baseMap (ρ.realizedMap u)

abbrev twistMap (u : P ⟶ (post H).obj Q) :
    realizedTwist.obj P ⟶ V.obj (realizedTwist.obj Q) :=
  R.twistMap (ρ.realizedMap u)

lemma reduction_square (u : P ⟶ (post H).obj Q) :
    reduceTwist.app P ≫ ρ.baseMap u = ρ.twistMap u ≫ V.map (reduceTwist.app Q) :=
  R.reduction_square (ρ.realizedMap u)

lemma includeVertex_realizedMap (u : P ⟶ (post H).obj Q) :
    vertexMap.app P ≫ ρ.realizedMap u =
      (vertex WithPotential).map u ≫ H.map (vertexMap.app Q) := by
  rw [realizedMap, ← Category.assoc, ← vertexMap.naturality, Category.assoc, ρ.lift_includeVertex]

lemma includeVertex_baseMap (u : P ⟶ (post H).obj Q) :
    vertexInclusion.app P ≫ ρ.baseMap u =
      (vertexBase.map u ≫ (Resolution.vertexComparison R).app Q) ≫
        V.map (vertexInclusion.app Q) := by
  change WithPotential.forget.map (vertexMap.app P) ≫
      WithPotential.forget.map (ρ.realizedMap u) ≫ R.base.app (SimplicialDGCat.realizePotential.obj Q) =
    (WithPotential.forget.map ((vertex WithPotential).map u) ≫ R.base.app ((vertex WithPotential).obj Q)) ≫
      V.map (WithPotential.forget.map (vertexMap.app Q))
  erw [← Category.assoc, ← WithPotential.forget.map_comp, ρ.includeVertex_realizedMap,
    WithPotential.forget.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact R.base.naturality (vertexMap.app Q)

lemma entry_baseMap {A B : DG.DGCat} (i : A ⟶ vertexBase.obj P) (j : B ⟶ vertexBase.obj Q)
    (u : P ⟶ (post H).obj Q) (v : A ⟶ V.obj B)
    (sq : i ≫ vertexBase.map u ≫ (Resolution.vertexComparison R).app Q = v ≫ V.map j) :
    (i ≫ vertexInclusion.app P) ≫ ρ.baseMap u = v ≫ V.map (j ≫ vertexInclusion.app Q) := by
  rw [Category.assoc, ρ.includeVertex_baseMap, ← Category.assoc, sq, Category.assoc, V.map_comp]

def baseMapCmp : post H ⋙ realizedBase ⟶ realizedBase ⋙ V :=
  compSquare ρ.lift R.base

instance : ρ.baseMapCmp.IsMonoidal := by
  have := ρ.base
  unfold baseMapCmp realizedBase
  infer_instance

lemma baseMapCmp_eq (u : P ⟶ (post H).obj Q) :
    realizedBase.map u ≫ ρ.baseMapCmp.app Q = ρ.baseMap u := by
  change WithPotential.forget.map (SimplicialDGCat.realizePotential.map u) ≫
    (compSquare ρ.lift R.base).app Q =
    WithPotential.forget.map (ρ.realizedMap u) ≫ R.base.app (SimplicialDGCat.realizePotential.obj Q)
  erw [compSquare_app, realizedMap, WithPotential.forget.map_comp, Category.assoc]

def twistMapCmp : post H ⋙ realizedTwist ⟶ realizedTwist ⋙ V :=
  compSquare ρ.lift R.twisted

instance : ρ.twistMapCmp.IsMonoidal := by
  have := ρ.twisted
  unfold twistMapCmp realizedTwist
  infer_instance

lemma twistMapCmp_eq (u : P ⟶ (post H).obj Q) :
    realizedTwist.map u ≫ ρ.twistMapCmp.app Q = ρ.twistMap u := by
  change twist.map (SimplicialDGCat.realizePotential.map u) ≫ (compSquare ρ.lift R.twisted).app Q =
    twist.map (ρ.realizedMap u) ≫ R.twisted.app (SimplicialDGCat.realizePotential.obj Q)
  erw [compSquare_app, realizedMap, twist.map_comp, Category.assoc]

end RealizationComparison
end

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {T : J ⥤ K}

namespace Resolution

section

variable {G : SplitDiagram J DG.DGCat} {X : Resolution G}
  {G' : SplitDiagram K DG.DGCat} {Y : Resolution G'}

namespace MapOver

variable {r : Bool} {H : WithPotential ⥤ WithPotential} [H.Braided]
  {R : TwistComparison (variance r) H}
  (p : PreservesSlots T) (f : MapOver R X (Y.pull p.toPreservesCuts))
  (ρ : RealizationComparison (variance r) H R)
  (k : X.SegalResolution) (l : Y.SegalResolution)

abbrev component (x : J) :
    X.diagram.obj x ⟶ (post H).obj (Y.diagram.obj (T.obj x)) :=
  f.diagramMap.app x

abbrev tensorMap (x y : J) :
    X.diagram.obj x ⊗ X.diagram.obj y ⟶ (post H).obj
      (Y.diagram.obj (T.obj x) ⊗ Y.diagram.obj (T.obj y)) :=
  laxTensor (f.component p x) (f.component p y)

def realization (x : J) :
    k.twistedSystem.curvedFiber x ⟶ H.obj (l.twistedSystem.curvedFiber (T.obj x)) :=
  ρ.realizedMap (f.component p x)

def splitSectionMap :
    SplitSystemMap r T (sections_tensorSegal k.segal) (sections_tensorSegal l.segal) :=
  SimplicialCurvature.splitSectionMap k.segal l.segal p f.base

def baseMap : SplitSystemMap r T k.tensorSegal_realizedBase l.tensorSegal_realizedBase :=
  replaceComponents (inducedMap p f.diagramMap ρ.baseMapCmp k.tensorSegal_realizedBase
      l.tensorSegal_realizedBase)
    (fun x => ρ.baseMap (f.component p x))
    (fun x => ρ.baseMapCmp_eq (f.component p x))

lemma baseMap_tensor (x y : J) :
    (f.baseMap p ρ k l).pair x y = ρ.baseMap (f.tensorMap p x y) :=
  ρ.baseMapCmp_eq (f.tensorMap p x y)

def twistMap : SplitSystemMap r T k.tensorSegal_realizedTwist l.tensorSegal_realizedTwist :=
  replaceComponents (inducedMap p f.diagramMap ρ.twistMapCmp k.tensorSegal_realizedTwist
      l.tensorSegal_realizedTwist)
    (fun x => ρ.twistMap (f.component p x))
    (fun x => ρ.twistMapCmp_eq (f.component p x))

lemma twistMap_tensor (x y : J) :
    (f.twistMap p ρ k l).pair x y = ρ.twistMap (f.tensorMap p x y) :=
  ρ.twistMapCmp_eq (f.tensorMap p x y)

lemma reduction_square :
    k.reduction.toSystemMap.comp (f.baseMap p ρ k l).toSystemMap ≍
    (f.twistMap p ρ k l).toSystemMap.comp l.reduction.toSystemMap :=
  lifted_square _ _ _ _
    (fun x => ρ.reduction_square (f.component p x))
    (fun x y => by
      rewrite [k.reduction_pair, l.reduction_pair, twistMap_tensor, baseMap_tensor]
      exact ρ.reduction_square (f.tensorMap p x y))

lemma lift_square :
    k.lift.toSystemMap.comp (f.baseMap p ρ k l).toSystemMap ≍
    (f.splitSectionMap p k l).toSystemMap.comp l.lift.toSystemMap :=
  sectionMap_square k.segal _ _ _ _
    (fun x => ρ.entry_baseMap (X.vertexMap.app x) (Y.vertexMap.app (T.obj x))
      (f.component p x) (f.base.app x) (f.square x))

def systemMap : TwistedSystem.Map r T R k.twistedSystem l.twistedSystem where
  sourceMap := (f.splitSectionMap p k l).toSystemMap
  app := f.realization p ρ k l
  baseOn := SystemMapOn.pack (f.baseMap p ρ k l).toSystemMap
  twistOn := SystemMapOn.pack (f.twistMap p ρ k l).toSystemMap
  lift_square := f.lift_square p ρ k l
  reduction_square := f.reduction_square p ρ k l

lemma preservesSplitting : PreservesSplitting (f.systemMap p ρ k l).sourceMap :=
  preservesSplitting_splitMap (g := k.segal) (h := l.segal) (f.splitSectionMap p k l)

end MapOver

namespace Map

variable (p : PreservesSlots T) (f : Map X (Y.pull p.toPreservesCuts))
  (k : X.SegalResolution) (l : Y.SegalResolution)

def across : TwistedSystem.Map false T TwistComparison.identity k.twistedSystem l.twistedSystem :=
  MapOver.systemMap (r := false) p f.mapOver TwistComparison.identityRealization k l

end Map

end

section

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]
  {F G H : SplitDiagram J C} {f : TensorSegal F Φ} {g : TensorSegal G Φ} {h : TensorSegal H Φ}

structure Induced (c : SplitSystemMap false (𝟭 J) f g) (u : F ⟶ G) : Prop where
  app (x : J) : c.app x = Φ.map (u.app x)
  pair (x y : J) : c.pair x y = Φ.map (u.app x ⊗ₘ u.app y)

lemma Induced.ext {u : F ⟶ G} {c d : SplitSystemMap false (𝟭 J) f g}
    (a : Induced c u) (b : Induced d u) :
    c.toSystemMap = d.toSystemMap :=
  congrArg SplitSystemMap.toSystemMap (SplitSystemMap.ext
    (fun x => (a.app x).trans (b.app x).symm)
    (fun x y => (a.pair x y).trans (b.pair x y).symm))

lemma induced_id (f : TensorSegal F Φ) :
    Induced (SplitSystemMap.refl f) (𝟙 F) where
  app _ := (Φ.map_id _).symm
  pair x y :=
    ((congrArg Φ.map (id_tensorHom_id (F.obj x) (F.obj y))).trans (Φ.map_id _)).symm

lemma Induced.comp {u : F ⟶ G} {v : G ⟶ H} {c : SplitSystemMap false (𝟭 J) f g}
    {d : SplitSystemMap false (𝟭 J) g h}
    (a : Induced c u) (b : Induced d v) :
    Induced (c.comp d) (u ≫ v) where
  app x := by
    change c.app x ≫ d.app x = Φ.map (u.app x ≫ v.app x)
    rw [a.app, b.app, Φ.map_comp]
  pair x y := by
    change c.pair x y ≫ d.pair x y =
      Φ.map ((u.app x ≫ v.app x) ⊗ₘ (u.app y ≫ v.app y))
    rw [a.pair, b.pair, ← tensorHom_comp_tensorHom, Φ.map_comp]

end

open TwistComparison

section

lemma realizedMap_identity {P Q : SimplicialCurvedCat} (u : P ⟶ Q) :
    identityRealization.realizedMap (Q := Q) u = SimplicialDGCat.realizePotential.map u :=
  comp_id _

lemma twistMap_identity {P Q : SimplicialCurvedCat} (u : P ⟶ Q) :
    identityRealization.twistMap (Q := Q) u = realizedTwist.map u :=
  (comp_id _).trans (congrArg twist.map (realizedMap_identity u))

end

namespace Map

variable {G G' G'' : SplitDiagram J DG.DGCat} {X : Resolution G} {Y : Resolution G'}
  {Z : Resolution G''}

def intoId {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    {A B : SplitDiagram J C} (u : A ⟶ B) :
    A ⟶ (PreservesSlots.id J).pullObj B :=
  u

def mapOverIdentity (f : Map X Y) :
    MapOver identity X (Y.pull (PreservesSlots.id J).toPreservesCuts) :=
  mapOver ⟨intoId f.base, intoId f.diagramMap, fun x => f.square x⟩

variable (f : Map X Y) (g : Map Y Z)
  (k : X.SegalResolution) (l : Y.SegalResolution) (m : Z.SegalResolution)

def systemMap : TwistedSystem.Map false (𝟭 J) identity k.twistedSystem l.twistedSystem :=
  MapOver.systemMap (r := false) (PreservesSlots.id J) f.mapOverIdentity identityRealization k l

lemma preservesSplitting : PreservesSplitting (f.systemMap k l).sourceMap :=
  MapOver.preservesSplitting (r := false) (PreservesSlots.id J) f.mapOverIdentity
    identityRealization k l

lemma laxTensor_id {P Q P' Q' : SimplicialCurvedCat} (a : P ⟶ P') (b : Q ⟶ Q') :
    laxTensor (H := post (𝟭 WithPotential)) (U := P') (V := Q') a b = a ⊗ₘ b :=
  comp_id (a ⊗ₘ b)

lemma tensorMap (x y : J) :
    MapOver.tensorMap (r := false) (PreservesSlots.id J) f.mapOverIdentity x y =
      f.diagramMap.app x ⊗ₘ f.diagramMap.app y :=
  laxTensor_id (f.diagramMap.app x) (f.diagramMap.app y)

lemma twistMap_induced :
    Induced (MapOver.twistMap (r := false) (PreservesSlots.id J) f.mapOverIdentity
        identityRealization k l) f.diagramMap where
  app x := twistMap_identity (f.diagramMap.app x)
  pair x y := by
    rewrite [MapOver.twistMap_tensor, f.tensorMap]
    exact twistMap_identity (f.diagramMap.app x ⊗ₘ f.diagramMap.app y)

lemma twistMap_id :
    ((id X).systemMap k k).twistMap = SystemMap.refl _ :=
  ((id X).twistMap_induced k k).ext (induced_id k.tensorSegal_realizedTwist)

lemma twistMap_comp :
    ((f.comp g).systemMap k m).twistMap = (f.systemMap k l).twistMap.comp
      (g.systemMap l m).twistMap :=
  ((f.comp g).twistMap_induced k m).ext
    ((f.twistMap_induced k l).comp (g.twistMap_induced l m))

lemma sections_id :
    ((id X).systemMap k k).sourceMap = SystemMap.refl _ :=
  PreservesSplitting.ext ((id X).preservesSplitting k k) (preservesSplitting_refl k.segal)
    (fun _ => rfl)

lemma sections_comp :
    ((f.comp g).systemMap k m).sourceMap = (f.systemMap k l).sourceMap.comp
      (g.systemMap l m).sourceMap :=
  PreservesSplitting.ext ((f.comp g).preservesSplitting k m)
    (PreservesSplitting.comp (f.preservesSplitting k l) (g.preservesSplitting l m))
    (fun _ => rfl)

end Map
end Resolution

end

end OAI.CategoryTheory.DG.SimplicialCurvature
