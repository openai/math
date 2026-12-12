import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.PrismReflector
import OAI.CategoryTheory.DG.PrismWeights
import OAI.CategoryTheory.DG.RoofComparison

/-!
We give criteria for recovery of a split diagram after prism extension and restriction.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K]
  {u : J ⥤ K} {s : PreservesCuts u} {m : PrismAction (ActiveCat K)}

open SplitDiagram RoofComparison

universe w

namespace PrismExtension

universe v w'

variable {C : Type w'} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]
  [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C]

variable (e : PrismExtension C s m) {Y : SplitDiagram K C}

def funnel : DerivedRetraction (s.pull C) where
  inverse := e.E
  sourceResolution := e.Q
  targetResolution := e.R
  augment := e.replacementMap
  unitLift := e.unitLeg
  counitLift := e.counitLeg
  coaugment := e.η
  triangle := e.compat
  derivesForward := s.homotopical_pull C
  derivesInverse := e.homotopical_E
  derivesTargetResolution := e.homotopical_R
  augment_we := e.weakEq_replacementMap

lemma recovered_reflectedLan (h : m.ReflectedLan s.activeCat (Y := Y.activeCat) (𝟙 _)) :
    e.funnel.InvertsCospan (𝟭 _) Y :=
  ⟨e.weakEq_counitLeg_of_id Y h, (e.weakEq_eta_iff Y).mpr (h.isLocal e.real)⟩

lemma recovered_localDiagramEquiv {W : MorphismProperty (ActiveCat J)}
    (d : LocalDiagramEquiv C W m.entries s.activeCat) (h : m.IsLocal Y.activeCat) :
    e.funnel.InvertsCospan (𝟭 _) Y :=
  ⟨e.weakEq_counitLeg d h, (e.weakEq_eta_iff Y).mpr h⟩

def PointwiseRecovery (m : PrismAction (ActiveCat K)) (s : PreservesCuts u) (Y : SplitDiagram K C)
    (x : K) :
    Prop :=
  ∀ {G : ActiveCat K ⥤ C}
    (a : DerivedHom (s.activeCat ⋙ Y.activeCat) (s.activeCat ⋙ G))
    (t : DerivedHom G Y.activeCat),
    m.ReflectedLan s.activeCat a →
      IsIso (a ≫ res s.activeCat t) →
        IsIso (hoEval (⟨x⟩ : ActiveCat K) t)

lemma recoveredAt (h : m.IsLocal Y.activeCat) {x : K} (r : PointwiseRecovery m s Y x) :
    WeakEq ((e.counitLeg.app Y).app x) := by
  have := ((e.weakEq_eta_iff Y).mpr h).isIso
  let f := inv (ho (e.η.app Y))
  have : IsIso f := by dsimp only [f]; infer_instance
  have t : IsIso (hoEval (⟨x⟩ : ActiveCat K) (derivedForget (ho (e.counitLeg.app Y) ≫ f))) := by
    refine r _ _ (e.reflectedLan_arrow (s.pullObj Y)) ?_
    rw [← s.underlyingMap_post, HoAction.comp, ← assoc, e.arrow_counitLeg]
    change IsIso (derivedForget _)
    infer_instance
  rw [see_derivedForget, HoAction.comp, derivedEval_ho] at t
  have : IsIso (ho ((e.counitLeg.app Y).app x)) := IsIso.of_isIso_comp_right _ (derivedEval x f)
  exact Saturated.sat _ this

lemma recoveredAt_along {x y : ActiveCat K} (f : x ⟶ y)
    (g : ∀ G : ActiveCat K ⥤ C, m.IsLocal G → WeakEq (G.map f))
    (w : WeakEq ((e.counitLeg.app Y).app x.underlying)) :
    WeakEq ((e.counitLeg.app Y).app y.underlying) := by
  apply (g _ (e.isLocal_E (s.pullObj Y))).right.mp
  erw [(SplitDiagram.forget K C |>.map (e.counitLeg.app Y)).naturality f]
  exact w.comp (g _ (e.isLocal_R Y))

lemma recovered_pull {L : Type} [SmallCategory L] [HasProjections L] {v : L ⥤ K}
    (q : PreservesCuts v)
    (h : m.IsLocal Y.activeCat) (w : ∀ x : L, WeakEq ((e.counitLeg.app Y).app (v.obj x))) :
    e.funnel.InvertsCospan (q.pull C) Y :=
  ⟨w, q.homotopical_pull C ((e.weakEq_eta_iff Y).mpr h)⟩

end PrismExtension

open Limits

variable [HasColimitsOfSize.{0, 0} DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat]
  [HasCofFactorization DG.DGCat] [MatchingAcyclicity DG.DGCat] [CofCategory DG.DGCat]
    [LeftProper DG.DGCat] [CofibrantUnit DG.DGCat]
  [HasLocalPresheafModels DG.DGCat]

def SplitPrismAction.reflectionOfNullaryInitial (o : SplitPrismAction K) (t : PreservesSlots u)
    (c : t.NullaryInitial) (hj : AsphericNullary J) (hk : AsphericNullary K) :
    PrismExtension DG.DGCat t.toPreservesCuts o.activeCat :=
  o.prismExtension DG.DGCat t (c.initialLan hj hk)

lemma DiagramMarks.restrict_bijective (t : PreservesSlots u) (c : t.NullaryInitial)
    (hj : AsphericNullary J)
    (hk : AsphericNullary K) (o : SplitPrismAction K) (W : MorphismProperty (ActiveCat J))
    (g : o.activeCat.LocalSpaceEquiv W t.activeCat)
    {ι : Type w} {x : ι → J} {a b : DiagramMarks (u.obj ∘ x)}
    (ha : o.activeCat.IsLocal a.base.activeCat) (hb : o.activeCat.IsLocal b.base.activeCat) :
    Function.Bijective fun p : DerivedHom a b =>
      (DiagramMarks.homotopical (DiagramMarks.restrict t.toPreservesCuts x)).map p :=
  let d : LocalDiagramEquiv DG.DGCat W o.activeCat.entries t.activeCat :=
    g.transfer o.real_activeCat
  let e := o.reflectionOfNullaryInitial t c hj hk
  e.funnel.bijective (e.recovered_localDiagramEquiv d ha) (e.recovered_localDiagramEquiv d hb)

end

end OAI.CategoryTheory.DG
