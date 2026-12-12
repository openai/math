import OAI.CategoryTheory.DG.ModuleEquations
import OAI.CategoryTheory.DG.TensorAction

/-!
Pointwise limits and colimits give an abelian category of module representations and induce a
cofiber calculus on its homotopy category.
-/

/-! Pointwise colimits, finite limits, and abelian structure on broad modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace ModuleRep

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat} {X : ModuleDiagram A loose}
  {K : AlgebraRep A}
variable {x y : VertexString V} {M N : ModuleRep K X}

variable {J : Type} [SmallCategory J] {F : J ⥤ ModuleRep K X}

/-! ## Colimits -/

section
variable {c : Cocone F} (h : ∀ x, IsColimit ((ev K X x).mapCocone c))

private noncomputable def legDesc (s : Cocone F) (x) : c.pt.obj x ⟶ s.pt.obj x :=
  (h x).desc ((ev K X x).mapCocone s)

@[reassoc] private lemma legDesc_fac (s : Cocone F) (j : J) (x) :
    (c.ι.app j).component x ≫ legDesc h s x = (s.ι.app j).component x :=
  (h x).fac _ j

/-- Joint reflection. -/
noncomputable def isColimitOfPointwise : IsColimit c where
  desc s := homMk (legDesc h s) (by
    intro x y e
    refine (h x).hom_ext fun j => ?_
    change (c.ι.app j).component x ≫ _ = (c.ι.app j).component x ≫ _
    erw [legDesc_fac_assoc, transition_naturality, transition_naturality_assoc,
      ← Functor.map_comp, legDesc_fac])
  fac s j := hom_ext fun x => legDesc_fac h s j x
  uniq s f hf := hom_ext fun x =>
    (h x).uniq ((ev K X x).mapCocone s) ((ev K X x).map f) fun j => congrArg (ev K X x).map (hf j)

end

namespace Colimit

variable (c : ∀ x, Cocone (F ⋙ ev K X x))
  (h : ∀ x, IsColimit (c x))

private noncomputable def sections : Layer K X where
  node x := (c x).pt
  transition {x y} e := (h x).desc
    ((Cocone.precompose (Functor.whiskerLeft F (transitionNat K X e))).obj
      ((target K X e).mapCocone (c y)))

private lemma respects (j : J) :
    (F.obj j).layer.Respects (sections c h) (fun x => (c x).ι.app j) :=
  fun x _ _ => (h x).fac _ j

private lemma law : (sections c h).Law :=
  Layer.law_in (fun j => (F.obj j).layer_law) _ (respects c h)
    (fun x => TotalRep.jointlyEpic (h x))

/-- Assemble the pointwise colimit. -/
noncomputable def cocone : Cocone F where
  pt := (sections c h).realize (law c h)
  ι := {
    app j := Layer.hom (F.obj j).layer_law (law c h) _ (respects c h j)
    naturality _ _ f := hom_ext fun x => (c x).w f
  }

noncomputable def isColimit : IsColimit (cocone c h) :=
  isColimitOfPointwise h

end Colimit

instance : HasColimits (ModuleRep K X) :=
  ⟨@fun _ _ => ⟨@fun _ =>
    ⟨⟨⟨_, Colimit.isColimit _ (fun _ => colimit.isColimit _)⟩⟩⟩⟩⟩

instance : PreservesColimits (ev K X x) :=
  ⟨@fun _ _ => ⟨@fun D => preservesColimit_of_preserves_colimit_cocone
    (Colimit.isColimit _ (fun _ => colimit.isColimit _))
    (colimit.isColimit (D ⋙ ev K X x))⟩⟩

/-! ## Finite limits -/

section

variable {c : Cone F} (h : ∀ x, IsLimit ((ev K X x).mapCone c))

private noncomputable def legLift (s : Cone F) (x) : s.pt.obj x ⟶ c.pt.obj x :=
  (h x).lift ((ev K X x).mapCone s)

private lemma legLift_fac (s : Cone F) (j : J) (x) :
    legLift h s x ≫ (c.π.app j).component x = (s.π.app j).component x :=
  (h x).fac _ j

noncomputable def isLimitOfPointwise [FinCategory J] : IsLimit c where
  lift s := homMk (legLift h s) (by
    intro x y e
    refine (isLimitOfPreserves (target K X e) (h y)).hom_ext fun j => ?_
    change _ ≫ (target K X e).map ((c.π.app j).component y) =
       _ ≫ (target K X e).map ((c.π.app j).component y)
    erw [assoc, ← transition_naturality, ← assoc, legLift_fac, assoc,
      ← Functor.map_comp, legLift_fac, transition_naturality]
    rfl)
  fac s j := hom_ext fun x => legLift_fac h s j x
  uniq s f hf := hom_ext fun x =>
    (h x).uniq ((ev K X x).mapCone s) ((ev K X x).map f)
      fun j => congrArg (ev K X x).map (hf j)

end

namespace Limit

variable [FinCategory J]
variable (c : ∀ x, Cone (F ⋙ ev K X x))
  (h : ∀ x, IsLimit (c x))

private noncomputable def sections : Layer K X where
  node x := (c x).pt
  transition {x y} e := (isLimitOfPreserves (target K X e) (h y)).lift
    ((Cone.postcompose (Functor.whiskerLeft F (transitionNat K X e))).obj (c x))

private lemma respects (j : J) :
    (sections c h).Respects (F.obj j).layer (fun x => (c x).π.app j) :=
  fun x y e => ((isLimitOfPreserves (target K X e) (h y)).fac
    ((Cone.postcompose (Functor.whiskerLeft F (transitionNat K X e))).obj (c x)) j).symm

private lemma law : (sections c h).Law :=
  Layer.law_out (fun j => (F.obj j).layer_law) _ (respects c h)
    (fun x => TotalRep.tensorJointlyMonic_of_limit (h x))

/-- Assemble the pointwise limit. -/
noncomputable def cone : Cone F where
  pt := (sections c h).realize (law c h)
  π := {
    app j := Layer.hom (law c h) (F.obj j).layer_law _ (respects c h j)
    naturality _ _ f := hom_ext fun x => ((c x).w f).symm
  }

noncomputable def isLimit : IsLimit (cone c h) :=
  isLimitOfPointwise h

end Limit

instance : HasFiniteLimits (ModuleRep K X) :=
  ⟨@fun _ _ _ => ⟨@fun _ =>
    ⟨⟨⟨_, Limit.isLimit _ (fun _ => limit.isLimit _)⟩⟩⟩⟩⟩

instance : PreservesFiniteLimits (ev K X x) :=
  ⟨@fun _ _ _ => ⟨@fun D => preservesLimit_of_preserves_limit_cone
    (Limit.isLimit _ (fun _ => limit.isLimit _))
    (limit.isLimit (D ⋙ ev K X x))⟩⟩

private lemma fiberComparison
    {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteLimits C] [HasFiniteColimits C]
    {D : Type u'} [Category.{v'} D] [Abelian D] (E : C ⥤ D) [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {i j : C} (f : i ⟶ j) :
    IsIso (E.map (Abelian.coimageImageComparison f)) := by
  rw [CategoryTheory.Arrow.isIso_iff_isIso_of_isIso
    (Abelian.PreservesCoimageImageComparison.iso E f).hom]
  infer_instance

@[implicit_reducible]
private noncomputable def fiberAbelian
    {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteLimits C] [HasFiniteColimits C]
    (eval : ∀ x, C ⥤ DGModule (X.obj x))
    [∀ x, PreservesFiniteLimits (eval x)] [∀ x, (eval x).Additive]
    [∀ x, PreservesFiniteColimits (eval x)]
    (detect : ∀ {i j : C} (f : i ⟶ j), (∀ x, IsIso ((eval x).map f)) → IsIso f) :
    Abelian C :=
  have : ∀ {i j : C} (f : i ⟶ j), IsIso (Abelian.coimageImageComparison f) :=
    fun f => detect _ fun x => fiberComparison (eval x) f
  Abelian.ofCoimageImageComparisonIsIso

noncomputable instance : Abelian (ModuleRep K X) :=
  fiberAbelian (ev K X) fun _ => (iso_iff _).mpr

end ModuleRep

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open BigradedDG CofiberCalculus StableAbelian

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A}
  {X : ModuleDiagram A loose}
variable {x y : VertexString V} {M N : ModuleRep K X}

namespace ModuleRep

lemma exactCocontinuous_ev (K : AlgebraRep A) (X : ModuleDiagram A loose) (x : VertexString V) :
    ExactCocontinuous (ev K X x) :=
  ⟨ev_homotopical .., preservesSES_of_preserves _, sums_of_preserves _⟩

def evaluateChain (K : AlgebraRep A) (X : ModuleDiagram A loose) (p : Σ x, (X.obj x).Obj) :
    ModuleRep K X ⥤ Cochain :=
  ev K X p.1 ⋙ DGModule.ev p.2

lemma chainTests (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    ChainTests (evaluateChain K X) where
  exactCocontinuous p := (exactCocontinuous_ev K X p.1).comp (DGModule.exactCocontinuous_ev _)
  ext _ _ _ _ h := hom_ext fun x => DGModule.Hom.ext fun a => h ⟨x, a⟩
  weakEq _ _ _ h x a := h ⟨x, a⟩

lemma exactCocontinuous_of_ev {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
    {F : C ⥤ ModuleRep K X} (h : ∀ x, ExactCocontinuous (F ⋙ ev K X x)) : ExactCocontinuous F :=
  (chainTests K X).exactCocontinuous_of_post _ fun p => (h p.1).comp
    (DGModule.exactCocontinuous_ev _)

lemma exactCocontinuous_tensorAction (M : ModuleRep K X) :
    ExactCocontinuous ((tensorAction K X).obj M) :=
  exactCocontinuous_of_ev fun x => DGModule.exactCocontinuous_tensor (M.obj x)

instance : IsIso (tensorActionUnit K X) := by
  have app (M : ModuleRep K X) : IsIso ((tensorActionUnit K X).app M) :=
    (ModuleRep.iso_iff _).mpr fun x => (DGModule.tensorRightUnit (M.obj x)).isIso_hom
  exact NatIso.isIso_of_isIso_app _

instance (S T : Cochain) : IsIso (tensorActionAssoc K X S T) := by
  have app (M : ModuleRep K X) : IsIso ((tensorActionAssoc K X S T).app M) :=
    (ModuleRep.iso_iff _).mpr fun x => (DGModule.tensorAssoc (M.obj x) S T).isIso_hom
  exact NatIso.isIso_of_isIso_app _

noncomputable def action (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    StableAbelian.Action (tensorAction K X) where
  unit := asIso (tensorActionUnit K X)
  assoc S T := asIso (tensorActionAssoc K X S T)
  exactCocontinuous := exactCocontinuous_tensorAction

noncomputable instance : StableAbelian (ModuleRep K X) :=
  (chainTests K X).stableAbelian (action K X)

lemma closed_segal (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    StableAbelian.Localizing (C := ModuleRep K X) Segal := by
  unfold Segal
  apply StableAbelian.Localizing.all
  intro x
  apply StableAbelian.Localizing.all
  intro l
  apply StableAbelian.Localizing.all
  intro y
  apply StableAbelian.Localizing.all
  intro p
  exact StableAbelian.Localizing.naturality (exactCocontinuous_ev K X x)
    ((exactCocontinuous_ev K X y).comp (exactCocontinuous_target K X (.cut p))) (transitionNat K X (.cut p))

instance : CofiberCalculus.Localizing (segalObjects K X) := (closed_segal K X).isLocal

instance : HasCoproducts.{0} (SegalRep K X) :=
  CofiberCalculus.Localizing.coproducts (segalObjects K X)

/-- Test just on bare contexts. -/
def atVertexEvaluateChain (K : AlgebraRep A) (X : ModuleDiagram A loose)
    (p : Σ v, (X.atVertex v).Obj) :
    ModuleRep K X ⥤ Cochain :=
  evaluateChain K X ⟨.one p.1, p.2⟩

lemma weakEq_of_atVertex (f : M ⟶ N) (hM : M.Segal) (hN : N.Segal)
    (h : ∀ v, WeakEq (f.component (.one v))) : WeakEq f := by
  intro x
  let e := Step.cut (loose := loose) (VertexString.CutAt.finish x)
  have wn : WeakEq (N.transition e) := hN (VertexString.CutAt.finish x)
  have wm : WeakEq (M.transition e) := hM (VertexString.CutAt.finish x)
  change WeakEq (f.component x)
  rw [← wn.left, transition_naturality]
  exact wm.comp ((exactCocontinuous_target K X e).homotopical (h x.finalColor))

lemma localizingTests (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    LocalizingTests Segal (atVertexEvaluateChain K X) :=
  ⟨closed_segal K X, fun p => (chainTests K X).exactCocontinuous ⟨.one p.1, p.2⟩,
    fun f hM hN h => weakEq_of_atVertex f hM hN (fun v a => h ⟨v, a⟩)⟩

end ModuleRep

namespace StableAbelian

universe v'' u''

lemma lift_comp_map {C : Type u} [Category.{v} C] [Relative C]
    {D : Type u'} [Category.{v'} D] [Relative D]
    {E : Type u''} [Category.{v''} E] [Relative E]
    {F : C ⥤ D} {G : D ⥤ E}
    (d : Homotopical F) (e : Homotopical G) (p : Homotopical (F ⋙ G))
    {x y : C} (f : DerivedHom x y) :
    p.lift.map f = e.lift.map (d.lift.map f) := by
  have h := Ho.naturality p.lift (d.lift ⋙ e.lift) (fun _ => 𝟙 _)
    (fun g => by
      rw [comp_id, id_comp]
      change p.map (ho g) = e.map (d.map (ho g))
      rw [Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho]
      rfl) f
  rw [comp_id, id_comp] at h
  exact h

end StableAbelian

namespace SegalRep

section
variable (K X)

lemma exact_inclusion : Exact (inclusion K X) := Localizing.exact_ι _

lemma sums_inclusion : Sums (inclusion K X) := Localizing.sums_ι _

lemma comm_inclusion : CommutesSuspension (inclusion K X) := Localizing.commutesSuspension_ι _

lemma sums_ev (x : VertexString V) : Sums (ev K X x) :=
  (sums_inclusion K X).comp (ModuleRep.exactCocontinuous_ev K X x).lift_sums

lemma comm_ev (x : VertexString V) : CommutesSuspension (ev K X x) :=
  (comm_inclusion K X).comp (ModuleRep.exactCocontinuous_ev K X x).comm

lemma sums_atVertex (v : V) : Sums (atVertex K X v) := sums_ev _ _ _

lemma comm_atVertex (v : V) : CommutesSuspension (atVertex K X v) := comm_ev _ _ _

end

lemma isIso_of_atVertex {M N : SegalRep K X} (f : M ⟶ N)
    (h : ∀ v, IsIso ((atVertex K X v).map f)) : IsIso f := by
  have : IsIso ((inclusion K X).map f) := by
    refine (ModuleRep.localizingTests K X).isIso _ M.property N.property ?_
    rintro ⟨v, a⟩
    have e :=
      lift_comp_map (ModuleRep.ev_homotopical K X (.one v))
        (DGModule.exactCocontinuous_ev a).homotopical
      ((ModuleRep.localizingTests K X).exactCocontinuous ⟨v, a⟩).homotopical ((inclusion K X).map f)
    exact e.symm ▸ (by
      change IsIso ((DGModule.exactCocontinuous_ev a).homotopical.lift.map ((atVertex K X v).map f))
      infer_instance)
  exact isIso_of_reflects_iso f (inclusion K X)

variable {C : Type u} [Category.{v} C] [Relative C]
variable {F : C ⥤ ModuleRep K X}

/-- A strict functor landing in Segal objects. -/
noncomputable def enter (d : Homotopical F) (s : ∀ x, (F.obj x).Segal) : Ho C ⥤ SegalRep K X :=
  (ModuleRep.segalObjects K X).lift d.lift (fun x => s x.obj)

/-- Test bare values before localizing. -/
lemma homotopical_of_atVertex (s : ∀ x, (F.obj x).Segal)
    (h : ∀ v, Homotopical (F ⋙ ModuleRep.ev K X (.one v))) : Homotopical F :=
  fun _ _ _ w => ModuleRep.weakEq_of_atVertex _ (s _) (s _) (fun v => h v w)

variable [Abelian C] [HasCoproducts.{0} C] [StableAbelian C]

lemma exact_enter (d : Homotopical F) (s : ∀ x, (F.obj x).Segal)
    (h : ∀ v, StableAbelian.PreservesSES (F ⋙ ModuleRep.ev K X (.one v))) :
    Exact (enter d s) :=
  (ModuleRep.localizingTests K X).exact d s fun p =>
    (h p.1).comp (DGModule.exactCocontinuous_ev p.2).preservesSES

lemma sums_enter (d : Homotopical F) (s : ∀ x, (F.obj x).Segal)
    (h : ∀ v, Sums (F ⋙ ModuleRep.ev K X (.one v))) :
    Sums (enter d s) := by
  have sums := (ModuleRep.localizingTests K X).sums d s fun p =>
    (h p.1).comp (DGModule.exactCocontinuous_ev p.2).sums
  exact fun _ _ _ _ t => IsSum.reflect (inclusion K X) (sums t)

end SegalRep

end

end OAI.CategoryTheory.DG
