import OAI.Geometry.Skein.Collar.SpatialRealization

/-!
Small colors represent the collar grammar up to equivalence. Reflection is involutive and commutes
with phase forgetting.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open _root_.CategoryTheory SpatialAlgebra
variable {P Q : Topology.Prism}

namespace PhaseChange

variable {h' : PhaseMode} (s : PhaseChange h h')

lemma piecewiseActive {r : P → ActivePlacement a b} (hr : PiecewiseActive r) :
    PiecewiseActive (P := P) fun p => s.activePlacement (r p) :=
  ⟨fun p q => s.equivalent_activePlacement (hr.equivalent p q), by
    cases s
    · exact fun i => (hr.strokes i).minus
    · exact hr.strokes⟩

lemma smoothlyRealizable {t : P → Expression a b} (ht : Expression.SmoothlyRealizable t) :
    Expression.SmoothlyRealizable (P := P) fun p => s.expression (t p) := by
  obtain ⟨L, r, hr, rfl⟩ := ht
  exact ⟨s.frame L, fun p => s.labeledPlacement (r p), (s.piecewiseActive hr).cast _,
    funext fun _ => s.expression_expose _⟩

def expressionFamily (t : ExpressionFamily P a b) :
    ExpressionFamily P (s.color ∘ a) (s.color b) where
  expressionAt p := s.expression (t.expressionAt p)
  erase := s.placementClass t.erase
  smoothlyRealizable := s.smoothlyRealizable t.smoothlyRealizable
  erase_at p := by rw [← placementClass_erase,t.erase_at]

def familyColor : IndexedSubstitution.Map (FamilyColor h) (FamilyColor h') (𝟭 _) where
  send _ x := ⟨s.color x.boundaryColor⟩
  map _ := {
    term := s.expressionFamily
    support t := s.placementClass_used t.erase
    variable_eq _ _ := ExpressionFamily.ext fun _ => s.expression_var ..
    substitution t _ hf k := ExpressionFamily.ext fun p =>
      s.expression_sub (t.expressionAt p) _ (ExpressionFamily.disjointUses_at hf p) (ExpressionFamily.disjointUses_at k p)
  }
  nat _ := rfl

lemma operation_minus (t : ExpressionFamily P a b) :
    (PhaseChange.minus.expressionFamily t).operation = t.operation.minus :=
  (ExpressionFamily.realizesFamily _).unique fun p => (t.realizesFamily p).minus

lemma operation_forget (t : ExpressionFamily P a b) :
    (PhaseChange.forget.expressionFamily t).operation = (ForgetfulDomain.all _).operation
      t.operation :=
  (ExpressionFamily.realizesFamily _).unique fun p => (t.realizesFamily p).forget

end PhaseChange

abbrev minusFamilyColor (h : PhaseMode) := (@PhaseChange.minus h).familyColor

abbrev forgetFamilyColor (h : PhaseMode) := (@PhaseChange.forget h).familyColor

lemma project_minus (h : PhaseMode) :
    (minusFamilyColor h).totalMap ⋙ project h = project h ⋙ SpatialAlgebra.minus h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine TermContext.hom_ext fun i => ?_
  exact PhaseChange.operation_minus (f.fiber.term i)

lemma project_forget (h : PhaseMode) :
    (forgetFamilyColor h).totalMap ⋙ project .bare = project h ⋙ dim h := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine TermContext.hom_ext fun i => ?_
  exact PhaseChange.operation_forget (f.fiber.term i)

lemma forget_minusFamilyColor (h : PhaseMode) :
    (minusFamilyColor h).totalMap ⋙ (forgetFamilyColor h).totalMap =
      (forgetFamilyColor h).totalMap ⋙ (minusFamilyColor .bare).totalMap := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine TermContext.hom_ext fun i => ?_
  exact ExpressionFamily.ext (fun p => expression_forget_minus ((f.fiber.term i).expressionAt p))

lemma forget_minus (h : PhaseMode) :
    (Collar.minus h).raw ⋙ (forget h).raw = (forget h).raw ⋙ (Collar.minus .bare).raw := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun i => placementClass_forget_minus (f.term i)

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open _root_.CategoryTheory SpatialAlgebra
variable {P Q : Topology.Prism}

open Manifold.TangentOrientation

lemma CollaredRegion.minus_minus (W : CollaredRegion) :
    W.minus.minus = W :=
  congrArg W.withOri (AtlasOrientation.neg_neg W.chamber.cell.orientation)

lemma BoundaryData.heq {U W : CollaredRegion} {a : BoundaryData h U} {b : BoundaryData h W}
    (e : U = W) (ends : HEq a.ends b.ends) (foot : HEq a.sideLabels b.sideLabels) :
    HEq a b := by
  cases e; cases a; cases b
  cases eq_of_heq ends
  cases eq_of_heq foot
  rfl

lemma BoundaryData.minus_minus {W} (a : BoundaryData h W) :
    HEq a.minus.minus a :=
  BoundaryData.heq W.minus_minus HEq.rfl HEq.rfl

lemma BoundaryColor.minus_minus (c : BoundaryColor h) :
    c.minus.minus = c :=
  (BoundaryColor.mk.injEq ..).mpr ⟨c.region.minus_minus, c.boundaryData.minus_minus⟩

lemma SmallColor.minus_minus (c : SmallColor h) :
    c.minus.minus = c :=
  (SmallColor.mk.injEq ..).mpr ⟨rfl, heq_of_eq (AtlasOrientation.neg_neg c.orientation),
      c.boundaryData.minus_minus⟩

lemma LabeledConstant.ext {g g' : LabeledConstant h}
    (e : g.inputColor = g'.inputColor) (u : HEq g.obj.field g'.obj.field) : g = g' := by
  cases g; cases g'; cases e
  cases DecoratedTangle.ext (eq_of_heq u)
  rfl

lemma LabeledConstant.minus_minus (g : LabeledConstant h) :
    g.minus.minus = g :=
  LabeledConstant.ext g.inputColor.minus_minus HEq.rfl

lemma Embedding.heq {U W U' W' : CollaredRegion} {g : Embedding U W} {g' : Embedding U' W'}
    (e : U = U') (e' : W = W') (k : HEq g.ambient.f g'.ambient.f) : HEq g g' := by
  cases e; cases e'
  exact heq_of_eq (Embedding.ext (eq_of_heq k))

lemma Embedding.minus_minus {U W} (g : Embedding U W) : HEq g.minus.minus g :=
  Embedding.heq U.minus_minus W.minus_minus HEq.rfl

namespace PhaseChange
variable {a' : ι → BoundaryColor h} {b' : BoundaryColor h}

lemma leg_heq {w : Collar.Leg a b} {w' : Collar.Leg a' b'} (ea : a = a') (eb : b = b')
    (e : w.1 = w'.1) (k : HEq w.2 w'.2) : HEq w w' := by
  cases ea; cases eb
  exact heq_of_eq (Sigma.ext e k)

lemma color_sq : (PhaseChange.minus.color ∘ (PhaseChange.minus.color ∘ a)) = a :=
  funext fun _ => BoundaryColor.minus_minus _

lemma leg_sq (w : Collar.Leg a b) :
    HEq (PhaseChange.minus.legMap (PhaseChange.minus.legMap w)) w := by
  apply leg_heq color_sq b.minus_minus
  · rcases w with ⟨i|g,_⟩
    · rfl
    · exact congrArg Input.mark g.minus_minus
  · rcases w with ⟨(_|_),g⟩ <;> exact g.minus_minus

lemma expression_heq {t : Expression a b} {t' : Expression a' b'}
    (ea : a = a') (eb : b = b')
    (f : Collar.Leg a b → Collar.Leg a' b') (hf : ∀ w, HEq (f w) w) (e : t'.legs = f '' t.legs) :
    HEq t' t := by
  cases ea; cases eb
  exact heq_of_eq (Expression.ext (by rwa [show f = id from funext fun _ => eq_of_heq (hf _),
    image_id] at e))

lemma expression_sq (t : Expression a b) :
    HEq (PhaseChange.minus.expression (PhaseChange.minus.expression t)) t :=
  expression_heq color_sq.symm b.minus_minus.symm (PhaseChange.minus.legMap ∘
      PhaseChange.minus.legMap) leg_sq
    (image_image ..)

lemma erase_heq {t : Expression a b} {t' : Expression a' b'}
    (ea : a = a') (eb : b = b') (e : HEq t t') :
    HEq t.erase t'.erase := by cases ea; cases eb; cases e; rfl

lemma placementClass_sq (t : PlacementClass a b) :
    HEq (PhaseChange.minus.placementClass (PhaseChange.minus.placementClass t)) t := by
  obtain ⟨t, rfl⟩ := t.lift
  rw [placementClass_erase, placementClass_erase]
  exact erase_heq color_sq b.minus_minus (expression_sq _)

lemma expressionFamily_heq {t : ExpressionFamily P a b} {t' : ExpressionFamily P a' b'}
    (ea : a = a') (eb : b = b')
    (e : ∀ p, HEq (t.expressionAt p) (t'.expressionAt p)) : HEq t t' := by
  cases ea; cases eb
  exact heq_of_eq (ExpressionFamily.ext fun _ => eq_of_heq (e _))

lemma expressionFamily_sq (t : ExpressionFamily P a b) :
    HEq (PhaseChange.minus.expressionFamily (PhaseChange.minus.expressionFamily t)) t :=
  expressionFamily_heq color_sq b.minus_minus (fun _ => expression_sq _)

end PhaseChange

lemma minus_sq (h : PhaseMode) :
    (Collar.minus h).raw ⋙ (Collar.minus h).raw = 𝟭 _ :=
  (Collar.minus h).square_raw BoundaryColor.minus_minus (fun _ _ t => PhaseChange.placementClass_sq
      t)

lemma minusFamilyColor_sq (h : PhaseMode) :
    (minusFamilyColor h).totalMap ⋙ (minusFamilyColor h).totalMap = 𝟭 _ :=
  (minusFamilyColor h).square_totalMap
    (fun _ _ => congrArg FamilyColor.mk (BoundaryColor.minus_minus _))
    (fun _ _ _ t => PhaseChange.expressionFamily_sq t)

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG _root_.CategoryTheory

lemma forgetLabelsPhase_bare {Y : OpenManifold 2} (a : PhasedPoints .bare Y) :
    forgetLabelsPhase a = a :=
  PhasedPoints.ext rfl (a.compatiblePhase.bare_eq_one rfl).symm

lemma BoundaryData.forget_bare {W : CollaredRegion} (a : BoundaryData .bare W) :
    a.forget = a :=
  eq_of_heq (BoundaryData.heq rfl (heq_of_eq (forgetLabelsPhase_bare _))
    (heq_of_eq (funext fun _ => forgetLabelsPhase_bare _)))

lemma BoundaryColor.forget_bare (a : BoundaryColor .bare) : a.forget = a :=
  congrArg (BoundaryColor.mk _) a.boundaryData.forget_bare

lemma SmallColor.forget_bare (a : SmallColor .bare) : a.forget = a :=
  congrArg (SmallColor.mk _ _) a.boundaryData.forget_bare

lemma LabeledConstant.forget_bare (a : LabeledConstant .bare) : a.forget = a :=
  LabeledConstant.ext a.inputColor.forget_bare (heq_of_eq (Field.ext rfl a.obj.phase_one.symm))

namespace PhaseChange
variable {ι : Type} {a : ι → BoundaryColor .bare} {b : BoundaryColor .bare}

lemma leg_bare (w : Leg a b) : HEq (PhaseChange.forget.legMap w) w := by
  apply leg_heq (funext fun _ => BoundaryColor.forget_bare _) b.forget_bare
  · rcases w with ⟨i|g,_⟩
    · rfl
    · exact congrArg Input.mark g.forget_bare
  · rcases w with ⟨(_|_),_⟩ <;> rfl

lemma expression_bare (t : Expression a b) : HEq (PhaseChange.forget.expression t) t :=
  expression_heq (funext fun _ => (BoundaryColor.forget_bare _).symm)
    b.forget_bare.symm PhaseChange.forget.legMap leg_bare rfl

lemma placementClass_bare (t : PlacementClass a b) :
    HEq (PhaseChange.forget.placementClass t) t := by
  obtain ⟨t, rfl⟩ := t.lift
  rw [placementClass_erase]
  exact erase_heq (funext fun _ => BoundaryColor.forget_bare _) b.forget_bare (expression_bare t)

lemma expressionFamily_bare {P} (t : ExpressionFamily P a b) :
    HEq (PhaseChange.forget.expressionFamily t) t :=
  expressionFamily_heq (funext fun _ => BoundaryColor.forget_bare _) b.forget_bare
    (fun _ => expression_bare _)

end PhaseChange

lemma forget_bare : (forget .bare).raw = 𝟭 _ :=
  SubstitutionMap.raw_eq_of_term (s := SubstitutionMap.id _)
    BoundaryColor.forget_bare (fun _ _ t => PhaseChange.placementClass_bare t)

lemma forgetFamilyColor_bare : (forgetFamilyColor .bare).totalMap = 𝟭 _ :=
  IndexedCat.Change.totalMap_eq_of_fiberMap (t := IndexedCat.Change.id _)
    fun _ => SubstitutionMap.raw_eq_of_term (s := SubstitutionMap.id _)
      (fun c => congrArg FamilyColor.mk c.boundaryColor.forget_bare)
        (fun _ _ t => PhaseChange.expressionFamily_bare t)

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open _root_.CategoryTheory OAI.CategoryTheory.DG

namespace SmallModels

variable {a b : BoundaryColor h}

private abbrev singletonFamily (a : BoundaryColor h) : Fin 1 → BoundaryColor h := fun _ => a

private def field (e : boundaryCode a = boundaryCode b) : Placement (singletonFamily a) b :=
  ⟨univ, (activePlacement e).pre (fun _ => ()) (by
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨⟨0, trivial⟩, rfl⟩⟩)⟩

private lemma disjointUses (e : boundaryCode a = boundaryCode b) :
    Placement.disjointUses (a := singletonFamily b) fun _ => field e :=
  fun _ _ _ _ _ => Subsingleton.elim ..

private lemma cancel (e : boundaryCode a = boundaryCode b) (i) :
    (field e.symm).sub _ (disjointUses e) = Placement.var (singletonFamily a) i := by
  apply Placement.ext
  · ext j
    exact ⟨fun _ => Subsingleton.elim j i, fun _ => ⟨⟨j, trivial⟩, trivial⟩⟩
  · intro j _ hj
    cases (show j = i from hj)
    rw [Placement.leg_var]
    exact ((field e.symm).leg_sub _ (disjointUses e) (i := i) trivial (j := i) trivial).trans
      (seq e)

private abbrev geometricSingleton (a : BoundaryColor h) : TermContext (GeometricColor h) :=
  ⟨1, fun _ => ⟨a⟩⟩

private def lift (e : boundaryCode a = boundaryCode b) :
    geometricSingleton a ⟶ geometricSingleton b where
  term _ := (field e).expression
  apart := (Placement.disjointUses_expression_iff _).mpr (disjointUses e)

private lemma works (e : boundaryCode a = boundaryCode b) :
    lift e ≫ lift e.symm = 𝟙 _ :=
  TermContext.hom_ext fun i => ((field e.symm).expression_sub _ (disjointUses e)
      (lift e).apart).symm.trans
    ((congrArg Placement.expression (cancel e i)).trans (Placement.expression_var ..))

private def liftIso (e : boundaryCode a = boundaryCode b) :
    geometricSingleton a ≅ geometricSingleton b :=
  ⟨lift e, lift e.symm, works e, works e.symm⟩

private lemma normalize {α : Type*} (x : α) : ctx⟦x⟧ = ⟨1, fun _ => x⟩ :=
  congrArg (TermContext.mk 1) (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)

def smallIso (a : BoundaryColor h) : ctx⟦a.smallColor.boundaryColor⟧ ≅ ctx⟦a⟧ := by
  rw [normalize, normalize]
  exact (erase _).raw.mapIso (liftIso a.boundaryCode_smallColor)

def spareFamilyColor (a : BoundaryColor h) (p : Topology.Prismᵒᵖ) :
    ctx⟦(⟨a.smallColor.boundaryColor⟩ : FamilyColor h p)⟧ ≅ ctx⟦(⟨a⟩ : FamilyColor h p)⟧ := by
  rw [normalize, normalize]
  exact (atPoint _ p).raw.mapIso (liftIso a.boundaryCode_smallColor)

end SmallModels

open OAI.CategoryTheory.DG.SubstitutionSystem

instance : SubstitutionSystem (SmallColor h) where
  Term x a := Term (x.post SmallColor.boundaryColor) a.boundaryColor
  used := used
  var x := var (x.post SmallColor.boundaryColor)
  sub := sub
  used_var x := used_var (x.post SmallColor.boundaryColor)
  used_sub := used_sub
  var_sub {x} := var_sub (x := x.post SmallColor.boundaryColor)
  sub_vars := sub_vars
  sub_sub := sub_sub
  restrictSupport x _ r hr c := restrictSupport (x.post SmallColor.boundaryColor) r hr c.boundaryColor

def inSmallColor (h : PhaseMode) : SubstitutionMap (SmallColor.boundaryColor (h := h)) where
  term t := t
  support _ := rfl
  variable_eq _ _ := rfl
  substitution _ _ _ _ := rfl

lemma smallColor_isEquivalence (h : PhaseMode) : (inSmallColor h).raw.IsEquivalence :=
  (inSmallColor h).isEquivalence_of_terms (fun _ _ => bijective_id)
    fun a => ⟨_, ⟨SmallModels.smallIso a⟩⟩

abbrev SmallFamilyColor (h : PhaseMode) := PullbackColor (inSmallColor h)

lemma smallFamilyColor_isEquivalence (h : PhaseMode) :
    (PullbackColor.realizeSubstitutionMap (inSmallColor h)).totalMap.IsEquivalence :=
  (PullbackColor.realizeSubstitutionMap (inSmallColor h)).isEquivalence_of_terms
    (fun _ _ _ => ⟨fun {x y} e => LiftedExpression.ext
      (x.realizes.trans ((congrArg ExpressionFamily.erase e).trans y.realizes.symm)) e,
      fun t => ⟨⟨t.erase, t, rfl⟩, rfl⟩⟩)
    fun p d => ⟨⟨d.boundaryColor.smallColor⟩, ⟨SmallModels.spareFamilyColor _ p⟩⟩

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open _root_.CategoryTheory OAI.CategoryTheory.DG

def minusSmallColor (h : PhaseMode) : SubstitutionMap (SmallColor.minus (h := h)) where
  term {x _} t := (minus h).term (x := x.post SmallColor.boundaryColor) t
  support {x _} t := (minus h).support (x := x.post SmallColor.boundaryColor) t
  variable_eq x := (minus h).variable_eq (x.post SmallColor.boundaryColor)
  substitution {x _ _} t := (minus h).substitution (x := x.post SmallColor.boundaryColor) t

private abbrev SmallExpressionLift (p : Topology.Prism) (x : TermContext (SmallColor h))
    (b : SmallColor h) :=
  LiftedExpression (inSmallColor h) p x b

private lemma smallFamilyColor_ext {p : Topology.Prism} {x : TermContext (SmallColor h)}
    {b : SmallColor h} {t u : SmallExpressionLift p x b}
    (e : t.realization = u.realization) : t = u :=
  LiftedExpression.ext (t.realizes.trans ((congrArg ExpressionFamily.erase e).trans
        u.realizes.symm)) e

private def minusLiftedExpression {p : Topology.Prism} {x : TermContext (SmallColor h)}
    {b : SmallColor h} (t : SmallExpressionLift p x b) :
    SmallExpressionLift p (x.post SmallColor.minus) b.minus :=
  ⟨(minusSmallColor h).term t.term, PhaseChange.minus.expressionFamily t.realization,
     congrArg PhaseChange.minus.placementClass t.realizes⟩

private lemma minusBind {p : Topology.Prism} {x y : TermContext (SmallColor h)} {b : SmallColor h}
    (t : SmallExpressionLift p x b)
    (f : ∀ i, SmallExpressionLift p y (x.color i)) (hf : LiftedExpression.disjointUses f)
    (k : LiftedExpression.disjointUses (x := x.post SmallColor.minus) fun i => minusLiftedExpression
        (f i)) :
    minusLiftedExpression (t.bind f hf) = (minusLiftedExpression t).bind
      (fun i => minusLiftedExpression (f i)) k :=
  smallFamilyColor_ext (ExpressionFamily.ext fun r =>
    PhaseChange.minus.expression_sub (t.realization.expressionAt r)
      (fun i => (f i).realization.expressionAt r)
      (ExpressionFamily.disjointUses_at (LiftedExpression.disjointUses_played hf) r)
      (ExpressionFamily.disjointUses_at (LiftedExpression.disjointUses_played k) r))

def minusSmallFamilyColor (h : PhaseMode) :
    IndexedSubstitution.Map (SmallFamilyColor h) (SmallFamilyColor h) (𝟭 _) where
  send _ b := ⟨b.c.minus⟩
  map _ := {
    term t := minusLiftedExpression t
    support t := (minusSmallColor h).support t.term
    variable_eq x i := smallFamilyColor_ext (ExpressionFamily.ext fun _ =>
      PhaseChange.minus.expression_var (fun j => (x.color j).c.boundaryColor) i)
    substitution t f hf k := minusBind t f hf k
  }
  nat _ := rfl

def forgetSmallColor (h : PhaseMode) : SubstitutionMap (SmallColor.forget (h := h)) where
  term {x _} t := (forget h).term (x := x.post SmallColor.boundaryColor) t
  support {x _} t := (forget h).support (x := x.post SmallColor.boundaryColor) t
  variable_eq x := (forget h).variable_eq (x.post SmallColor.boundaryColor)
  substitution {x _ _} t := (forget h).substitution (x := x.post SmallColor.boundaryColor) t

private def forgetLiftedExpression {p : Topology.Prism} {x : TermContext (SmallColor h)}
    {b : SmallColor h} (t : SmallExpressionLift p x b) :
    SmallExpressionLift p (x.post SmallColor.forget) b.forget :=
  ⟨(forgetSmallColor h).term t.term, PhaseChange.forget.expressionFamily t.realization,
     congrArg PhaseChange.forget.placementClass t.realizes⟩

private lemma forgetBind {p : Topology.Prism} {x y : TermContext (SmallColor h)} {b : SmallColor h}
    (t : SmallExpressionLift p x b)
    (f : ∀ i, SmallExpressionLift p y (x.color i)) (hf : LiftedExpression.disjointUses f)
    (k : LiftedExpression.disjointUses (x := x.post SmallColor.forget)
        fun i => forgetLiftedExpression (f i)) :
    forgetLiftedExpression (t.bind f hf) = (forgetLiftedExpression t).bind
      (fun i => forgetLiftedExpression (f i)) k :=
  smallFamilyColor_ext (ExpressionFamily.ext fun r =>
    PhaseChange.forget.expression_sub (t.realization.expressionAt r)
      (fun i => (f i).realization.expressionAt r)
      (ExpressionFamily.disjointUses_at (LiftedExpression.disjointUses_played hf) r)
      (ExpressionFamily.disjointUses_at (LiftedExpression.disjointUses_played k) r))

def forgetSmallFamilyColor (h : PhaseMode) :
    IndexedSubstitution.Map (SmallFamilyColor h) (SmallFamilyColor .bare) (𝟭 _) where
  send _ b := ⟨b.c.forget⟩
  map _ := {
    term t := forgetLiftedExpression t
    support t := (forgetSmallColor h).support t.term
    variable_eq x i := smallFamilyColor_ext (ExpressionFamily.ext fun _ =>
      PhaseChange.forget.expression_var (fun j => (x.color j).c.boundaryColor) i)
    substitution t f hf k := forgetBind t f hf k
  }
  nat _ := rfl

abbrev inSmallFamilyColor (h : PhaseMode) :
    IndexedSubstitution.Map (SmallFamilyColor h) (FamilyColor h) (𝟭 _) :=
  PullbackColor.realizeSubstitutionMap _

lemma smallColor_minus (h : PhaseMode) :
    (minusSmallColor h).raw ⋙ (inSmallColor h).raw = (inSmallColor h).raw ⋙ (minus h).raw := rfl

lemma smallColor_forget (h : PhaseMode) :
    (forgetSmallColor h).raw ⋙ (inSmallColor .bare).raw = (inSmallColor h).raw ⋙ (forget h).raw :=
      rfl

lemma smallFamilyColor_minus (h : PhaseMode) :
    (minusSmallFamilyColor h).totalMap ⋙ (inSmallFamilyColor h).totalMap =
      (inSmallFamilyColor h).totalMap ⋙ (minusFamilyColor h).totalMap := rfl

lemma smallFamilyColor_forget (h : PhaseMode) :
    (forgetSmallFamilyColor h).totalMap ⋙ (inSmallFamilyColor .bare).totalMap =
      (inSmallFamilyColor h).totalMap ⋙ (forgetFamilyColor h).totalMap := rfl

lemma minusSmallColor_sq (h : PhaseMode) :
    (minusSmallColor h).raw ⋙ (minusSmallColor h).raw = 𝟭 _ :=
  (minusSmallColor h).square_raw SmallColor.minus_minus (fun _ _ t => PhaseChange.placementClass_sq
      t)

open _root_.CategoryTheory.Functor (assoc)

universe u v w u' v' w'

lemma faithful_extend
    {J : Type u} [Category.{u'} J] {K : Type v} [Category.{v'} K] {L : Type w} [Category.{w'} L]
    {F G : J ⥤ K}
    (h : ∀ j, F.obj j = G.obj j)
    (u : K ⥤ L) [u.Faithful] (e : F ⋙ u = G ⋙ u) : F = G := by
  refine CategoryTheory.Functor.ext h fun _ _ f => u.map_injective ?_
  rw [u.map_comp, eqToHom_map, u.map_comp, eqToHom_map]
  exact cast_map e f

lemma minusSmallFamilyColor_sq (h : PhaseMode) :
    (minusSmallFamilyColor h).totalMap ⋙ (minusSmallFamilyColor h).totalMap = 𝟭 _ := by
  have := smallFamilyColor_isEquivalence h
  refine faithful_extend (fun x => ?_) (inSmallFamilyColor h).totalMap ?_
  · exact congrArg (fun c : Fin x.fiber.len → SmallFamilyColor h x.base =>
      (⟨x.base, ⟨_, c⟩⟩ : TotalContext (SmallFamilyColor h)))
      (funext fun i => congrArg PullbackColor.mk (SmallColor.minus_minus _))
  · rw [assoc, smallFamilyColor_minus, ← assoc, smallFamilyColor_minus, assoc, minusFamilyColor_sq]
    rfl

lemma forget_minusSmallColor (h : PhaseMode) :
    (minusSmallColor h).raw ⋙ (forgetSmallColor h).raw =
      (forgetSmallColor h).raw ⋙ (minusSmallColor .bare).raw := by
  have := smallColor_isEquivalence .bare
  refine faithful_extend (fun _ => rfl) (inSmallColor .bare).raw ?_
  rw [assoc, smallColor_forget, ← assoc, smallColor_minus, assoc,
    forget_minus, assoc, smallColor_minus, ← assoc
    (forgetSmallColor h).raw, smallColor_forget, assoc]

lemma forget_minusSmallFamilyColor (h : PhaseMode) :
    (minusSmallFamilyColor h).totalMap ⋙ (forgetSmallFamilyColor h).totalMap =
      (forgetSmallFamilyColor h).totalMap ⋙ (minusSmallFamilyColor .bare).totalMap := by
  have := smallFamilyColor_isEquivalence .bare
  refine faithful_extend (fun _ => rfl) (inSmallFamilyColor .bare).totalMap ?_
  rw [assoc, smallFamilyColor_forget, ← assoc, smallFamilyColor_minus, assoc,
    forget_minusFamilyColor, assoc, smallFamilyColor_minus, ← assoc
    (forgetSmallFamilyColor h).totalMap, smallFamilyColor_forget, assoc]

end

end OAI.Geometry.Skein.Collar
