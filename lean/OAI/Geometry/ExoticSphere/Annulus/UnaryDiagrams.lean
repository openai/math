import OAI.Geometry.ExoticSphere.Annulus.BaseChangeSquare
import OAI.Geometry.Skein.Collar.ComparisonSpan

/-!
Obtain the square for base change from a diagram of unary placements and a comparison of the two
boundary actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.PlanarLines

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  Skein.Collar Skein.EnhancedSewing

lemma backExists {A B : MarkedDG} {f : A ⟶ B} (h : DKEquivalence f) :
    ∃ g : B ⟶ A, DKEquivalence g ∧ NaturallyIso (g ≫ f) (𝟙 B) ∧ NaturallyIso (f ≫ g) (𝟙 A) := by
  obtain ⟨g, p, v⟩ := h.lift (𝟙 B)
  refine ⟨_, h.of_comp_left (v.dk (dk_of_iso _)), NaturallyIso.via v.symm, ?_⟩
  have t := v.symm.pre f
  rw [← assoc, comp_id] at t
  obtain ⟨_, u, _⟩ := h.qff.comparison_lift (a := f ≫ g) (q := fun i => p⁻¹ (f.obj i)) (b := 𝟙 A) (by rw [id_comp]; exact t)
  exact NaturallyIso.via u

private lemma flip_sq {A B A' B' : MarkedDG}
    {f : A ⟶ B} {g : A' ⟶ B'}
    {u : A ⟶ A'} {v : B ⟶ B'}
    {i : B ⟶ A} {j : B' ⟶ A'}
    (hi : NaturallyIso (i ≫ f) (𝟙 B)) (hj : NaturallyIso (g ≫ j) (𝟙 A'))
    (sq : u ≫ g = f ≫ v) :
    NaturallyIso (v ≫ j) (i ≫ u) := by
  have t := hi.symm.post (v ≫ j)
  rw [id_comp, assoc, ←assoc f, ←sq, assoc u, ←assoc] at t
  have w := hj.pre (i ≫ u)
  rw [comp_id] at w
  exact t.trans w

variable {h : PhaseMode}
  {F : Skein.SpatialAlgebra.GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat}

abbrev actualCategory (F : Skein.SpatialAlgebra.GlobalDiagram h) (a : BoundaryColor h) :=
  (Skein.SpatialAlgebra.actual F a.background).indexed

abbrev printedCategory (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (a : BoundaryColor h) :=
  (E.obj ctx⟦a⟧).marked

abbrev printedObject (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) {a : BoundaryColor h}
    (x : ClosedExpression a) :
    (printedCategory E a).Obj :=
  E.closedTermValue x.erase

abbrev actualFunctor (F : Skein.SpatialAlgebra.GlobalDiagram h) {a b : BoundaryColor h}
    (t : UnaryExpression a b) :
    actualCategory F a ⟶ actualCategory F b :=
  strict (Skein.SpatialAlgebra.push F (Skein.PhasedTangle.phasedUnary t.uno))

abbrev printedFunctor (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    {a b : BoundaryColor h} (t : UnaryExpression a b) :
    printedCategory E a ⟶ printedCategory E b :=
  strict (E.map t.erased)

lemma exists_unaryComparisonFamily (S : ComparisonSpan F E) :
    ∃ f : (a : BoundaryColor h) → printedCategory E a ⟶ actualCategory F a,
      (∀ a, DKEquivalence (f a)) ∧
      (∀ {a b} (t : UnaryExpression a b), NaturallyIso (printedFunctor E t ≫ f b)
          (f a ≫ actualFunctor F t)) ∧
      (∀ {a} (x : ClosedExpression a), IsoObjects (actualCategory F a)
          ((f a).obj (printedObject E x)) (Skein.PhasedTangle.decoratedTangle x.wire)) := by
  choose w d u v using fun a => backExists ((dk_strict _).mpr (S.dk_toClasses a))
  refine ⟨fun a => w a ≫ strict (S.toGeometric a ≫ Skein.SpatialAlgebra.enterPhasedFiber F _),
    ?_, ?_, ?_⟩
  · intro a
    dsimp only
    erw [strict_comp (S.toGeometric a)]
    exact (d a).comp (((dk_strict _).mpr (S.dk_toGeometric a)).comp
      (dk_of_iso (MarkedDG.Q.map (Skein.SpatialAlgebra.enterPhasedFiber F a.site))))
  · intro a b t
    have k : NaturallyIso (printedFunctor E t ≫ w b) (w a ≫ strict (S.unaryMap t)) :=
      flip_sq (u a) (v b) (by
        unfold printedFunctor
        rw [← strict_comp, ← strict_comp, S.unaryMap_toClasses t])
    rw [← assoc, assoc (w a)]
    have l := k.post (strict (S.toGeometric b ≫ Skein.SpatialAlgebra.enterPhasedFiber F _))
    rw [assoc (w a), ← strict_comp, S.unaryMap_toGeometric_assoc,
        Skein.SpatialAlgebra.phasedUnary_enter, ← assoc (S.toGeometric a),
      strict_comp (S.toGeometric a ≫ Skein.SpatialAlgebra.enterPhasedFiber F a.site)] at l
    exact l
  · intro a x
    exact isoObjects (strict (S.toGeometric a ≫ Skein.SpatialAlgebra.enterPhasedFiber F _))
      ((v a).obj_iso x)

structure UnaryDiagram (h : PhaseMode) where
  A : BoundaryColor h
  X : BoundaryColor h
  Y : BoundaryColor h
  Z : BoundaryColor h
  s : UnaryExpression A X
  t : UnaryExpression A Y
  i : UnaryExpression X Z
  j : UnaryExpression Y Z
  x : ClosedExpression X
  y : ClosedExpression Y

structure DiagramMap (P Q : UnaryDiagram h) where
  act : UnaryExpression P.A Q.A
  east : UnaryExpression P.X Q.X
  west : UnaryExpression P.Y Q.Y
  stackHom : UnaryExpression P.Z Q.Z

structure DiagramRealization (h : PhaseMode) where
  onSite : BoundaryColor h → MarkedDG
  onLabel {a} : ClosedExpression a → (onSite a).Obj
  onPlacement {a b} : UnaryExpression a b → (onSite a ⟶ onSite b)

def diagramRealization (F : Skein.SpatialAlgebra.GlobalDiagram h) : DiagramRealization h where
  onSite := actualCategory F
  onLabel x := Skein.PhasedTangle.decoratedTangle x.wire
  onPlacement := actualFunctor F

def UnaryDiagram.exec (P : UnaryDiagram h) (k : DiagramRealization h) : ActionSquare where
  A := k.onSite P.A
  X := k.onSite P.X
  Y := k.onSite P.Y
  Z := k.onSite P.Z
  s := k.onPlacement P.s
  t := k.onPlacement P.t
  x := k.onLabel P.x
  y := k.onLabel P.y
  start := (k.onPlacement P.i).obj (k.onLabel P.x)
  stop := (k.onPlacement P.j).obj (k.onLabel P.y)

variable {P Q : UnaryDiagram h}

def DiagramMap.exec (r : DiagramMap P Q) (k : DiagramRealization h) :
    SquareMap (P.exec k) (Q.exec k) :=
  ⟨k.onPlacement r.act, k.onPlacement r.east, k.onPlacement r.west, k.onPlacement r.stackHom⟩

def UnaryDiagram.Valid (P : UnaryDiagram h) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) :=
  BeckChevalley (E.map P.s.erased) (E.map P.t.erased)
    (E.map P.i.erased) (E.map P.j.erased)

structure DiagramMap.Valid (r : DiagramMap P Q) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) :
    Prop where
  src : P.Valid E
  tgt : Q.Valid E
  s : E.map P.s.erased ≫ E.map r.east.erased =
      E.map r.act.erased ≫ E.map Q.s.erased
  t : E.map P.t.erased ≫ E.map r.west.erased =
      E.map r.act.erased ≫ E.map Q.t.erased
  i : E.map P.i.erased ≫ E.map r.stackHom.erased =
      E.map r.east.erased ≫ E.map Q.i.erased
  j : E.map P.j.erased ≫ E.map r.stackHom.erased =
      E.map r.west.erased ≫ E.map Q.j.erased
  x : (E.map r.east.erased).obj (printedObject E P.x) = printedObject E Q.x
  y : (E.map r.west.erased).obj (printedObject E P.y) = printedObject E Q.y

def UnaryDiagram.Valid.baseChangeSquare (v : P.Valid E) : BaseChangeSquare where
  A := E.obj ctx⟦P.A⟧
  X := E.obj ctx⟦P.X⟧
  Y := E.obj ctx⟦P.Y⟧
  Z := E.obj ctx⟦P.Z⟧
  s := E.map P.s.erased
  t := E.map P.t.erased
  i := E.map P.i.erased
  j := E.map P.j.erased
  x := printedObject E P.x
  y := printedObject E P.y
  bc := v

variable {r : DiagramMap P Q}

def DiagramMap.Valid.baseChangeMap (v : r.Valid E) :
    BaseChangeMap v.src.baseChangeSquare v.tgt.baseChangeSquare where
  act := E.map r.act.erased
  east := E.map r.east.erased
  west := E.map r.west.erased
  stackHom := E.map r.stackHom.erased
  s := v.s
  t := v.t
  i := v.i
  j := v.j
  x := v.x
  y := v.y

theorem DiagramMap.Valid.certificate [BarBaseChange] (S : ComparisonSpan F E) (v : r.Valid E) :
    PreservesCalibration (r.exec (diagramRealization F)) := by
  obtain ⟨f, d, g, m⟩ := exists_unaryComparisonFamily S
  let u (P : UnaryDiagram h) (w : P.Valid E) :
      SquareEquivalence w.baseChangeSquare.actionSquare (P.exec (diagramRealization F)) :=
    { act := f P.A
      east := f P.X
      west := f P.Y
      stackHom := f P.Z
      actDkEquivalence := d _
      eastFullyFaithful := (d _).qff
      westFullyFaithful := (d _).qff
      stackHomFullyFaithful := (d _).qff
      s := g P.s
      t := g P.t
      x := m P.x
      y := m P.y }
  refine v.baseChangeMap.preservesCalibration.move (u := u P v.src) (v := u Q v.tgt)
    ⟨g r.act, g r.east, g r.west, g r.stackHom, ?_, ?_⟩
  · exact ((g P.i).obj_iso _).trans (isoObjects (actualFunctor F P.i) (m P.x))
  · exact ((g P.j).obj_iso _).trans (isoObjects (actualFunctor F P.j) (m P.y))

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
