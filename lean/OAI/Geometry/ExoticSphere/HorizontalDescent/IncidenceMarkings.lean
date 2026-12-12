import OAI.CategoryTheory.HorizontalBar.ModuleFactorization

/-!
Markings identify the four sides of a derived square with the maps of a pants
chart. Transport along them gives a factorization of the comparison map.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

variable {A B C D A' B' C' D' : CategoryTheory.HorizontalBar.BarAlgebra}
variable {X Y Z W X' Y' Z' W' : CategoryTheory.BigradedDG.Morita.DGAlgebra}
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.ExoticSphere.JetBounds
  OAI.Geometry.ExoticSphere.AxisComparison OAI.CategoryTheory.DG.DerivedBimodule
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.tensorFamily
  Morita.tensorMapFamily Morita.includeFactor
open OAI.CategoryTheory.HorizontalBar.BimoduleClass

variable {P Q P' Q' : ArrowDiagram Morita.DGAlgebra}
variable {E : Morita.DGAlgebra} {I : Type} [Fintype I]
    {r : SlotEstimate E} {Ω : Set (Morita.PolynomialRing I)}
      {u : Morita.JetLocalization r.generators Ω}
    {legs : I → Morita.AlgebraMorphism E Z} {t : PantsChart r u legs}

structure Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings (t : PantsChart r u legs)
    (s : DerivedHom P Q) where
  topLeft : CategoryTheory.HorizontalBar.Marking (P.obj 0) (Morita.tensorPower r.classical I)
  topRight : CategoryTheory.HorizontalBar.Marking (P.obj 1) (Morita.tensorPower E I)
  bottomLeft : CategoryTheory.HorizontalBar.Marking (Q.obj 0) t.coefficientRing
  bottomRight : CategoryTheory.HorizontalBar.Marking (Q.obj 1) Z
  top : Represents (CategoryTheory.HorizontalBar.rebase topLeft topRight (ho P.run)) (Morita.tensorPowerMap I r.comparison)
  bottom : Represents (CategoryTheory.HorizontalBar.rebase bottomLeft bottomRight (ho Q.run)) t.comparison
  left : Represents (CategoryTheory.HorizontalBar.rebase topLeft bottomLeft (hoEval 0 s)) t.collars
  right : Represents (CategoryTheory.HorizontalBar.rebase topRight bottomRight (hoEval 1 s)) t.actual

namespace Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings

def pre {s : DerivedHom P Q} {s' : DerivedHom P' Q'} (p : IncidenceMarkings t s')
    (e : ArrowIso s s') : IncidenceMarkings t s where
  topLeft := (CategoryTheory.HorizontalBar.endpointMarking e.left 0).trans p.topLeft
  topRight := (CategoryTheory.HorizontalBar.endpointMarking e.left 1).trans p.topRight
  bottomLeft := (CategoryTheory.HorizontalBar.endpointMarking e.right 0).trans p.bottomLeft
  bottomRight := (CategoryTheory.HorizontalBar.endpointMarking e.right 1).trans p.bottomRight
  top := by
    rw [CategoryTheory.HorizontalBar.rebase.of_square (g := ho P'.run) _ _ _ _
        (ArrowDiagram.commHo e.left.hom)]
    exact p.top
  bottom := by
    rw [CategoryTheory.HorizontalBar.rebase.of_square (g := ho Q'.run) _ _ _ _
        (ArrowDiagram.commHo e.right.hom)]
    exact p.bottom
  left := by
    rw [CategoryTheory.HorizontalBar.rebase.of_square (g := hoEval 0 s') _ _
        (CategoryTheory.HorizontalBar.endpointMarking e.left 0)
        (CategoryTheory.HorizontalBar.endpointMarking e.right 0) (e.evalIso 0).comm]
    exact p.left
  right := by
    rw [CategoryTheory.HorizontalBar.rebase.of_square (g := hoEval 1 s') _ _
        (CategoryTheory.HorizontalBar.endpointMarking e.left 1)
        (CategoryTheory.HorizontalBar.endpointMarking e.right 1) (e.evalIso 1).comm]
    exact p.right

variable {m : CategoryTheory.HorizontalBar.BaseChangeFactorization}
  (p : IncidenceMarkings t (ho m.square))

def firstMap : DerivedHom t.coefficientRing m.middle :=
  CategoryTheory.HorizontalBar.rebase p.bottomLeft (.refl _) (ho m.first)

def topToMiddle : DerivedHom (Morita.tensorPower E I) m.middle :=
  CategoryTheory.HorizontalBar.rebase p.topRight (.refl _) (ho (m.lift.app 1))

def secondMap : DerivedHom m.middle Z :=
  CategoryTheory.HorizontalBar.rebase (.refl _) p.bottomRight (ho m.second)

lemma left_lift :
    Represents (CategoryTheory.HorizontalBar.rebase p.topLeft p.bottomLeft (ho (m.lift.app 0)))
      t.collars := by
  have h := p.left
  rw [hoEval_ho] at h
  change Represents (CategoryTheory.HorizontalBar.rebase _ _ (ho (m.lift.app 0 ≫ 𝟙 _))) _ at h
  rwa [comp_id] at h

lemma firstMap_via :
    Represents (p.firstMap ≫ p.secondMap) t.comparison := by
  rw [firstMap, secondMap, CategoryTheory.HorizontalBar.rebase.seq, ←ho_comp, m.fac]
  exact p.bottom

lemma topToMiddle_acts :
    Represents (p.topToMiddle ≫ p.secondMap) t.actual := by
  rw [topToMiddle, secondMap, CategoryTheory.HorizontalBar.rebase.seq, ←ho_comp]
  have h := p.right
  rw [hoEval_ho] at h
  exact h

variable [HasCofModel Morita.DGAlgebra]

def ascent : EnhancedComparison t where
  enhancedAlgebra := m.middle
  enhance := representative p.firstMap
  slot := representative p.topToMiddle
  comparison := representative p.secondMap
  baseChange := (CategoryTheory.HorizontalBar.rebase.bc p.topLeft p.topRight p.bottomLeft (.refl _) (DerivedBaseChange.strict m.bc)).quasiFunctor_square
    p.top p.left_lift (.representative _) (.representative _)
  via := ((Represents.representative _).comp (.representative _)).path p.firstMap_via
  acts := ((Represents.representative _).comp (.representative _)).path p.topToMiddle_acts

def markedFactorization {s : DerivedHom P Q} (k : IncidenceMarkings t s)
    (e : ArrowIso (ho m.square) s) :
    CategoryTheory.HorizontalBar.MarkedFactorization s k.bottomLeft k.bottomRight
      ((k.pre e).ascent.enhance) ((k.pre e).ascent.comparison) where
  factorization := m
  side := e
  marking := .refl _
  denotes_first := by
    rw [←assoc]
    exact Represents.representative (k.pre e).firstMap
  denotes_second := Represents.representative (k.pre e).secondMap

end Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

lemma Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings.ascends
    {m : CategoryTheory.HorizontalBar.BaseChangeFactorization}
      (p : Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings t (ho m.square))
    {a : DerivedHom A A'} {b : DerivedHom B B'}
    {r : CategoryTheory.HorizontalBar.BimoduleClass A B (m.target.obj 0)}
      {v : CategoryTheory.HorizontalBar.BimoduleClass A' B' (m.target.obj 1)}
    (c : CategoryTheory.HorizontalBar.FactorsThroughExtension a b r v (ho m.first) (ho m.second)) :
    CategoryTheory.HorizontalBar.FactorsThroughExtension a b (r.rename p.bottomLeft)
      (v.rename p.bottomRight) p.firstMap p.secondMap :=
  c.change _ (.refl _) _ (CategoryTheory.HorizontalBar.rebase.enter ..).symm
    (CategoryTheory.HorizontalBar.rebase.enter ..).symm

lemma Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings.factorsThroughExtension
    {s : DerivedHom P Q} {a : DerivedHom A A'} {b : DerivedHom B B'}
    {r : CategoryTheory.HorizontalBar.BimoduleClass A B (Q.obj 0)}
      {v : CategoryTheory.HorizontalBar.BimoduleClass A' B' (Q.obj 1)}
    (h : CategoryTheory.HorizontalBar.ModuleFactorization s a b r v)
    (k : Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings t s) :
    CategoryTheory.HorizontalBar.FactorsThroughExtension a b (r.rename k.bottomLeft)
      (v.rename k.bottomRight)
      (k.pre h.side).firstMap (k.pre h.side).secondMap := by
  have e : CategoryTheory.HorizontalBar.FactorsThroughExtension a b
      (h.lower.rename ((CategoryTheory.HorizontalBar.endpointMarking h.side.right 0).trans k.bottomLeft))
      (h.upper.rename ((CategoryTheory.HorizontalBar.endpointMarking h.side.right 1).trans k.bottomRight)) _ _ :=
    (k.pre h.side).ascends h.factorsThroughExtension
  rwa [←rename_rename, h.source_eq, ←rename_rename, h.target_eq] at e

end

end OAI
