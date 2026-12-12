import OAI.CategoryTheory.DG.Coend
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.CategoryTheory.DG.TotalKernel.Diagonal

/-!
The trace formula for a joined Hom specifies an isomorphism compatible with the classes of marked
terms.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open Seam Seam.Color MonoidalCategory _root_.OAI.CategoryTheory.DG.DGCat

namespace Seam.NullaryArrow

def here {s : Seam.{u}} {p q : s.Node} (a : NullaryArrow p q) (r t : s.Node) :
    ActiveCat.mk ctx⟦bimodule r t⟧ ⟶ ActiveCat.mk ctx⟦arrow p q, bimodule r t⟧ :=
  contextHom⟦_, _ | a.toTerm _, .var _ 0⟧

end Seam.NullaryArrow

namespace BarGluing
open GrassmannH

section
variable {A B C : DG.DGCat}

def mapHomAt (s : A ⟶ B) {x y : A.Obj} {z w : B.Obj}
    (es : s.obj x = z) (et : s.obj y = w)
    (f : GrassmannHomH A x y) : GrassmannHomH B z w :=
  GrassmannH.arrow (DGCat.on s es et) f

def MapsHomTo (s : A ⟶ B) {x y : A.Obj} {z w : B.Obj}
    (f : GrassmannHomH A x y) (g : GrassmannHomH B z w) : Prop :=
  ∃ (es : s.obj x = z) (et : s.obj y = w), mapHomAt s es et f = g

def composeOver (s : A ⟶ C) (t : B ⟶ C) {x y : A.Obj} {z w : B.Obj}
    (e : s.obj y = t.obj z)
    (f : GrassmannHomH A x y) (g : GrassmannHomH B z w) :
    GrassmannHomH C (s.obj x) (t.obj w) :=
  GrassmannH.via t g ⋄ₕ mapHomAt s rfl e f

def tensorIdLeft (A : DG.DGCat) (a : A.Obj) {x y : B.Obj} (f : GrassmannHomH B x y) :
    GrassmannHomH (A ⊗ B) (a, x) (a, y) :=
  GrassmannH.pair (GrassmannH.ident A a) f

end

variable {s : Seam.{0}}

structure GluedHom (F : SplitDiagram (TermContext s.Color) DG.DGCat) (p q : s.Node) where
  x : (F.obj ctx⟦bimodule p p⟧).Obj
  y : (F.obj ctx⟦bimodule q q⟧).Obj
  insertSource : F.obj ctx⟦Color.arrow p q⟧ ⟶ F.obj ctx⟦Color.arrow p q, bimodule p p⟧
  insertTarget : F.obj ctx⟦Color.arrow p q⟧ ⟶ F.obj ctx⟦Color.arrow p q, bimodule q q⟧
  insertSource_split : insertSource ≫ F.splitPartition (.first _ _) = DGCat.rightPt _ x
  insertTarget_split : insertTarget ≫ F.splitPartition (.first _ _) = DGCat.rightPt _ y

namespace GluedHom
variable {F : SplitDiagram (TermContext s.Color) DG.DGCat} {p q : s.Node} (k : GluedHom F p q)
  {Z : DG.DGCat} (t : F.barDiagram ⟶ (const _).obj Z)

def rightAction : F.obj ctx⟦Color.arrow p q⟧ ⟶ F.obj ctx⟦bimodule p q⟧ :=
  k.insertSource ≫ F.act (right p p q)

def leftAction : F.obj ctx⟦Color.arrow p q⟧ ⟶ F.obj ctx⟦bimodule p q⟧ :=
  k.insertTarget ≫ F.act (left p q q)

/-- Coefficient bimodule. -/
def coefficients : DGModule (F.obj ctx⟦Color.arrow p q⟧ ⊗ opp.obj (F.obj ctx⟦Color.arrow p q⟧)) :=
  DGModule.restrict (k.leftAction ⊗ₘ opp.map k.rightAction) (TotalKernel.diagonal _)

/-- Joined Hom. -/
abbrev joinedHom : Cochain :=
  Z.homComplex ((SplitDiagram.leg t p).obj k.x) ((SplitDiagram.leg t q).obj k.y)

structure SpanFactorization where
  d : (F.obj ctx⟦Color.arrow p q, bimodule q p⟧).Obj
  f : GrassmannHomH _ k.x ((F.act (left p q p)).obj d)
  g : GrassmannHomH _ ((F.act (right q p q)).obj d) k.y

/-- Span entrance for x,y via common d. -/
def SpanFactorization.enter {k : GluedHom F p q} (u : k.SpanFactorization) :
    GrassmannH (k.joinedHom t) :=
  composeOver (SplitDiagram.leg t p) (SplitDiagram.leg t q) (obj_congr (F.balance t p q) u.d) u.f
    u.g

/-- Lifted formula input, f(x→a·m) and g(m·a→y) doubled up, equality of middle endpoint in
M(a·m·a). -/
structure TraceFactorization where
  a : (F.obj ctx⟦Color.arrow p q⟧).Obj
  up : (F.obj ctx⟦Color.arrow p q, bimodule p p⟧).Obj
  down : (F.obj ctx⟦Color.arrow p q, bimodule q q⟧).Obj
  middle : (F.act (right p p q)).obj up = (F.act (left p q q)).obj down
  f : GrassmannHomH _ (k.insertSource.obj a) up
  g : GrassmannHomH _ down (k.insertTarget.obj a)

def TraceFactorization.crossing {k : GluedHom F p q} (v : k.TraceFactorization) :
    GrassmannHomH (F.obj ctx⟦bimodule p q⟧) (k.rightAction.obj v.a) (k.leftAction.obj v.a) :=
  composeOver (F.act (right p p q)) (F.act (left p q q)) v.middle v.f v.g

def TraceFactorization.enter {k : GluedHom F p q} (v : k.TraceFactorization) :
    GrassmannH (derivedCoend k.coefficients) :=
  GrassmannH.map (derivedCoend.leg k.coefficients v.a) v.crossing

variable {k}

def Duplicates (u : k.SpanFactorization) (v : k.TraceFactorization) : Prop :=
  (∃ w : (F.obj ctx⟦Color.arrow p q, Color.arrow p q, bimodule q p⟧).Obj,
    (F.act (LR p q p q)).obj w = v.up ∧
    (F.act (RL p q p q)).obj w = v.down ∧
    (F.splitPartition (.second _ _ _)).obj w = (v.a, u.d) ∧
    (F.splitPartition (.first _ _)).obj w = (v.a,u.d)) ∧
  MapsHomTo (F.splitPartition (.first _ _)) v.f
    (tensorIdLeft (F.obj ctx⟦Color.arrow p q⟧) v.a u.f) ∧
  MapsHomTo (F.splitPartition (.first _ _)) v.g
    (tensorIdLeft (F.obj ctx⟦Color.arrow p q⟧) v.a u.g)

def FromGenerator (u : k.SpanFactorization) (v : k.TraceFactorization) : Prop :=
  ∃ (e : NullaryArrow p q) (m : (F.obj ctx⟦bimodule q p⟧).Obj),
    (F.act (e.here q p)).obj m = u.d ∧
    F.seamAction.generator e = v.a ∧
    MapsHomTo (F.act (e.here p p)) u.f v.f ∧
    MapsHomTo (F.act (e.here q q)) u.g v.g

variable (k)

structure TraceIso where
  homMap : Morita.CohomologyMap (k.joinedHom t) (derivedCoend k.coefficients)
  bijective : Function.Bijective homMap
  duplicated : ∀ (u : k.SpanFactorization) (v : k.TraceFactorization), Duplicates u v →
    GrassmannH.map homMap (u.enter t) = v.enter
  fromGenerator : ∀ (u : k.SpanFactorization) (v : k.TraceFactorization), FromGenerator u v →
    GrassmannH.map homMap (u.enter t) = v.enter

end GluedHom

class HasTraceFormula : Prop where
  exists_traceIso {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (r : F.Rigid)
      {Z : DG.DGCat} {t : F.barDiagram ⟶ (const _).obj Z}
      (c : IsHocolim (ho t)) {p q : s.Node} (k : GluedHom F p q) :
    Nonempty (k.TraceIso t)

end BarGluing

end

end OAI.CategoryTheory.DG
