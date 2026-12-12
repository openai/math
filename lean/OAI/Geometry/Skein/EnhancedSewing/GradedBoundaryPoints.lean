import OAI.CategoryTheory.DG.ShiftedBarComparison
import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
Doubled maps and pairings extend to graded boundary points.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.GrassmannH

variable {b : OpenManifold 2} {Y YL YR : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
  {h : PhaseMode} {p : PhasedPoints h b} {R : PhasedCategories}

namespace DoubleModule

variable {c : Gluing} {s : Manifold.Collars.OrientedCut Y M.neg M} (D : DoubleModule R c s h)
  (x : PhasedTangle (endAt M.neg p)) (y : PhasedTangle (endAt M p))

def doubleMapSp (a : (R.C (endAt M p)).grassmannHom (PhasedTangle.unminus x) y) :
    D.prism.grassmannH (c.join s p x y) () :=
  let F := R.unrev (endAt M p)
  (c.gluingFunctor R s p).evalGrassmannPullback D.prism
    ((D.eqv p).grassmannMap (GrassmannH.shift (-boundaryShift M p)
          (GrassmannH.map (F.column x y) a)))

lemma doubleMapEtch {a : (R.C (endAt M p)).grassmannHom (PhasedTangle.unminus x) y} {u}
    {t : Grassmann.Support} (ha : IsMonomial t a u) :
    IsMonomial t (D.doubleMapSp x y a) (D.doubleMap x y u) :=
  (((ha.map ((R.unrev (endAt M p)).column x y)).shift (-boundaryShift M p)).map
    (D.eqv p).cohomMap).map (c.glueMap s D.prism)

end DoubleModule

namespace SewnModule
open scoped symmDiff

variable {B : GluingAdjoints R} {s : CutTriple YL YR Y L M N}
  {H : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory h YL)}
    {K : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory h YR)}
  (J : SewnModule B s H K)
  (l : PhasedTangle (endAt L p)) (n : PhasedTangle (endAt N p)) (m : PhasedTangle (endAt M p))

def pairingSp
    (a : H.grassmannH (B.gluing.join s.left p l m) ())
    (b : K.grassmannH (B.gluing.join s.right p m.minus n) ()) :
    J.paste.grassmannH (B.gluing.join s.outside p l n) () :=
  (B.gluing.gluingFunctor R s.outside p).evalGrassmannPullback J.paste <|
    (J.bridge p).pairSp (k := m.minus)
      ((B.gluing.gluingFunctor R s.left p).intoGrassmannPullback H a)
      ((B.gluing.gluingFunctor R s.right p).intoGrassmannPullback K b)

lemma pairingEtch
    {a : H.grassmannH (B.gluing.join s.left p l m) ()} {u}
    {b : K.grassmannH (B.gluing.join s.right p m.minus n) ()} {v}
    {t w : Grassmann.Support} (ha : IsMonomial t a u) (hb : IsMonomial w b v)
    (e : Grassmann.wedgeSign t w = 1) :
    IsMonomial (t ∆ w) (J.pairingSp l n m a b) (J.pairing l n m u v) :=
  (IsMonomial.sendGrassmann (J.bridge p) (k := m.minus)
    (ha.map (B.gluing.out s.left H)) (hb.map (B.gluing.out s.right K)) e).map
    (B.gluing.glueMap s.outside J.paste)

end SewnModule

end

end OAI.Geometry.Skein.EnhancedSewing
