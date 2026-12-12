import OAI.Geometry.Skein.EnhancedSewing.GradedBoundaryPoints
import OAI.Geometry.Skein.GradedPairing

/-!
Compatible linear and bilinear identities on envelopes descend to ordinary cohomology classes.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.GrassmannH
open OAI.Algebra.BigradedComplex BigradedDG
open scoped symmDiff

variable {X Y Z X' Y' Z' : Cochain}

structure CompatibleMap (X Y : Cochain) where
  onHomology : Morita.Cohomology X → Morita.Cohomology Y
  add (u v) : onHomology (u + v) = onHomology u + onHomology v
  onGrassmann : GrassmannH X → GrassmannH Y
  map_monomial {u s x} : IsMonomial s x u → IsMonomial s (onGrassmann x) (onHomology u)

structure CompatiblePairing (X Y Z : Cochain) where
  onHomology : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Z
  onGrassmann : GrassmannH X → GrassmannH Y → GrassmannH Z
  map_monomial {u v s t x y} : IsMonomial s x u → IsMonomial t y v → Grassmann.wedgeSign s t = 1 →
    IsMonomial (s ∆ t) (onGrassmann x y) (onHomology u v)

namespace CompatibleMap

def linear (f : Morita.CohomologyMap X Y) : CompatibleMap X Y where
  onHomology := f
  add := map_add f
  onGrassmann := map f
  map_monomial h := h.map f

lemma square
    (f : CompatibleMap X X') (g : CompatibleMap Y Y')
    (p : CompatibleMap X Y) (q : CompatibleMap X' Y')
    (e : ∀ x, g.onGrassmann (p.onGrassmann x) = q.onGrassmann (f.onGrassmann x))
    (u : Morita.Cohomology X) :
    g.onHomology (p.onHomology u) = q.onHomology (f.onHomology u) := by
  induction u using X.coh.cx.toGrading.induction with
  | A _ _ i j => rw [p.add, g.add, i, j, f.add, q.add]
  | H a u gr =>
    obtain ⟨_, x, h⟩ := monomial_exists (X := X) gr
    exact (g.map_monomial (p.map_monomial h)).monomial_eq (q.map_monomial (f.map_monomial h)) (e x)

end CompatibleMap

lemma CompatiblePairing.square
    (p : CompatiblePairing X Y Z) (q : CompatiblePairing X' Y' Z')
    (f : CompatibleMap X X') (g : CompatibleMap Y Y') (l : CompatibleMap Z Z')
    (e : ∀ x y, l.onGrassmann (p.onGrassmann x y) = q.onGrassmann (f.onGrassmann x)
        (g.onGrassmann y))
    (u : Morita.Cohomology X) (v : Morita.Cohomology Y) :
    l.onHomology (p.onHomology u v) = q.onHomology (f.onHomology u) (g.onHomology v) := by
  induction u using X.coh.cx.toGrading.induction with
  | A _ _ i j =>
    rw [_root_.map_add, LinearMap.add_apply, l.add, i, j, f.add, _root_.map_add,
        LinearMap.add_apply]
  | H a u gr =>
    induction v using Y.coh.cx.toGrading.induction with
    | A _ _ i j => rw [_root_.map_add,l.add,i,j,g.add,_root_.map_add]
    | H b v hv =>
      obtain ⟨_, _, x, y, h, k, s, -⟩ := wedgeSign_monomial (X := X) (Y := Y) gr hv

      exact (l.map_monomial (p.map_monomial h k s)).monomial_eq (q.map_monomial (f.map_monomial h)
          (g.map_monomial k) s) (e x y)

end CategoryTheory.DG.GrassmannH

namespace Geometry.Skein.EnhancedSewing
open Manifold.Gluing Manifold.Cutting OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH

variable {b : OpenManifold 2} {Y YL YR : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
  {h : PhaseMode} {p : PhasedPoints h b} {R : PhasedCategories}

def DoubleModule.gradedDoubleMap {c : Gluing} {s : Manifold.Collars.OrientedCut Y M.neg M}
    (D : DoubleModule R c s h)
    (x : PhasedTangle (endAt M.neg p)) (y : PhasedTangle (endAt M p)) :
    CompatibleMap ((R.C (endAt M p)).homComplex (PhasedTangle.unminus x) y)
      (D.prism.c (c.join s p x y) ()) where
  onHomology := D.doubleMap x y
  add u v := by simp only [← D.doubleMapLinear_apply, map_add]
  onGrassmann := D.doubleMapSp x y
  map_monomial := D.doubleMapEtch x y

def SewnModule.gradedPairing {B : GluingAdjoints R} {s : CutTriple YL YR Y L M N}
    {H : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory h YL)}
      {K : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory h YR)}
    (J : SewnModule B s H K)
    (l : PhasedTangle (endAt L p)) (n : PhasedTangle (endAt N p)) (m : PhasedTangle (endAt M p)) :
    CompatiblePairing (H.c (B.gluing.join s.left p l m) ())
      (K.c (B.gluing.join s.right p m.minus n) ())
      (J.paste.c (B.gluing.join s.outside p l n) ()) where
  onHomology := J.pairingLinear l n m
  onGrassmann := J.pairingSp l n m
  map_monomial hu hv e := J.pairingEtch l n m hu hv e

end Geometry.Skein.EnhancedSewing

end

end OAI
