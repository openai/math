import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
Comparison maps intertwine the two actions on the shifted bimodule used for gluing.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

section Algebra

variable {U V X : Type} {A : Morita.IndexedCategory U} {B : Morita.IndexedCategory V}
  {C : Morita.IndexedCategory X}
    {i i' : U} {j j' : V} {r s : Degree}

namespace CategoryTheory.BigradedDG.Morita.Bimodule

variable (m : Morita.Bimodule (A ⊠ B) C) (k : X)

lemma split_leftAction (f : A.cohomHom i i') (x : (m.split k).cohomology i j) :
    f ▷ x = m.leftAction (i := (i, j)) (i' := (i', j)) (j := k) (crossProduct f (B.one j)) x := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj f
  obtain ⟨_, _, rfl⟩ := ((m.split k).c ..).surj x
  rfl

lemma split_rightAction {f : B.cohomHom j j'} {x : (m.split k).cohomology i j}
    (hf : Homogeneous r f) (hx : Homogeneous s x) :
    x ◁ opposite B f =
      koszulSign r s • m.leftAction (i := (i, j)) (i' := (i, j')) (j := k)
        (crossProduct (A.one i) f) x := by
  refine (((m.resL (A.rightFactor B i)).pairLeft j j' k).braided_H hf hx).trans
    (congrArg (koszulSign r s • ·) ?_)
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj f
  obtain ⟨_, _, rfl⟩ := ((m.split k).c ..).surj x
  rfl

end CategoryTheory.BigradedDG.Morita.Bimodule

namespace CategoryTheory.BigradedDG.Morita.QuasiFunctor

variable {pair : U × V → X} (a : QuasiFunctor (A ⊠ B) C pair) (h : Morita.LeftModule C)

lemma pull_leftAction {f : U → V} (a : QuasiFunctor A B f) (q : Morita.Bimodule B C) {k}
    (g : A.cohomHom i i') (x : q.cohomology (f i) k) :
    a.pull q (a.mapCohomology g ▷ x) = g ▷ a.pull q x := by
  rw [pull_eq, pull_eq, barPairing_leftAction, ← barPairing_balance, lift_mark]

lemma intoPullback_leftAction (f : A.cohomHom i i') (x : h.cohomology (pair (i, j)) ()) :
    a.intoPullback h (a.mapCohomology₂ f (B.one j) ▷ x) = f ▷ a.intoPullback h x := by
  refine (a.pull_leftAction (i := (i, j)) (i' := (i', j)) h (crossProduct f (B.one j)) x).trans ?_
  exact ((a.bimodule ⊚ h).split_leftAction () f (a.intoPullback h x)).symm

lemma intoPullback_rightAction {f : B.cohomHom j j'} {x : h.cohomology (pair (i, j)) ()}
    (hf : Homogeneous r f) (hx : Homogeneous s x) :
    a.intoPullback h (a.mapCohomology₂ (A.one i) f ▷ x) = koszulSign r s •
      (a.intoPullback h x ◁ opposite B f) := by
  refine (a.pull_leftAction (i := (i, j)) (i' := (i, j')) h (crossProduct (A.one i) f) x).trans ?_
  refine Eq.symm ((congrArg (koszulSign r s • ·) ((a.bimodule ⊚ h).split_rightAction (i := i) ()
    hf ((a.intoPullback h).map_degree hx))).trans ?_)
  rw [smul_smul, koszulSign_sq, one_smul]
  rfl

lemma evalPullback_leftAction (f : A.cohomHom i i') (x : (a.pullbackBimodule h).cohomology i j) :
    a.evalPullback h (f ▷ x) = a.mapCohomology₂ f (B.one j) ▷ a.evalPullback h x := by
  apply (a.intoPullback_bij h).injective
  rw [intoPullback_evalPullback, intoPullback_leftAction, intoPullback_evalPullback]

lemma evalPullback_rightAction {f : B.cohomHom j j'} {x : (a.pullbackBimodule h).cohomology i j}
    (hf : Homogeneous r f) (hx : Homogeneous s x) :
    a.evalPullback h (x ◁ opposite B f) = koszulSign r s • (a.mapCohomology₂
        (A.one i) f ▷ a.evalPullback h x) := by
  apply (a.intoPullback_bij h).injective
  rw [intoPullback_evalPullback, map_smul, intoPullback_rightAction _ _ hf
      ((a.evalPullback h).map_degree hx),
    intoPullback_evalPullback, smul_smul, koszulSign_sq, one_smul]

end CategoryTheory.BigradedDG.Morita.QuasiFunctor
end Algebra

namespace Geometry.Skein.EnhancedSewing
open TangleCategory Manifold.Gluing Manifold.Cutting

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {L M : Manifold.Collars.OrientedBody b} {h : PhaseMode}
  {R : PhasedCategories} {p : PhasedPoints h b} {r s : Degree}

namespace Gluing

variable (c : Gluing) (w : Manifold.Collars.OrientedCut Y L M)
  (H : Morita.LeftModule (R.closedCategory h Y))
    {i i' : PhasedTangle (endAt L p)} {j j' : PhasedTangle (endAt M p)}

lemma out_lact (f : (R.C (endAt L p)).cohomHom i i') (x : H.cohomology (c.join w p i j) ()) :
    c.out w H ((c.gluingFunctor R w p).mapCohomology₂ f ((R.C _).one j) ▷ x) = f ▷ c.out w H x :=
  (c.gluingFunctor R w p).intoPullback_leftAction H f x

end Gluing

end Geometry.Skein.EnhancedSewing

namespace CategoryTheory.BigradedDG.Morita.PairingComparison

variable {U V X : Type} {A : IndexedCategory U} {B : IndexedCategory V} {C : IndexedCategory X}
  {i i' : U} {j j' : V} {r s : Degree} {t : ℤ}
  {pair : U × V → X} {u : U → V}

def comparison (a : QuasiFunctor (A ⊠ B) C pair) (h : Morita.LeftModule C)
    (z : QuasiFunctor A B.op u) (e : DerivedEquivalence (z.bimodule.shiftQ t)
        (a.pullbackBimodule h)) (i : U) (j : V) :
    B.cohomHom (u i) j →ₗ[ℂ] h.cohomology (pair (i, j)) () where
  toFun f := a.evalPullback h (e.cohomMap (z.bimodule.shiftQClass t (z.column i j f)))
  map_add' f g := by
    have q (x y : z.bimodule.cohomology i j) :
        z.bimodule.shiftQClass t (x + y) = z.bimodule.shiftQClass t x +
          z.bimodule.shiftQClass t y := rfl
    rw [map_add, q, map_add, map_add]
  map_smul' r f := by
    have q (x : z.bimodule.cohomology i j) :
        z.bimodule.shiftQClass t (r • x) = r • z.bimodule.shiftQClass t x := rfl
    rw [map_smul, q, map_smul, map_smul]; rfl

variable (a : QuasiFunctor (A ⊠ B) C pair) (h : Morita.LeftModule C)
    (z : QuasiFunctor A B.op u) (e : DerivedEquivalence (z.bimodule.shiftQ t)
        (a.pullbackBimodule h))

lemma comparison_def (f : B.cohomHom (u i) j) :
    comparison a h z e i j f = a.evalPullback h (e.cohomMap (z.bimodule.shiftQClass t
          (z.column i j f))) := rfl

lemma comparison_degree {f : B.cohomHom (u i) j} (hf : Homogeneous r f) :
    Homogeneous (r + (0, t)) (comparison a h z e i j f) := by
  rw [comparison_def]
  exact (a.evalPullback h).map_degree (e.cohomMap.map_degree
      (((z.column i j).map_degree hf).quantumShift t))

def unop (A : IndexedCategory U) {i i' : U} (f : A.op.cohomHom i i') : A.cohomHom i' i := f

lemma shift_leftAction (m : Morita.Bimodule A B) (t : ℤ) (g : A.cohomHom i i')
    (x : m.cohomology i j) :
    m.shiftQClass t (g ▷ x) = g ▷ m.shiftQClass t x := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj g
  obtain ⟨_, _, rfl⟩ := (m.c ..).surj x
  rfl

lemma shift_rightAction (m : Morita.Bimodule A B) (t : ℤ) (x : m.cohomology i j)
    (g : B.cohomHom j' j) :
    m.shiftQClass t (x ◁ g) = m.shiftQClass t x ◁ g := by
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj g
  obtain ⟨_, _, rfl⟩ := (m.c ..).surj x
  rfl

lemma column_eq (z : QuasiFunctor A B u) (f : B.cohomHom j (u i)) :
    z.column i j f = z.mark i ◁ f := rfl

lemma comparison_left_op (g : A.cohomHom i i') (f : B.op.cohomHom j (u i)) :
    comparison a h z e i' j (unop B (z.mapCohomology g ⋄ f)) =
      a.mapCohomology₂ g (B.one j) ▷ comparison a h z e i j (unop B f) := by
  rw [comparison_def, comparison_def, ← a.evalPullback_leftAction, ← e.leftAction]
  rw [← shift_leftAction, column_eq, column_eq]
  unfold unop
  rw [← rightAction_assoc, z.lift_mark, actions_commute]

lemma comparison_left {g : A.cohomHom i i'} {f : B.cohomHom (u i) j}
    (hg : Homogeneous r g) (hf : Homogeneous s f) :
    a.mapCohomology₂ g (B.one j) ▷ comparison a h z e i j f =
      koszulSign s r • comparison a h z e i' j (f ⋄ unop B (z.mapCohomology g)) := by
  rw [← map_smul]
  refine (comparison_left_op a h z e g (opposite B f)).symm.trans
    (congrArg (comparison a h z e i' j) ?_)
  exact Pairing.braided_H (B.compPair _ _ _) hf (z.mapCohomology.map_degree hg)

lemma comparison_right {g : B.cohomHom j j'} {f : B.cohomHom (u i) j}
    (hg : Homogeneous r g) (hf : Homogeneous s f) :
    a.mapCohomology₂ (A.one i) g ▷ comparison a h z e i j f =
      comparison a h z e i j' (g ⋄ f) := by
  have q : comparison a h z e i j' (unop B (opposite B f ⋄ opposite B g)) =
      koszulSign r s • comparison a h z e i j' (g ⋄ f) := by
    rw [← map_smul]
    exact congrArg (comparison a h z e i j') (Pairing.braided_H (B.compPair _ _ _) hg hf)
  refine smul_right_injective _ (show koszulSign r s ≠ 0 from ?_) ?_
  · intro h
    have := koszulSign_sq r s
    simp [h] at this
  beta_reduce
  rw [← q, comparison_def, comparison_def]
  have he := e.cohomMap.map_degree (((z.column i j).map_degree hf).quantumShift t)
  have hw := a.evalPullback_rightAction h hg he
  rw [show koszulSign r (s + (0, t)) = koszulSign r s by simp [koszulSign]] at hw
  rw [← hw, ← e.rightAction, ← shift_rightAction, column_eq, column_eq]
  change _ = a.evalPullback h (e.cohomMap (z.bimodule.shiftQClass t
        (z.mark i ◁ (opposite B f ⋄ opposite B g))))
  rw [← rightAction_assoc]
  rfl

end CategoryTheory.BigradedDG.Morita.PairingComparison

namespace Geometry.Skein.EnhancedSewing.DoubleModule
open TangleCategory Manifold.Gluing Manifold.Cutting
  OAI.CategoryTheory.BigradedDG.Morita.PairingComparison

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.OrientedBody b} {h : PhaseMode}
  {R : PhasedCategories} {p : PhasedPoints h b} {r s : Degree}
  {c : Gluing} {w : Manifold.Collars.OrientedCut Y M.neg M} (d : DoubleModule R c w h)
  {i i' : PhasedTangle (endAt M.neg p)} {j j' : PhasedTangle (endAt M p)}

attribute [local irreducible] PhasedCategories.unrev

def doubleMapLinear (i : PhasedTangle (endAt M.neg p)) (j : PhasedTangle (endAt M p)) :
    (R.C (endAt M p)).cohomHom (PhasedTangle.unminus i) j →ₗ[ℂ] d.prism.cohomology (c.join w p i j)
      () :=
  comparison (c.gluingFunctor R w p) d.prism (R.unrev (endAt M p)) (d.eqv p) i j

lemma doubleMapLinear_apply (f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus i) j) :
    d.doubleMapLinear i j f = d.doubleMap i j f :=
  comparison_def (c.gluingFunctor R w p) d.prism (R.unrev (endAt M p)) (d.eqv p) f

lemma gr_doubleMap {f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus i) j}
    (hf : Morita.Homogeneous s f) :
    Morita.Homogeneous (s + (0, -boundaryShift M p)) (d.doubleMap i j f) := by
  rw [← doubleMapLinear_apply]
  exact comparison_degree (c.gluingFunctor R w p) d.prism (R.unrev (endAt M p)) (d.eqv p) hf

lemma left_doubleMap {g : (R.C (endAt M.neg p)).cohomHom i i'}
    {f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus i) j}
    (hg : Morita.Homogeneous r g) (hf : Morita.Homogeneous s f) :
    (c.gluingFunctor R w p).mapCohomology₂ g ((R.C _).one j) ▷ d.doubleMap i j f =
      koszulSign s r • d.doubleMap i' j (f ⋄ unop _ ((R.unrev (endAt M p)).mapCohomology g)) := by
  rw [← doubleMapLinear_apply, ← doubleMapLinear_apply]
  exact comparison_left (c.gluingFunctor R w p) d.prism (R.unrev (endAt M p)) (d.eqv p) hg hf

lemma right_doubleMap {g : (R.C (endAt M p)).cohomHom j j'}
    {f : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus i) j}
    (hg : Morita.Homogeneous r g) (hf : Morita.Homogeneous s f) :
    (c.gluingFunctor R w p).mapCohomology₂ ((R.C _).one i) g ▷ d.doubleMap i j f =
      d.doubleMap i j' (g ⋄ f) := by
  rw [← doubleMapLinear_apply, ← doubleMapLinear_apply]
  exact comparison_right (c.gluingFunctor R w p) d.prism (R.unrev (endAt M p)) (d.eqv p) hg hf

end Geometry.Skein.EnhancedSewing.DoubleModule

end

end OAI
