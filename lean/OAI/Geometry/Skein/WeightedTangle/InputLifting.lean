import OAI.CategoryTheory.DG.SingletonTransport
import OAI.Geometry.Skein.WeightedTangle.Realization.Naturality

/-!
Singleton projections index the input sites of a weighted tangle. Objects and arrows
at those sites lift to the input context, and the lifted arrows are determined by
their endpoints and their values at each input.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.WeightedTangle.Realization

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable (S : SectionSystem.{w} SiteContexts)

namespace Families
variable {t : Fin n → SiteFamily P}

abbrev val (e : S.LiftedObject (Families.inputContext t)) (i) :
    (S.dgFiber (Families.oneSite (t i))).Obj :=
  S.objectVal (S.push e (Families.slotAt t i))

abbrev arrowAt (s : S.LiftedArrow (Families.inputContext t)) (i) :
    BundledGrassmannHom (S.dgFiber (Families.oneSite (t i))) :=
  S.arrowVal (S.send s (Families.slotAt t i))

abbrev inputIndex (t : Fin n → SiteFamily P) (i : Fin n) :
    UnaryProjection (Families.inputContext t) :=
  ((bundleSites t).singleton i).over ((Grothendieck.strictOnSlots_fiberInclusion _
        _).preservesSlots)

lemma inputIndex_bijective (t : Fin n → SiteFamily P) : Bijective (Families.inputIndex t) :=
  (UnaryProjection.over_bijective _ _).comp ((bundleSites t).singleton_bijective)

lemma lift_inputs (t : Fin n → SiteFamily P) (e e' : S.LiftedObject (Families.inputContext t))
    (v : ∀ i, BundledGrassmannHom (S.dgFiber (Families.oneSite (t i))))
    (src : ∀ i, (v i).src = val S e i)
    (dst : ∀ i, (v i).dst = val S e' i) :
    ∃ s, S.src s = e ∧ S.dst s = e' ∧ ∀ i, arrowAt S s i = v i :=
  S.liftArrows_along (Families.inputIndex t) (Families.inputIndex_bijective t) e e' v src dst

end Families

abbrev inputIndex (t : ∀ i, Site (L i)) (i : Fin n) : UnaryProjection (inputContext t) :=
  Families.inputIndex _ i

lemma inputIndex_bijective (t : ∀ i, Site (L i)) : Bijective (inputIndex t) :=
  Families.inputIndex_bijective _

lemma enter (t : ∀ i, Site (L i)) (x : ∀ i, (categoryAt S (t i)).Obj) :
    ∃ e : S.LiftedObject (inputContext t), ∀ i, slotVal S e i = x i :=
  S.liftObjects_along (inputIndex t) (inputIndex_bijective t) x

lemma lift_inputs (t : ∀ i, Site (L i)) (e e' : S.LiftedObject (inputContext t))
    (v : ∀ i, BundledGrassmannHom (categoryAt S (t i)))
    (src : ∀ i, (v i).src = slotVal S e i)
    (dst : ∀ i, (v i).dst = slotVal S e' i) :
    ∃ s, S.src s = e ∧ S.dst s = e' ∧ ∀ i, slotHom S s i = v i :=
  S.liftArrows_along (inputIndex t) (inputIndex_bijective t) e e' v src dst

lemma morphism_ext {s u : S.LiftedArrow (inputContext t)}
    (l : S.src s = S.src u) (r : S.dst s = S.dst u)
    (h : ∀ i, slotHom S s i = slotHom S u i) :
    s = u := by
  refine S.liftedArrow_ext s u l r (fun p => ?_)
  obtain ⟨i, rfl⟩ := (inputIndex_bijective t).surjective p
  exact h i

lemma invertible_of_inputs (s : S.LiftedArrow (inputContext t))
    (p : ∀ i, Invertible (slotHom S s i))
    {y : SiteContexts} (f : inputContext t ⟶ y) :
    Invertible (S.arrowVal (S.send s f)) := by
  refine S.invertible_leg s (fun q => ?_) f
  obtain ⟨i, rfl⟩ := (inputIndex_bijective t).surjective q
  exact p i

end Geometry.Skein.WeightedTangle.Realization

end

end OAI
