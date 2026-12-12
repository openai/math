import OAI.Geometry.ExoticSphere.Detection.SlotWindows
import OAI.Geometry.ExoticSphere.Width.EasternBaseChange

/-!
Central modes on matched boundary loops are compared with the slot actions and their width bounds.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.Sweep OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.ExoticSphere.AnnularWords

variable {K : Geometry.Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
  (s : Geometry.ExoticSphere.Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)
set_option genInjectivity false

namespace Geometry.ExoticSphere.Sweep

abbrev BoundaryMarkings (r : HeightSplitting) := PhasedPoints PhaseMode.lifted r.matchPiece.bd

variable (j : BoundaryMarkings r)

section
variable (R)

/-- Polarity as in P ⊚ Q. -/
abbrev band := (R.C (endAt r.matchPiece.toCollaredPiece.cell j)).op

abbrev port := (R.C (endAt r.polygon.rightExteriorPiece.toCollaredPiece.cell j)).op

abbrev face := R.C (endAt r.polygon.leftExteriorPiece.toCollaredPiece.cell j)

end

include s

def westBimodule (h : Morita.LeftModule (R.C (boundarySite .lifted r.barPiece))) :
    Morita.Bimodule (face R j) (band R j) :=
  s.sewing.gluing.restrictModule (s.polygonGluing r).left j h

def eastBimodule (h : Morita.LeftModule (R.C (boundarySite .lifted r.capPiece))) :
    Morita.Bimodule (band R j) (port R j) :=
  (s.sewing.rightAdjoint _).bimodule ⊚ s.sewing.gluing.restrictModule (s.polygonGluing r).right j h

def polygonBimodule (h : Morita.LeftModule (R.C r.negativeBoundary)) :
    Morita.Bimodule (face R j) (port R j) :=
  s.sewing.gluing.restrictModule (s.polygonGluing r).outside j h

variable {M : Models} {rail : CylinderOps}

structure MatchingOperators (T : SweepSystem R rail M)
    (w : Slot → TorusCollar M r.positiveBoundary) where
  matchingModes (p : BoundaryMarkings r) : CentralModes (band R p)
  slotMode (p : BoundaryMarkings r) (z : Slot) (n : ℤ) : Morita.EvenCentralFamily (port R p) (Morita.denominatorDegree n)
  matching (p h y) :
    Matches (matchingModes p) (eastBimodule s p h) y
  slot (p h z n t x y)
    (u : capIndex t = slotCap z)
    (a : (eastBimodule s p h).cohomology x y) :
      (matchingModes p (t, n)).val x ▷ a = a ◁ (slotMode p z n).val y
  reflect (h : Morita.LeftModule (R.C r.negativeBoundary))
    (local_test : ∀ (p : BoundaryMarkings r) z n, 0 < n → ∀ x y,
      Morita.LocallyNilpotent ((polygonBimodule s p h).rightEndAction x ((slotMode p z n).val y))) :
    NilpotentPositiveModes T w ((s.reverseBoundary r).pullRight h)

end Geometry.ExoticSphere.Sweep

variable {I J L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory L}

abbrev CategoryTheory.BigradedDG.Morita.Bimodule.row (P : Morita.Bimodule A B) (i : I) :
    Morita.RightModule B :=
  P.resL (A.scalar i)

lemma CategoryTheory.BigradedDG.Morita.Bimodule.shiftQClass_cl (P : Morita.Bimodule A C)
    (i l t) x hx :
    P.shiftQClass t ((P.c i l).cl x hx) = ((P.shiftQ t).c i l).cl x hx := rfl

lemma CategoryTheory.BigradedDG.Morita.Bimodule.shiftQClass_action (P : Morita.Bimodule A C)
    {i l l'} (t) (x : P.cohomology i l)
    (v : C.cohomHom l' l) :
    P.shiftQClass t (x ◁ v) = P.shiftQClass t x ◁ v := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨_, _, rfl⟩ := (C.homComplex ..).surj v
  simp only [Morita.Bimodule.rightAction, shiftQClass_cl, Pairing.H_cl]
  rfl

lemma CategoryTheory.BigradedDG.Morita.locallyNilpotent_shift (t) (P : Morita.Bimodule A C) (i : I)
    {l : L} (v : C.cohomHom l l)
    (h : Morita.LocallyNilpotent (P.rightEndAction i v)) :
    Morita.LocallyNilpotent ((P.shiftQ t).rightEndAction i v) := by
  have acts :
      Function.Semiconj (P.shiftQClass t) (P.rightEndAction i v)
        ((P.shiftQ t).rightEndAction i v) :=
    fun x => P.shiftQClass_action t x v
  intro x
  change ∃ n, ((P.shiftQ t).rightEndAction i v)^[n] (P.shiftQClass t x) = P.shiftQClass t 0
  obtain ⟨n, hn⟩ := h x
  exact ⟨n, (acts.iterate_right n x).symm.trans (congrArg _ hn)⟩

set_option maxHeartbeats 400000 in
lemma CategoryTheory.BigradedDG.Morita.locallyNilpotent_of_row (P : Morita.Bimodule A B)
    (Q : Morita.Bimodule B C) i {l : L} (v : C.cohomHom l l)
    (h : Morita.LocallyNilpotent ((P.row i ⊚ Q).rightEndAction () v)) :
    Morita.LocallyNilpotent ((P ⊚ Q).rightEndAction i v) := h

theorem CategoryTheory.BigradedDG.Morita.locallyNilpotent_of_shiftedEquivalence {t : ℤ}
    {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {H : Morita.Bimodule A C}
    (e : Morita.DerivedEquivalence ((P ⊚ Q).shiftQ t) H)
    (i : I) {l : L} (v : C.cohomHom l l)
    (h : Morita.LocallyNilpotent ((P.row i ⊚ Q).rightEndAction () v)) :
    Morita.LocallyNilpotent (H.rightEndAction i v) := by
  have nil : Morita.LocallyNilpotent (((P ⊚ Q).shiftQ t).rightEndAction i v) :=
    Morita.locallyNilpotent_shift _ _ _ _ (Morita.locallyNilpotent_of_row P Q i v h)
  have acts :
      Function.Semiconj e.cohomMap (((P ⊚ Q).shiftQ t).rightEndAction i v) (H.rightEndAction i v) :=
    fun x => e.rightAction x v
  intro y
  obtain ⟨x, rfl⟩ := (e.bijective _ _).surjective y
  obtain ⟨n, a⟩ := nil x
  refine ⟨n, ?_⟩
  rw [← acts.iterate_right n x, a, map_zero]

namespace Geometry.ExoticSphere.Width.PageLocalization
variable {s e}
variable {M : Models} {rail : CylinderOps} {T : SweepSystem R rail M}
variable {w : Slot → TorusCollar M r.positiveBoundary}
variable {σ : PageRows R e} (β : PageLocalization s e σ) (χ : MatchingOperators s T w)

def UniformWidthBound :=
  ∀ p x y, FrickeAction (χ.matchingModes p) ((westBimodule s p β.page).row x) y

theorem width_bound (broad : β.UniformWidthBound χ) (stone : PositiveModeVanishing)
    (strip : Morita.BarNilpotenceCriterion) :
    NilpotentPositiveModes T w β.easternModule.bimodule := by
  let j := s.joinEast e β.page
  apply χ.reflect j.paste
  intro p z n pos x y
  have cmp : Morita.DerivedEquivalence
      ((westBimodule s p β.page ⊚ eastBimodule s p (s.capModule e)).shiftQ _)
      (polygonBimodule s p j.paste) :=
    (j.bridge p).equivalence
  apply Morita.locallyNilpotent_of_shiftedEquivalence cmp
  let u := χ.slotMode p z n
  exact positive_vanish stone strip (χ.matchingModes p) _ _ y (broad p x)
    (χ.matching p _ y) (representative (slotCap z)) n pos (u.val y) (u.degree y)
    (fun _ a => χ.slot p _ z n _ _ y (capIndex_representative _) a)

end Geometry.ExoticSphere.Width.PageLocalization

end

end OAI
