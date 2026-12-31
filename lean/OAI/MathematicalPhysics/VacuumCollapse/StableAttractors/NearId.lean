module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

/-!
# Sail calculus

The sending map is the identity plus an all-orders decaying
error. Tools for invertibility and estimates in this regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NearId

set_option autoImplicit false
public section

open Gauge Filter Topology

variable {f : X 4 → X 4} {z : ℋ (X 4)} {a : ℋ ℝ}

lemma drift (h : ordinary.Sym ⊤ (f - id) z 1 a)
    (ha : ordinary.Dom a 1) : ordinary.Drift ⊤ f z 1 1 := by
  simpa using (h.drift.mono ha).add Drift.id

lemma det_cv (h : ordinary.Sym ⊤ (f - id) z 1 a) (ha : Cv a 0) :
    Cv (fderiv ℝ f z).det 1 := by
  have j : CvJet ⊤ (fun x => f x - z) z id 0 := by
    refine (CvJet.sub_id (a := z) (by simp)).perturb_sym ?_ ha
    simpa [Pi.sub_def] using h
  have c := Cv.post (j.fderiv_cv le_top) ContinuousLinearMap.continuous_det.continuousAt
  have e : (ContinuousLinearMap.id ℝ (X 4)).det = 1 := LinearMap.det_id
  simpa [fderiv_sub_const, e] using c

lemma slice {t : ℋ ℝ} {y : ℋ (X 3)} {x : X 3}
    (h : ordinary.Sym ⊤ (f - id) (X.cons t y) 1 a) (ha : Cv a 0) (hy : Cv y x) :
    CvJet 1 (X.tail ∘ f ∘ X.cons t) y id x := by
  refine (CvJet.id hy).perturb_sym ?_ ha
  have j : ordinary.Drift ⊤ (X.cons t) y 1 1 :=
    ((Drift.const _).prodMk Drift.id).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  simpa [Function.comp_def] using!
    (((h.comp (f := X.cons t) j.fits_one).clm (X.tailL 3)).lower (l := 1) le_top)

lemma inverse {g : X 4 → X 4} (h : ordinary.Sym ⊤ (f - id) (g z) 1 a) (ha : Cv a 0)
    (hg : Ev (CAt ⊤ g z)) (hi : Ev (∀ᶠ y in 𝓝 z, f (g y) = y)) :
    ordinary.Sym ⊤ (g - id) z 1 a := by
  have i := (drift h ha.dom).fits_one.inverse_det (by evt []; intro; exact one_ne_zero)
    (UCAt.of_ev hg) hi ((det_cv h ha).lower_dom one_ne_zero)
  refine (h.comp (f := g) i).neg.congr ?_
  evt [hi]
  filter_upwards [hi] with x hx
  simp [hx]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NearId
