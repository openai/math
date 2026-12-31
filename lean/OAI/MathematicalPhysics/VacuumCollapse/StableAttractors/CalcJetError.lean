module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Jet convergence with a small error

Including the two common cases of unit-cost symbol estimates:
vanishing magnitude in ordinary gauge; below subpower with a scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

/-- For the special case of exactly zero error.
`attribute [local ev_congr] cv_congr_ev`
can help `evrw` under `Cv` or `CvJet`. -/
theorem cv_congr_ev {E : Type*} [TopologicalSpace E] {x y : ℋ E} {z : E}
    (h : Ev (x = y)) : Cv x z ↔ Cv y z :=
  Filter.tendsto_congr' h

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {x : ℋ E} {y : E} {f g : ℋ (E → F)} {v : E → F} {s : ℋ ℝ}

theorem Gauge.Sym.jet_vanish (h : ordinary.Sym k f x 1 s) (hs : Cv s 0) :
    CvJet k f x (fun _ => 0) y := /-impl-/
  ⟨h.uc, contDiffAt_const, fun w hw => by rw [pds_zero]; exact (h.bound_one w hw).cv_zero hs⟩

theorem CvJet.perturb_jet (h : CvJet k g x v y)
    (e : CvJet k (f - g) x (fun _ => 0) y) :
    CvJet k f x v y := /-impl-/ by
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using e.add h

theorem CvJet.perturb_error (h : CvJet k g x v y) (he : UCAt k (f - g) x)
    (e : ∀ w : List ι, w.length ≤ k → Cv (pds w (f - g) x) 0) :
    CvJet k f x v y := /-impl-/
  h.perturb_jet ⟨he, contDiffAt_const, fun w hw => by rw [pds_zero]; exact e w hw⟩

theorem CvJet.perturb_pds (h : CvJet k g x v y) (hf : UCAt k f x)
    (e : ∀ w : List ι, w.length ≤ k → Cv (pds w f x - pds w g x) 0) :
    CvJet k f x v y := /-impl-/ by
  refine ⟨hf, h.reg, fun w hw => ?_⟩
  simpa only [sub_add_cancel, zero_add] using (e w hw).add (h.cv w hw)

theorem CvJet.perturb_sym (h : CvJet k g x v y)
    (e : ordinary.Sym k (f - g) x 1 s) (hs : Cv s 0) :
    CvJet k f x v y := /-impl-/
  h.perturb_jet (e.jet_vanish hs)

theorem CvJet.perturb_scale {K : Scale} (h : CvJet k g x v y)
    (e : K.g.Sym k (f - g) x 1 s) (hs : ¬ K.Lo 0 s) :
    CvJet k f x v y := /-impl-/ by
  obtain ⟨c, hc, hs⟩ := Scale.not_lo_iff.mp hs
  exact h.perturb_error e.uc fun w hw =>
    (Scale.Bd.of_dom ((e.bound_one w hw).trans hs.dom)).cv_of_neg hc

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
