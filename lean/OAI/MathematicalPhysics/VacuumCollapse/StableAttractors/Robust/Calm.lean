module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.JetCost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

-- internal

/-!
# Local criterion for ordinary wave budgets

Quiet wave contrast implies calmness: local control for the
potential-replaced system. We use these bounds in nonfocusing energy
arguments, both on the stage and in exterior continuation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open Wave ER Filter
open scoped Accelerate Topology

/-- Good local behavior: fixed coefficient limit, ordinary principal derivative bounds. -/
structure Calm (q : ℋ (LinearEq IdS)) (x : ℋ (X 4)) (a : Coeff IdS) : Prop where
  reg : Ev (CAt 6 q x)
  cv : Cv (q x) a
  wp : ordinary.Sym 1 q.wp x 1 1
  symm : Ev (Mat.Symm (q.wp x).c)
  good : a.p.Good

namespace Calm

variable {p q : ℋ (LinearEq IdS)} {x : ℋ (X 4)} {z : X 4} {a : Coeff IdS}

theorem congr (hc : Calm p x a) (he : Ev (q =ᶠ[𝓝 x] p)) :
    Calm q x a := /-impl-/ by
  refine ⟨?_, hc.cv.congr_ev (he.mono fun e => e.eq_of_nhds.symm),
    hc.wp.congr (he.mono fun e => e.fun_comp Prod.fst), ?_, hc.good⟩
  · evt [hc.reg, he] with hr e
    exact hr.congr_of_eventuallyEq e
  · evt [hc.symm, he] with hs e
    rwa [show q.wp x = p.wp x from congrArg Prod.fst e.eq_of_nhds]

theorem shift {t : ℋ (X 4)} (hc : Calm q (x+t) a)
    (hp : Ev (Function.Periodic q t)) :
    Calm q x a := /-impl-/ by
  refine Calm.congr (p := fun y => q (y+t))
    ⟨?_, hc.cv, hc.wp.translate, hc.symm, hc.good⟩
    (hp.mono fun e => Eventually.of_forall (fun y => (e y).symm))
  evt [hc.reg] with hr
  exact hr.comp x (contDiffAt_id.add contDiffAt_const)

theorem pre {r : X 4 → X 4} (hr : ContDiff ℝ 6 r)
    (hx : Cv x z) (hc : Calm q (r x) a) :
    Calm (q ∘ r) x a := /-impl-/
  ⟨hc.reg.mono (fun hg => hg.comp x hr.contDiffAt), hc.cv,
    hc.wp.comp (CvJet.fixed (CAt.lower hr.contDiffAt (by decide)) hx).sym.drift.fits_one,
    hc.symm, hc.good⟩

theorem wp_cv (hc : Calm q x a) : Cv (q.wp x) a.p := /-impl-/
  hc.cv.fst_nhds

theorem good_ev (hc : Calm q x a) : Ev (q.wp x).Good := /-impl-/
  Ev.and hc.symm (hc.wp_cv.ev (WP.quad_open.mem_nhds hc.good.2))

/-- Global budget by testing arbitrary points. -/
theorem collect {W : ℋ (Set (X 4))}
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ W) → ∃ a, Calm q x a) :
    ∃ M : ℝ, Ev (Budget q W M ∧ COn 6 q W) := /-impl-/ by
  have hr : Ev (COn 6 q W) :=
    Ev.forall_imp.mpr fun x hx =>
      let ⟨_, h⟩ := hc x hx; h.reg
  refine (ordinary_budget (hr.mono fun h => h.continuousOn) ?_ ?_ ?_).imp fun _ hb =>
    hb.and hr
  · have hg : Ev (∀ x ∈ W, (q.wp x).Good) :=
      Ev.forall_imp.mpr fun x hx =>
        let ⟨_, h⟩ := hc x hx; h.good_ev
    evt [hr, hg]
    exact ⟨fun x hx => ((hr x hx).lower (by decide)).fst, hg⟩
  · exact fun x hx => let ⟨_, h⟩ := hc x hx; ⟨_, h.wp_cv, h.good⟩
  · exact fun x hx => let ⟨_, h⟩ := hc x hx; ⟨h.cv.dom, first_dom h.wp⟩

end Calm

variable {K : Scale} {q : ℋ (LinearEq IdS)} {b : LinearEq IdS}
  {x : ℋ (X 4)} {z : X 4}

/-- Use tame contrast; the reference jets are allowed to be
at far points (only their convergence is needed). -/
theorem Tame.calm (ht : Tame K b q x)
    (hb : CvJet 6 b x b z) (hg : (b z).p.Good)
    (hr : Ev (CAt 6 q x ∧ (q x).p.Good)) :
    Calm (replacePot q b) x (b z) := /-impl-/ by
  have hv := (Pw.fst ht).cv hb.val
  have hp : Cv (fderiv ℝ q.wp x) (fderiv ℝ b.wp z) :=
    (Pw.snd ht).cv (hb.fst.fderiv_cv (by decide))
  refine ⟨?_, hv, sym_of_first (Gauge.Dom.pi ?_) (hr.mono fun h => (h.1.lower (by decide)).fst),
    hr.mono (fun h => h.2.1), hg⟩
  · evt [hr, hb.uc 6 le_rfl] with hr hb
    exact replacePot_cAt hr.1 hb
  · rintro (_ | i)
    · exact Cv.dom hv.fst_nhds
    · simp only [first_some]
      exact (hp.clm_apply cv_const).dom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
