module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressImprint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.ClipAPI

/-!
# Solving inside with a matching end: the hatch theorem

We want to attach to a periodic station solution of the gauged
vacuum equations. We can produce a matching interior solution,
given appropriate data, including:

* a statistical wave family that matches at the right end;
* appropriate gas laws and operator;
* a proposal (approximate right inverse) respecting right-tail
  silence.

This is phrased for a given imprint and wave family, e.g. after
choosing the randomness to meet any additional demands in the
periodic problem. We only require certain properties of the
station (we needn't even use its periodicity here). The solution
returned admits a secant test (`Prospect`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Stat Stat.D Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Vacuum
local notation "N" => Freq.N

/-- Interior vacuum solve (gauged equation). With the imprint `yS`
at station datum `ds`, we take hypotheses in particular on the match
of interior macro data `d` and statistical wave `X`. Obtain a
matching metric `d.g + Ω.val • h`, with accompanying
gauge correction `v`. -/
class HatchAPI : Prop where
  hatch [Freq] [Later] {l : Hy ℕ} {t : Stat.D.Tune} {d : Hy Core}
      {Ω : Hy Weight} {r : Hy ℝ} {op : Hy Op}
      {p : Hy Proposal} {pipe : Hy (VField →ₗ[ℝ] Tensor)}
      {X : Hy (Y → Tensor)}
      {ds : Hy Core} {P : Hy ℕ} {XS : Hy (Y → Tensor)} {yS : Hy Y} :
    Calendar.Good (Calendar.one l d) → t.Good →
    Ev (HatchOp d Ω r op) → Std 1 Ω → Ev (Carve.GasLocal d.1) →
    GoodProposalWith op (Calendar.one l d) t p pipe →
    Ev (SilentPlan (Calendar.one l d) p) →
    Surface l t d X r →
    Background ds → Ev (ds.stress = 0) →
    Ev (Fade0 (d.g - ds.g) ∧ Fade0 (d.block - ds.block)) →
    Ev (Imprint N t l ds P XS yS) → Ev ((cdGauge (t.k+10)).mem (XS yS)) →
    Ev (∀ y : Y, Silent (y.v - yS.v) → Silent (y.H - yS.H) → Silent (X y - XS yS)) →
    ∃ (h : Hy Tensor) (v : Hy VField),
      (h ≲g[subpow, cdGauge 0] N⁻¹) ∧ (h ≲g[subpow, cdGauge 1] 1) ∧
      Ev (Prospect (t.k-100) d Ω h v ∧ Fade0 (d.g + Ω.val • h - readPrint ds XS yS))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell
