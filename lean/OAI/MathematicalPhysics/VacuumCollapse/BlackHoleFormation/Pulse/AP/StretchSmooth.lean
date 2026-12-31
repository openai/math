module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of scaling actions -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

variable {n : ℕ∞ω}

public lemma Stretch.contDiff_time :
    ContDiff ℝ n (fun x : ℝ × ℝ × Pt => Stretch.time x.1 x.2.1 x.2.2) := by
  have id' : ContDiff ℝ n (@id (ℝ × ℝ × Pt)) := contDiff_id
  have h := id'.snd.snd
  exact ((id'.snd.fst.add ((id'.fst.pow 2).mul h.fst.fst)).prodMk h.fst.snd).prodMk h.snd

public lemma Pt.contDiffAt_zoom {p : ℝ × Pt} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ n (fun x => x.2.zoom x.1) p := by
  have h : ContDiffAt ℝ n id p := contDiffAt_id
  exact ((h.fst.mul h.snd.fst.fst).prodMk ((h.fst.inv hp).mul h.snd.fst.snd)).prodMk h.snd.snd

namespace State
variable {p : ℝ × State}

private lemma base : ContDiffAt ℝ n (fun x => (x.1 : ℂ)) p :=
  contDiffAt_fst.continuousLinearMap_comp Complex.ofRealCLM

private lemma powers (hp : p.1 ≠ 0) (k : ℤ) :
    ContDiffAt ℝ n (fun x => (x.1 : ℂ) ^ k) p := by
  cases k with
  | ofNat k => exact base.pow k
  | negSucc k =>
    exact (base.pow (k+1)).inv (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp))

private lemma row {m : ℕ} (f : State →L[ℝ] (Fin m → ℂ))
    (k : Fin m → ℕ) :
    ContDiffAt ℝ n (fun x i => (x.1 : ℂ) ^ k i * f x.2 i) p := by
  have g : ContDiffAt ℝ n (fun x => f x.2) p :=
    contDiffAt_snd.continuousLinearMap_comp f
  exact contDiffAt_pi.mpr fun i => (base.pow _).mul (contDiffAt_pi.mp g i)

private lemma zrow (hp : p.1 ≠ 0) {m : ℕ} (f : State →L[ℝ] (Fin m → ℂ))
    (k : Fin m → ℤ) :
    ContDiffAt ℝ n (fun x i => (x.1 : ℂ) ^ k i * f x.2 i) p := by
  have g : ContDiffAt ℝ n (fun x => f x.2) p :=
    contDiffAt_snd.continuousLinearMap_comp f
  exact contDiffAt_pi.mpr fun i => (powers hp _).mul (contDiffAt_pi.mp g i)

public lemma contDiff_stretch :
    ContDiff ℝ n (fun x : ℝ × State => x.2.stretch x.1) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((row (p := p) aL Stretch.wt).prodMk
    ((row bL (fun i => Stretch.wt i - 1)).prodMk
    ((row cL (fun i => Stretch.wt i + 1)).prodMk
    ((row tL (fun i => Stretch.wt i - 1)).prodMk
    ((row qL Stretch.wt).prodMk
    (row psiL (fun i => 4 - i.val))))))).continuousLinearMap_comp mkL

public lemma contDiffAt_zoom (hp : p.1 ≠ 0) :
    ContDiffAt ℝ n (fun x => x.2.zoom x.1) p :=
  ((zrow hp aL Zoom.wt).prodMk
    ((zrow hp bL Zoom.wt).prodMk
    ((zrow hp cL Zoom.wt).prodMk
    ((zrow hp tL (fun i => Zoom.wt i - 1)).prodMk
    ((zrow hp qL (fun i => Zoom.wt i - 1)).prodMk
    (zrow hp psiL (fun i => 1 - (i.val : ℤ)))))))).continuousLinearMap_comp mkL

end State

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
