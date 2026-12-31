module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw

/-!
# Smooth solution segments

A history consists of a smooth solution of the Cartan equations and a slowly
drifting family of reference Kerr spacetimes. At this level we do not yet impose
any driver condition, parameter feedback or growth estimates. In the stability
argument, the spacetime regions of interest are tubes of positive duration;
the equations hold at *all* points of the closed tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

/-- Fields of a history, before imposing the equations. -/
structure Hist where
  /-- Cartan variables. -/
  u : V 4 → Raw
  /-- Parameter curve (near zero). -/
  p : ℝ → V 4

namespace Hist

variable (h : Hist)

/-- Reference parameter. -/
def ref : V 4 := h.p 0

/-- Instantaneous Kerr fields. -/
def model (z : V 4) : Raw := Model.raw (h.p (z 0)) z

/-- Error in the Cartan connection one-form, in coordinate basis. -/
def errA (z : V 4) : Frm TAlg := (h.u z).A - (h.model z).A

/-- Error in Weyl curvature (comparing in the respective frames). -/
def errW (z : V 4) : Two LorAlg := weyl (h.u z) - weyl (h.model z)

def err (z : V 4) := (h.errA z, h.errW z)

/-- Solution properties at every point in `S`.
We include regularity and vacuum conditions for the reference metrics;
redundant on the coordinate range we use. -/
structure Valid (S : Set (V 4)) : Prop where
  cd {z} : z ∈ S → ContDiffAt ℝ ∞ h.u z
  vac {z} : z ∈ S → RawVac h.u z
  I {z} : z ∈ S → (h.u z).I = Model.I z
  cd_p {z} : z ∈ S → ContDiffAt ℝ ∞ h.p (z 0)
  start {z} : z ∈ S → z 0 ≤ 1 → h.p (z 0) = h.ref
  small {z} : z ∈ S → ‖h.p (z 0)‖ < 1/100
  regular {z} : z ∈ S →
    ContDiffAt ℝ ∞ (Function.uncurry Model.raw) (h.p (z 0), z)
  frozen {z} : z ∈ S → RawVac (Model.raw (h.p (z 0))) z

namespace Valid
open scoped SmoothBranching.PolyFamily

variable {h} {S S' : Set (V 4)}

lemma mono (v : h.Valid S) (hs : S' ⊆ S) : h.Valid S' :=
  ⟨fun hz => v.cd (hs hz), fun hz => v.vac (hs hz), fun hz => v.I (hs hz),
   fun hz => v.cd_p (hs hz), fun hz => v.start (hs hz), fun hz => v.small (hs hz),
   fun hz => v.regular (hs hz), fun hz => v.frozen (hs hz)⟩

variable {z : V 4}

lemma cd_param (v : h.Valid S) (hz : z ∈ S) :
    ContDiffAt ℝ ∞ (fun y : V 4 => h.p (y 0)) z :=
  (v.cd_p hz).comp z (by fun_prop)

lemma cd_model (v : h.Valid S) (hz : z ∈ S) : ContDiffAt ℝ ∞ h.model z :=
  (v.regular hz).comp (f := fun y : V 4 => (h.p (y 0), y)) z ((v.cd_param hz).prodMk contDiffAt_id)

lemma det_model (v : h.Valid S) (hz : z ∈ S) : (h.model z).cof.det ≠ 0 :=
  (v.frozen hz).det

lemma cd_errA (v : h.Valid S) (hz : z ∈ S) : ContDiffAt ℝ ∞ h.errA z :=
  (v.cd hz).snd.fst.sub (v.cd_model hz).snd.fst

lemma cd_errW (v : h.Valid S) (hz : z ∈ S) : ContDiffAt ℝ ∞ h.errW z := by
  have hweyl (r : Raw) (hr : r.cof.det ≠ 0) : ContDiffAt ℝ ∞ weyl r := by
    poly_fam
    exact hr
  exact ((hweyl _ (v.vac hz).det).comp z (v.cd hz)).sub
    ((hweyl _ (v.det_model hz)).comp z (v.cd_model hz))

lemma cd_err (v : h.Valid S) (hz : z ∈ S) : ContDiffAt ℝ ∞ h.err z :=
  (v.cd_errA hz).prodMk (v.cd_errW hz)

end Valid

/-- Stationary history. -/
def stationary (p : V 4) : Hist := ⟨Model.raw p, fun _ => p⟩

@[simp] lemma stationary_ref (p : V 4) : (stationary p).ref = p := rfl

@[simp] lemma stationary_errA (p : V 4) : (stationary p).errA = 0 :=
  funext fun z => sub_self (Model.raw p z).A

@[simp] lemma stationary_errW (p : V 4) : (stationary p).errW = 0 :=
  funext fun z => sub_self (weyl (Model.raw p z))

end Hist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
