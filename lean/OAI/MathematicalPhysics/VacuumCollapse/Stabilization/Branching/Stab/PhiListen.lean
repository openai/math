module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiApi
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Linear columns for period fitting

See Hg6.3. A compact linear operator appropriate to the formal
linearized equation (we only need its restriction to fields of trial
regularity). This is not formulated as differentiability of the
calibrated period map in arbitrary directions. Its normalization
for the periodic case fixes infinitesimal frame normalizations.

`Listens` gives the core properties needed to read off kernel
conditions, including how true twisted solutions fit into this
linearized problem.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)

/-!
## Tape columns

Column for a unit twist. This part uses only variations of the tape,
not differentiability of a solution map. The expression for `cuspField`
uses the twisted tape from the column itself. At twist one this also
describes the affine dependence of the period map on the tape.
-/

namespace Phi

variable [Cusp.Engine] {θ : Turf}

def CxAllowed (x : Cx Page) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ w, Page.In R (x w)

def cuspField (τ : Take θ) (z : ℂ) (x : Cx Page) (w : ℂ) : Field :=
  τ.tip.play τ.cut τ.P (fun n => x (w * z ^ n))

/-- Homogeneous equation, cusp prescription. -/
structure TapeSolution (p : Props) (τ : Take θ) (z : ℂ) (x : Cx Page)
    (v : Cx Field) : Prop where
  twist : v.Twist τ.P z
  lands (w : ℂ) : Landed p τ θ.xhi 0 (cuspField τ z x w) (v w)

def column (p : Props) (τ : Take θ) (z : ℂ) :
    Cx Page →ₗ[ℂ] Cx Field :=
  Classical.epsilon fun K => ∀ x : Cx Page, CxAllowed x → TapeSolution p τ z x (K x)

end Phi

open Phi

class ColumnAPI [Cusp.Engine] : Prop where
  solution {θ : Turf} {p : Props} {τ : Take θ} {z : ℂ} {x : Cx Page} :
    Admits p τ → ‖z‖ = 1 → CxAllowed x → TapeSolution p τ z x (column p τ z x)
  affine {θ : Turf} {p : Props} {τ : Take θ} {x : Cx Page} :
    Admits p τ → CxAllowed x → ∀ w : ℂ,
    phi p { τ with tape := τ.tape + x w } 0 =
      phi p τ 0 + column p τ 1 x w

/-! ## Field columns -/

namespace Phi

variable {θ : Turf}

def norms (s : Song θ) : Frame.Rates :=
  (s.slots 0).frame.norms

def Normalized (z : ℂ) (s : Cx (Song θ)) : Prop :=
  z = 1 → ∀ w, norms (s w) = 0

def heard (s : Cx (Song θ)) : Cx Field :=
  Cx.map (Body.u.comp Song.body) s

variable [Cusp.Engine]

def testGauge (θ : Turf) := (Low θ θ.xlo univ).cx

def resultGauge (θ : Turf) := (Plus θ θ.xlo univ).cx

/-- Through linearized period fit, including the tape input. -/
def listen (A : Cx Field →ₗ[ℂ] Cx Field) (p : Props) (τ : Take θ) (z : ℂ)
    (v : Cx Field) (x : Cx Page) : Cx Field :=
  A v + column p τ z x

structure Listens [Tracks] (p : Props) (τ : Take θ) (z : ℂ)
    (A : Cx Field →ₗ[ℂ] Cx Field) : Prop where
  bound : ∃ C, ∀ (v : Cx Field) (r : ℝ), v.Twist τ.P z → testGauge θ v r →
    resultGauge θ (A v) (C * r)
  response {v : Cx Field} (h : v.Twist τ.P z) (hv : (testGauge θ).mem v) :
    (A v).Twist τ.P z ∧
    (Ground.Wave (mins θ θ.xlo) univ).cx.mem (A v) ∧
    (∀ w, Canon (A v w)) ∧
    ∀ w t, EqOn (τ.push p (A v w) t) (τ.echo p (v w) t) Ha.ki
  wind {x : Cx Page} {s : Cx (Song θ)} (hx : CxAllowed x) (h : τ.Wind z x s)
    (hn : Normalized z s) :
    (heard s).Twist τ.P z ∧
    (testGauge θ).mem (heard s) ∧
    (z = 1 → Cx.map τ.signal (heard s) = 0) ∧
    listen A p τ z (heard s) x = heard s ∧
    (heard s = 0 → x = 0 → s = 0)

end Phi

/-- Uniqueness in the slot subsystem of the period equation. -/
class SlotUniqueness [Cusp.Engine] : Prop where
  periodic {θ : Turf} {τ : Take θ} {s t : Song θ} :
    τ.Live ⊤ →
    s.tip.Class (θ.xt / 100) univ → t.tip.Class (θ.xt / 100) univ →
    s.tip.QClass 2 univ → t.tip.QClass 2 univ →
    τ.tip.DLaw s.tip univ → τ.tip.DLaw t.tip univ →
    s.tip.Periodic τ.P → t.tip.Periodic τ.P →
    s.u = t.u → Phi.norms s = Phi.norms t →
    s.rates = t.rates ∧ s.slots = t.slots

class ListenAPI [Cusp.Engine] [Tracks] : Prop where
  exists_listens {θ : Turf} {p : Props} {τ : Take θ} {z : ℂ} :
    τ.On → Check p τ → ‖z‖ = 1 → ∃ A, Phi.Listens p τ z A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
