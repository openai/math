module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeoAPI

/-!
# Physical evolution interface

The record `Trail` holds coframe and connection increments, in auxiliary
components. `Good` includes the reduced evolution equations. These assert
that residuals for torsion and the Einstein equation, respectively,
vanish after adding charges via given feedback operators. (For the
second equation we take its Maxwell extraction.) Equations are written
with time derivatives solved for, and asserted in windowed data.
`Start` is also tested on windowed data.

Only regularity, coherence and smallness restrictions on the temporal
components are needed here. Initial matching is on spatial components.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.Micro

structure Trail where
  e : V 4 → Leg
  a : V 4 → Spin

structure Bud where
  e : V 3 → LegSp
  a : V 3 → SpinSp

abbrev Vel := ℝ → FOp 3 (Idx LegSp) (Idx LegSp)
abbrev Amp := ℝ → FOp 3 (Idx HP) (Idx SpinSp)

abbrev BudLo := FOp 3 (Idx LegSp) I
abbrev BudHi := FOp 3 (Idx SpinSp) I

variable {Y : Mfd 3} [Pack Y]

structure Bud.Reg (d : Bud) (b : Auxiliary Y) : Prop where
  e_cd : ContDiff ℝ ∞ d.e
  a_cd : ContDiff ℝ ∞ d.a
  e_per : TPer d.e
  a_per : TPer d.a
  e_coh : b.Coh 0.52 d.e
  a_coh : b.Coh 0.52 d.a

variable (Y) in
def Bud.launch (d : Bud) (L : BudLo) (H : BudHi) : FSeq 3 I :=
  L (store Y d.e) + H (store Y d.a)

namespace Trail
variable (q : Trail) (b : Auxiliary Y)

def mm (z : V 4) : Mat 4 4 := b.mNew z (q.e z)

def coframe (z : V 4) : Mat 4 4 := q.mm b z * b.P (sp z)

def metric (z : V 4) : Mat 4 4 := pull (eta 4) (q.coframe b z)

/-- Torsion up to time derivative. -/
def Tres (t : ℝ) (x : V 3) : Out₁ :=
  tors (q.mm b (tx t x)) (q.a (tx t x), b.dLeg.eval t (fun y => q.e (tx t y)) x)

/-- Evolution and charge slots up to time derivative. -/
def Hres (t : ℝ) (x : V 3) : Out₀ :=
  hout (q.mm b (tx t x)) (b.r (tx t x) +
    b.dSpin.eval t (fun y => q.a (tx t y)) x +
    sqSpin (q.a (tx t x)) (q.a (tx t x)))

structure Good (X : Vel) (A : Amp) (ε : ℝ) : Prop where
  e_cd : ContDiff ℝ ∞ q.e
  a_cd : ContDiff ℝ ∞ q.a
  e_per (t) : TPer (fun x => q.e (tx t x))
  a_per (t) : TPer (fun x => q.a (tx t x))
  e_coh (t) : b.Coh 0.52 (fun x => q.e (tx t x))
  a_coh (t) : b.Coh 0.52 (fun x => q.a (tx t x))
  small {t} : t ∈ Set.Icc 0 1 → ∀ x, ‖q.e (tx t x)‖ ≤ ε
  leg_eq {t} : t ∈ Set.Icc 0 1 →
    store Y (fun x => tail (pd 0 q.e (tx t x))) =
      X t (store Y (fun x => (q.Tres b t x).2)) - store Y (fun x => (q.Tres b t x).1)
  spin_eq {t} : t ∈ Set.Icc 0 1 →
    store Y (fun x => tail (pd 0 q.a (tx t x))) =
      A t (store Y (fun x => (q.Hres b t x).2)) - store Y (fun x => (q.Hres b t x).1)

variable (Y) in
def Start (d : Bud) : Prop :=
  store Y (fun x => tail (q.e (tx 0 x))) = store Y d.e ∧
  store Y (fun x => tail (q.a (tx 0 x))) = store Y d.a

end Trail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
