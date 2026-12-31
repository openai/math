module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Basic

/-!
# Sensing by link measurements

Cf (especially Cf1) and Ci4.3. We use a version of the sensing property
with **two arbitrary truncation times** rather than taking primitives via
continuation or putting an improper integral in the statement. The
measurement is a transverse derivative of the truncated integral. Thus
the measurements for the calibration model only have to approach these
measurements in a suitable limit with controlled tails.

All sensors in an array to which `Senses` is applied work on the *same*
mode, with a common echo origin. Avoids an extra transport in the symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Code Filter Weyl
open scoped Matrix Topology

/-- A launch pair for the integral readout. -/
structure Sensor where
  time : ℝ
  pre : ℝ → Phase
  post : ℝ → Phase
  deriving Inhabited

/-- Past and future arms see the *same* metric variation.
Sign as for variation of phase discrepancy (incoming minus outgoing). -/
def Sensor.read (s : Sensor) (g m : Met) (a b : ℝ) : ℝ :=
  deriv (fun y => action g m s.time (s.pre y) a) 0 -
  deriv (fun y => action g m s.time (s.post y) b) 0

abbrev Word := WOp (Fin 2) (Fin 2)

/-- Restriction picking out a complement to pure operations when used
with the brightness cutoff. -/
def ProperWord (D : Word) : Prop :=
  D.On (fun m => m = 0 ∨ 1 ≤ m.order) ∧
  (∀ m : Mono, m.order ≤ 1 → (D.coeff m).trace = 0) ∧
  (D.coeff 0)ᵀ = D.coeff 0

/-- Detection on a specified box of words. -/
def Senses (g : Met) (response : Word → Met) (bright : Mono → Prop) (depth : ℕ)
    {ι : Type*} (ss : ι → Sensor) : Prop :=
  ∀ D : Word, D.depth ≤ depth → D.On bright → ProperWord D →
    (∀ i, Tendsto (fun ab : ℝ × ℝ => (ss i).read g (response D) ab.1 ab.2)
      (atBot ×ˢ atTop) (𝓝 0)) →
    D = 0

/-! ## The sensor attached to a link -/

/-- First lateral coordinate in the link chart gives a tangent vector.
We need only a first-order transverse displacement even along an output link. -/
def across (s : Hb.Sample) (d : Hb.Design) (e : Link) : V 3 :=
  (fderiv ℝ (s.linkCoords d e) 0).inverse (Pi.single 1 1)

/-- Launch along the local phase sheet at fixed cut time. -/
def launch (s : Hb.Sample) (e : Link) (side : Hb.End) (x : V 3) : Phase :=
  let y := Hb.linkCut s.z e x
  (sp y, sp (grad (s.U (.link e side)) y))

def sensor (s : Hb.Sample) (d : Hb.Design) (e : Link) : Sensor where
  time := s.z (.linkTime e)
  pre y := launch s e .unstable (y • across s d e)
  post y := launch s e .stable (y • across s d e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense
