module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFPrepDefs

/-!
# Reference middle box (interface)

This packages the input for [V] Q6: a reference spacetime on the
product box (λ,x), from `λ=0` the fold to `λ=1` the gate. At the fold
we have a marking `x=x(z)` from the smooth intrinsic fold coordinate.
At the gate the reference box matches the double-null exterior.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

open Set Filter Topology
open Cyl (rad)

/-- A reference middle box. Physical metric in product coordinates. -/
structure RefBox where
  g : X 4 → Mat 4
  /-- Margin (duration on both sides and radial post-width). -/
  a : ℝ

namespace RefBox
variable (B : RefBox)

def time : Set ℝ := Ioo (-B.a) (1 + B.a)

def domain : Set (X 4) := {p | p 0 ∈ B.time ∧ 1 - B.a < rad p}

/-- Null cylinder, with metric gradient of radius future. -/
def cylinderAt (g : Mat 4) (p : X 4) : Prop :=
  Lightlike g dtCov (g.inv.mv (fun i => pd i rad p))

/-- Regular through the CH, vacuum before it, uniform control in zoom charts. -/
structure Valid : Prop where
  small : B.a ∈ Ioo (0 : ℝ) 1
  smooth : COn 1020 B.g B.domain
  temporal : ∀ p ∈ B.domain, Temporal (B.g p)
  vacuum : ∀ p ∈ B.domain, 1 ≤ rad p → ric B.g p = 0
  edge : ∀ p ∈ B.domain, rad p = 1 → cylinderAt (B.g p) p
  tail : ∀ (D : ℋ ℝ), Tendsto @D curU atTop →
    ∀ (p : ℋ (X 4)) p₀, Cv p p₀ → p₀ 0 ∈ B.time → 0 < rad p₀ →
      OB 1020 (scaled D B.g) p 1 ∧ ∃ g₀, Cv (scaled D B.g p) g₀ ∧ Temporal g₀

/-- Gate transition, an affine reparameterization of time.
`Y` stands for the fixed gate value `Y_g`. -/
def bypass (Y c : ℝ) (p : X 4) : X 4 :=
  X.cons (-Y + c * (p 0 - 1)) (X.tail p)

/-- Near the gate the reference box is already in exterior gauge (up to an
affine change of time). -/
def Enters (Y : ℝ) (h : X 4 → Mat 4) : Prop :=
  ∃ c > 0, ∀ x : X 3, 1 - B.a < len x →
    B.g =ᶠ[𝓝 (X.cons (1 : ℝ) x)] pullMetric (bypass Y c) (Opt.phys h)

/-- Radial fold map from z to middle box coordinates, with radius w. -/
def mark (w : X 3 → ℝ) (z : X 3) : X 3 := w z • ang z

def seed (w : X 3 → ℝ) : X 3 → X 4 :=
  fun z => X.cons 0 (mark w z)

structure GoodMark (E : EarlySlab) (w : X 3 → ℝ) : Prop where
  smooth : COn 1020 w E.face
  edge : ∀ z ∈ E.face, E.sEdge (ang z) = Fold.s z → w z = 1
  incr : ∀ z ∈ E.face, 0 < fderiv ℝ w z (ang z)
  tail : ∀ (D : ℋ ℝ), Tendsto @D curU atTop →
    ∀ (z : ℋ (X 3)) z₀, Cv z z₀ → 0 < len z₀ →
      CvJet 1020 (fun y => w (D • y) / D) z len z₀

/-- Reference seam relations: on one part of the fold, the data induced
by the early slab; further out, the reference AF data. -/
structure Marked (E : EarlySlab) (v : AFData) (w : X 3 → ℝ) : Prop
    extends GoodMark E w where
  fold : ∀ z ∈ E.face, Fold.s z ≤ 0.01 →
    E.foldData.eval z = (induced (seed w) B.g).eval z
  launch : ∀ z ∈ E.face, Fold.width ≤ Fold.s z →
    (v.data.pull Fold.launch).eval z = (induced (seed w) B.g).eval z

end RefBox

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
