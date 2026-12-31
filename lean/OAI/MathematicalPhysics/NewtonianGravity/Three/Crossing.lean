module

public import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Lift
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Epoch
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Two.Final

variable {D : Dim}

namespace Dim

namespace Inputs

variable (θ : D.Inputs) (I : D.Idx) (b : D.Base)

/-- Exterior vector field, before multiplication by λ. -/
def exterior : VF D.Stick := Y.vf (θ.w.site I) θ.lam

/-- Combination of advance by clock and yaw. Clock `T` in triple units. -/
def advance (T Y : ℝ) : D.Base :=
  ((θ.exterior I).flow (θ.lam * θ.time I b.1 * T) b.1, Spinor.yaw Y b.2)

/-- Natural domain of `advance`. -/
structure AdvanceOK (T : ℝ) : Prop where
  good : θ.Good I b
  times : θ.lam * θ.time I b.1 * T ∈ (θ.exterior I).times b.1

end Inputs
end Dim

variable (I : D.Idx)

def fullLift (A : Arr D.d) (t : Prim D.d) (a : D.Args) : D.Box :=
  (a.1.advance I a.2.1 (A.clock t (a.loc I)) (A.yaw t (a.loc I)),
   (pairsPC _).symm (A.f (a.loc I)))

/-- Domain of `fullLift`, specifying also the gauge at source. -/
structure LiftOK (A : Arr D.d) (s t : Prim D.d) (a : D.Args) : Prop where
  reg : A.Reg s t (a.loc I)
  adv : a.1.AdvanceOK I a.2.1 (A.clock t (a.loc I))

/-! ### Section form -/

open Symp ContinuousLinearMap

variable (t : Prim D.d) (a : D.Args)

/-- Action scale in encounter units. -/
def fullScale : ℝ := a.1.sc I a.2.1.1 * t.scale (a.loc I).1

/-- Contribution of the pairs to the section primitive. -/
def fullBeta : D.Box →L[ℝ] ℝ :=
  a.1.sc I a.2.1.1 • (t.beta (a.loc I)).comp
    ((pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap.comp (snd ..))

theorem fullBeta_apply (v : D.Box) :
    fullBeta I t a v = a.1.sc I a.2.1.1 * t.beta (a.loc I) (pairsPC _ v.2) := rfl

/-- Section form at nonzero λ.
At zero λ, also useful restricted to variations fixing sticking data. -/
def fullForm : Bil D.Box :=
  pull (D.baseForm a.1.lam) (fst ..) - d1 (fun x => fullBeta I t (a.1, x)) a.2

/-- Conversion to standard pairs (for symmetric gauge). -/
def toStd : D.Box :=
  (a.2.1, √(fullScale I t a) • a.2.2)

def fromStd : D.Box :=
  (a.2.1, (√(fullScale I t a))⁻¹ • a.2.2)

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Triple Two Final NC

variable {D : Dim}

/-- A section, e.g. W or an exterior cut. -/
structure Crossing (D : Dim) where
  /-- The primitive gauge in isolated units. -/
  prim : Prim D.d
  /-- Parametrization (in the physical case). -/
  emb : D.Args → D.State
  /-- Where the parametrization applies. -/
  dom : Set D.Args

instance (D : Dim) : Inhabited (Crossing D) := ⟨⟨.level 0, 0, ∅⟩⟩

/-- Parametrization at fixed parameters. -/
def Crossing.atInputs (c : Crossing D) (θ : D.Inputs) (x : D.Box) : D.State := c.emb (θ, x)

/-- Physical parameters. -/
def Slot.Phys (θ : D.Inputs) : Prop :=
  0 < θ.lam ∧ θ = D.phys θ.lam θ.w θ.e

/-- Properties of a section used by slots. -/
structure Crossing.Valid (c : Crossing D) (I : D.Idx) : Prop where
  open_dom : IsOpen c.dom
  good {a : D.Args} (ha : a ∈ c.dom) : a.1.Good I a.2.1
  prim {a : D.Args} (ha : a ∈ c.dom) : c.prim.Good (a.1.α I a.2.1)
  analytic {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) : AnalyticAt ℝ c.emb a
  ordinary {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    c.emb a ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary
  energy {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    (a.1.w.mass I).H (c.emb a) = a.1.e
  centered {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    (a.1.w.mass I).com (c.emb a) = 0
  angular {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    (a.1.w.mass I).J (c.emb a) = D.J a.1.lam a.2.1
  internal {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    D.internalJ I (a.1.w.mass I) a.1.lam (c.emb a) = a.2.1.2.J
  preserves {a : D.Args} (hp : Slot.Phys a.1) (ha : a ∈ c.dom) :
    Symp.Preserves (fullForm I c.prim a) (Symp.ofPairing (a.1.w.mass I).pairing)
      (fderiv ℝ (c.atInputs a.1) a.2)
  inj {θ x y} (hp : Slot.Phys θ)
      (hx : (θ, x) ∈ c.dom) (hy : (θ, y) ∈ c.dom)
      (h : c.emb (θ, x) = c.emb (θ, y)) : y = x ∨ y = D.deckBox x
  equivariant (g : D.Symmetry) (hg : g.Diag)
      {a : D.Args} (hp : Slot.Phys a.1)
      (ha : a ∈ c.dom) (hb : g.vargs a ∈ c.dom) :
    c.emb (g.vargs a) = g.state (c.emb a)

/-- Precompose a crossing section by the full lift of a change of coordinates.
Parameters remain unchanged. Domain includes the validity assumptions of the lift
(good environment, existence of exterior motion for the required time shift,
and the arrow's regularity and exactness in the chosen primitive gauges). -/
def Crossing.change (c : Crossing D) (I : D.Idx) (A : Arr D.d) (s : Prim D.d) :
    Crossing D where
  prim := s
  emb a := c.emb (a.1, fullLift I A c.prim a)
  dom := {a | LiftOK I A s c.prim a ∧ (a.1, fullLift I A c.prim a) ∈ c.dom}

namespace Dim

/-- Coordinates of triple and sticking system. Split B unless otherwise stated. -/
abbrev TS (D : Dim) := Triple.Pt D.d × D.Stick

namespace Inputs

variable (θ : D.Inputs) (I : D.Idx)

/-- Internal conversion from triple units and frame. -/
def internalMap (b : D.Base) : Pt D.d →L[ℝ] Pt D.d :=
  (θ.units I b.1).pt.comp (mapPt b.2.frame)

/-- Interaction before applying δ factor. -/
def interaction (x : D.TS) : ℝ :=
  let m := θ.w.mass I
  I.R m θ.U (Split.B.writeQ (I.triple m) x.1.1) x.2

/-- Clearance. -/
def IsClear (x : D.TS) : Prop :=
  I.Clear θ.U (Split.B.writeQ (I.triple (θ.w.mass I)) x.1.1) x.2

/-- Write physical centered state. -/
def toPhysical : D.TS →L[ℝ] D.State :=
  I.write .B (θ.w.mass I) θ.lam

open scoped RealInnerProductSpace in
/-- The first time derivative of squared inner distance is zero, the second
strictly negative (in split s). -/
def AtApo (s : Split) (x : D.State) : Prop :=
  let m := θ.w.mass I
  let read := I.read s m θ.lam
  let z := (read x).1
  let acc := (read ((m.vf D.d).vec x)).1.2.2
  ⟪z.1.2, z.2.2⟫ = 0 ∧ ⟪z.2.2, z.2.2⟫ + ⟪z.1.2, acc⟫ < 0

end Inputs
end Dim

variable (I : D.Idx) (c : EpochCut)

namespace Compact

/-- Internal state, in split B, before solving for energy. -/
def epochPt (a : D.Args) (h : ℝ) : Pt D.d :=
  a.1.internalMap I a.2.1
    (Split.A.change .B a.1.w.mu (c.state (h, a.loc I)))

/-- The energy equation, in triple units. -/
def energyEq (a : D.Args) (h : ℝ) : ℝ :=
  h + 1 / 2 + a.1.delta * a.1.interaction I (epochPt I c a h, a.2.1.1) /
    (a.1.units I a.2.1.1).energy

end Compact

open Compact

/-- Triple energy for the epoch cut, solved near −1/2. -/
def epochH (a : D.Args) : ℝ :=
  rootNear (energyEq I c a) (-1 / 2)

/-- State at the crossing. -/
def epochPoint (a : D.Args) : D.TS :=
  (epochPt I c a (epochH I c a), a.2.1.1)

/-- Epoch cut conditions, including validity and effective analytic
dependence of the solution to the energy equation. We impose the
apocenter condition for physical parameters. -/
structure EpochOK (a : D.Args) : Prop where
  good : a.1.Good I a.2.1
  cut : c.At (a.loc I)
  cut_true : c.Valid (epochH I c a, a.loc I)
  solves : energyEq I c a (epochH I c a) = 0
  clear : a.1.IsClear I (epochPoint I c a)
  nc_H : NCAt (epochH I c) a
  nc : NCAt (epochPoint I c) a
  apo (hp : Slot.Phys a.1) :
    a.1.AtApo I c.split (a.1.toPhysical I (epochPoint I c a))

/-- Physical section at the epoch cut. -/
def epochCrossing : Crossing D where
  prim := epochPrim D.d
  emb a := a.1.toPhysical I (epochPoint I c a)
  dom := interior {a | EpochOK I c a}

variable {I c}

lemma epochOK_of_mem {a} (ha : a ∈ (epochCrossing I c).dom) : EpochOK I c a :=
  interior_subset ha

/-- API for crossing sections. -/
structure CrossingAPI : Prop where
  change {D : Dim} {I : D.Idx} {c : Crossing D} (hc : c.Valid I) (A s) :
    (c.change I A s).Valid I
  change_one {D : Dim} {I : D.Idx} {c : Crossing D} (hc : c.Valid I) : c.change I 1 c.prim = c
  epoch {D : Dim} (I : D.Idx) (c : EpochCut) : (epochCrossing I c).Valid I
  mem {D : Dim} {I : D.Idx} {c : EpochCut} {a : D.Args}
      (hg : a.1.Good I a.2.1) (hc : c.At (a.loc I)) (hf : a.1.1 = 0) :
    a ∈ (epochCrossing I c).dom
  epochH_zero {D : Dim} (I : D.Idx) (c : EpochCut) {a : D.Args} (h : a.1.delta = 0) :
    epochH I c a = -1 / 2
  read {D : Dim} {I : D.Idx} {c : EpochCut} {a : D.Args}
      (hp : Slot.Phys a.1) (ha : a ∈ (epochCrossing I c).dom) :
    I.read c.split (a.1.w.mass I) a.1.lam ((epochCrossing I c).emb a) =
      (a.1.internalMap I a.2.1 (c.pt (epochH I c a, a.loc I)), a.2.1.1)

end OAI.MathematicalPhysics.NewtonianGravity.Three
