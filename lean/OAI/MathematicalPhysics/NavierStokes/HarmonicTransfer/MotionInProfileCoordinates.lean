module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WideDefinition

/-!
# Motion in profile coordinates

The same horizontal fields and operations as in Lane.Basic but after
playing packets and including any wide-angle components in the wake.
Coordinate order `t,z,θ,ψ,y,q`. Here `ψ` is a dummy or phase coordinate;
`y` is cell index; `q` strip coordinate.

This file also defines small costed residuals allowed in those equations,
and an auxiliary retarded transport requirement.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField TrigonometricField
open scoped FastPack

variable [Scale]

abbrev QSite := ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡

/-- Strip motion in profile coordinates, including mass. -/
abbrev Motion (a : Tile QSite := physQ) := (TrigonometricField a × TrigonometricField a) ×
    TrigonometricField a × TrigonometricField a

section

variable {a : Tile QSite}

namespace FastPack

fast_stage (Motion a)

end FastPack

namespace Motion

abbrev da : TrigonometricField a →L[𝓒] TrigonometricField a := pd ((((0, 1), 0), 0), 0)
abbrev dq : TrigonometricField a →L[𝓒] TrigonometricField a := pd (0, 1)

variable (l : Motion a)

/-- Axial velocity, in boosted frame. -/
abbrev u := l.1.1

/-- Angular velocity. -/
abbrev v := l.1.2

/-- Fiber component of velocity, `dq/dt`. -/
abbrev w := l.2.1

/-- Mass per unit parameter height, per `dz da dq`. -/
abbrev m := l.2.2

/-- Axial flux. -/
def j : TrigonometricField a := l.m * l.u

/-- Material derivative. -/
def D (f : TrigonometricField a) : TrigonometricField a :=
  dt f + l.u * dz f + l.v * da f + l.w * dq f

/-- Radial acceleration divided by radius. -/
def rr (Y : TrigonometricField a) : TrigonometricField a :=
  let inv := Ring.inverse (2 * Y)
  l.D (l.D Y) * inv - (l.D Y * inv) ^ 2 - l.v ^ 2

/-- Radial pressure increment density, raw (unreduced). -/
def g (Y : TrigonometricField a) : TrigonometricField a := -(l.m * l.rr Y)

/-- Unstressed residuals in boosted frame.

`pz,pa` are to represent derivatives of pressure along the strip at fixed `y,q`.
-/
def res (Y pz pa : TrigonometricField a) :
    TrigonometricField a × TrigonometricField a × TrigonometricField a :=
  (l.D l.u + pz + l.rr Y * dz Y,
   l.D (2 * Y * l.v) + pa + l.rr Y * da Y,
   dt l.m + dz l.j + da (l.m * l.v) + dq (l.m * l.w))

open Set HarmonicTransfer.Frame in
/-- Material derivative at a point with real velocity. -/
lemma D_apply (f : TrigonometricField a) {x} (hx : x ∈ a.dom) {U V W : 𝓡}
    (hu : l.u x = U) (hv : l.v x = V) (hw : l.w x = W) :
    l.D f x = dirDerivWithin univ (((((1, U), V), 0), 0), W) f x := by
  have dir : (((((1, U), V), 0), 0), W) =
      (et : QSite) + U • ez + V • ((((0, 1), 0), 0), 0) + W • (0, 1) := by
    simp [Frame.et, Frame.ez]
  simp only [D, da, dq, dt, dz, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, pd_apply _ _ hx,
    hu, hv, hw, dir, dirDerivWithin, map_add, map_smul]
  simp only [Algebra.smul_def]

omit [Scale] in
/-- Converting between flux divergence and advection. -/
lemma cont_expand {R : Type*} [CommRing R] (m u v w t : R) (z a q : R → R)
    (hz : z (m * u) = z m * u + m * z u)
    (ha : a (m * v) = a m * v + m * a v)
    (hq : q (m * w) = q m * w + m * q w) :
    t + z (m * u) + a (m * v) + q (m * w) =
      t + u * z m + v * a m + w * q m + m * (z u + a v + q w) := by
  rw [hz, ha, hq]; ring

lemma cont_expand_fld {b} (m u v w : TrigonometricField b) :
    dt m + dz (m * u) + da (m * v) + dq (m * w) =
      dt m + u * dz m + v * da m + w * dq m + m * (dz u + da v + dq w) :=
  cont_expand _ _ _ _ _ dz da dq (pd_mul ..) (pd_mul ..) (pd_mul ..)

end Motion

end


section

/-- The strips contributing to the released moments. -/
def awake (b : Block) (i : Strip) : Bool :=
  decide (AxisymmetricTransport.banked b i ∨ AxisymmetricTransport.padded b i)

/-- Real fields with strip-dependent symbol bounds (including the cost
bound `k` with startup weight). On compact-speed strips this includes
speed microstructure; even wide trains are allowed. Elsewhere we just
use the macro algebra. -/
structure TrackFit (w : Width) (s : Track) (f : PhysQ) (k : ℝ) : Prop where
  real : star f = f
  compact_bound : s = .compact → TrainBound w f pWeight k
  pale : s ≠ .compact → ∃ g : Qpkt, Packet.Pale w g k ∧ g.playQ = f

/-- Per-strip residuals. -/
abbrev Scratch := (PhysQ × PhysQ) × PhysQ × PhysQ × PhysQ

namespace Scratch

variable (s : Scratch)

/-- Area adjustment. -/
abbrev Y := s.1.1

/-- Pressure adjustment (unreduced). -/
abbrev p := s.1.2

/-- Momentum (axial and angular), then continuity. -/
abbrev force := s.2

abbrev fz := s.force.1
abbrev fa := s.force.2.1
abbrev fm := s.force.2.2

end Scratch

abbrev Marks := Block → Strip → Scratch

namespace FastPack
fast_stage Scratch
fast_stage Marks
end FastPack

abbrev scratchRadius : ℝ := Real.exp (-1e33)
abbrev thinRadius : ℝ := Real.exp (-2e33)
/--
Momentum and continuity allowances have a different ordering
relative to the scratch geometry corrections. Momentum can absorb
their effects; continuity needs to keep passive strips extremely thin.
-/
abbrev forceRadius : ℝ := Real.exp (-9e32)
abbrev continuityRadius : ℝ := Real.exp (-3e33)

/-- Admissible scratch at track `s` and width `w`. Forces also in the
appropriate strip class; retarded. Only in the wide trial may we use
nonzero forces. -/
structure Scratch.Good (w : Width) (s : Track) (x : Scratch) : Prop where
  Y : TrackFit w s x.Y scratchRadius
  p : TrackFit w s x.p scratchRadius
  fz : TrackFit w s x.fz forceRadius
  fa : TrackFit w s x.fa forceRadius
  fm : TrackFit w s x.fm continuityRadius
  sil_Y : TrigonometricField.Silent x.Y
  sil_p : TrigonometricField.Silent x.p
  sil_z : TrigonometricField.Silent x.fz
  sil_a : TrigonometricField.Silent x.fa
  sil_m : TrigonometricField.Silent x.fm
  /-- No momentum or continuity residual for narrow lanes. -/
  dry : w = .narrow → x.force = 0

def Marks.Good (w : Width) (a : Marks) : Prop :=
  ∀ b i, Scratch.Good w (track b i) (a b i)

end

/-!
## Scalar transport

So that we can backtrack through the wake, require horizontal solutions
to come with a retarded right inverse on silent fields of the appropriate
scale. Besides pure material transport we transport an **inverse Jacobian**
of material labels (spin; Jacobian of forward flow). Its product with a density (solving continuity) is
materially conserved. Back coordinates are used when constructing thread
stress.
-/

namespace Motion

variable {a : Tile QSite} (l : Motion a)

def div : TrigonometricField a := TrigonometricField.dz l.u + da l.v + dq l.w

def op (spin : Bool) (f : TrigonometricField a) : TrigonometricField a :=
  l.D f - if spin then l.div * f else 0

end Motion

/-- Forcings (or solutions) with the necessary cost, reality, retardation. -/
def Ticket (w : Width) (t : Track) (r : ℝ) : Set PhysQ :=
  {f | TrackFit w t f r ∧ TrigonometricField.Silent f}

abbrev saddleRadius : ℝ := Real.exp 1e30

/-- Solve retarded transport along any of the motions in `S`, charging
`saddleRadius` times the ticket price of the input. Either pure material
transport (`spin = false`), or the same with potential `-div`
(`spin = true`). Restricted regularity required only at wide width. -/
def Saddle (w : Width) (t : Track) (S : Set Motion) : Prop :=
  ∀ spin : Bool, ∃ F : Motion × PhysQ → PhysQ, ∀ r : ℝ,
    (∀ l ∈ S, ∀ f ∈ Ticket w t r,
      l.op spin (F (l, f)) = f ∧ F (l, f) ∈ Ticket w t (saddleRadius * r)) ∧
    (w = .wide → RigOn F (S ×ˢ Ticket w t r))

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
