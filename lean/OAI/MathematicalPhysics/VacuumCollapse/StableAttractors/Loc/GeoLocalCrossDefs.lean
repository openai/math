module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Harmonic gauges around a spacelike slice

The slice lies at time `t` in a temporal chart for the metric g.
Solve for harmonic coordinates Y from canonical wave data there
(identity, unit normal mapped to first basis vector). Then F is
the inverse and H is the metric in the new coordinates (w packs
it using the convention of `ER`).

* `Left`/`Right`: promises in old/new coordinates.
* `Ready`/`Prepared`: the reduced Einstein wave system and data
  we expect in the new coordinates.

For crossings see `CrossAPI`. For proofs see `Gauge`, `Local`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Wave ER

/-- Componentwise scalar wave operator in acceleration form. -/
def scalar (g : Field4) : LinearEq (Fin 4) := fun x =>
  (wpOf (g x), fun
    | none, _, _ => 0
    | some i, a, b => if a = b then
        ((g x).inv 0 0)⁻¹ * (g x).trace (christ g x i)
      else 0)

/-- Initial coordinate-time velocity ensuring the normal condition. -/
def launch (g : Field4) (x : X 4) : X 4 := X.cons (g x).lapse (g x).shift

/-- Properties of the canonical harmonic coordinates to order `k+1`
(typically `k = N-15 ≥ 20` when g has N derivatives). -/
structure Solve (k : ℕ∞) (g : Field4) (t : ℝ) (Y : X 4 → X 4) (x : X 4) : Prop where
  high : 20 ≤ k
  temp : TemporalAt (k+1) g x
  reg : CAt (k+1) Y x
  wave : pds [0, 0] Y x = (scalar g x).acc Y x
  init : x 0 = t → Y x = x ∧ pd 0 Y x = launch g x

/-- The two directions of a harmonic coordinate change, and
the new metric in packed form. -/
structure Harm where
  Y : X 4 → X 4
  F : X 4 → X 4
  w : TenF

def Harm.H (A : Harm) : Field4 := tensor A.w

/-- Properties of the change at a point in the old coordinates. -/
structure Left (k : ℕ∞) (g : Field4) (t : ℝ) (A : Harm) (p : X 4) : Prop
    extends Solve k g t A.Y p where
  inverse : A.F (A.Y p) = p
  side : t ≤ A.Y p 0 ↔ t ≤ p 0
  strict : t < A.Y p 0 ↔ t < p 0
  iso : Iso g A.H A.Y p

/-- Properties in the new coordinates. -/
structure Right (k : ℕ∞) (g : Field4) (t : ℝ) (A : Harm) (q : X 4) : Prop where
  high : 20 ≤ k
  reg : CAt k A.F q
  side : t ≤ A.F q 0 ↔ t ≤ q 0
  strict : t < A.F q 0 ↔ t < q 0
  inverse : A.Y (A.F q) = q
  iso : Iso A.H g A.F q
  old : TemporalAt k g (A.F q)
  temp : TemporalAt k A.H q
  trace : ∀ i, (A.H q).trace (christ A.H q i) = 0
  vacuum : ∀ {Λ}, Einstein Λ g (A.F q) → Einstein Λ A.H q
  fixed : q 0 = t → A.F q = q
  velocity : q 0 = t → pd 0 A.F q = (g q).normal
  value : q 0 = t → A.H q = Mat.adm 1 0 (g q).slice
  data_eq : q 0 = t → data A.H t q.tail = data g t q.tail

/-- Convenient to request on a set represented in both systems:
`p` is used in old and new coordinates independently. -/
def GoodAt (k : ℕ∞) (g : Field4) (t : ℝ) (A : Harm) (p : X 4) : Prop :=
  Left k g t A p ∧ Right k g t A p

/-- Frozen settings for pure harmonic gauge. -/
def pureGauge (Λ : ℝ) : Frozen := ⟨fun _ => 0, fun _ => Λ, fun _ => 0⟩

def value (h : X 3 → Mat 3) (x : X 3) : Ten ℝ := pack (Mat.adm 1 0 (h x))

def vel (h k : X 3 → Mat 3) : X 3 → Ten ℝ :=
  sliceVelocity (value h) k (fun _ => 0)

/-- Reduced equation and classical regularity, pointwise. -/
structure Ready (Λ : ℝ) (w : TenF) (p : X 4) : Prop where
  reg : CAt 3 w p
  temp : Temporal (tensor w p)
  wave : pds [0, 0] w p = (pureGauge Λ).qeq.acc w p

/-- Slice data completion for harmonic coordinates, pointwise. -/
def Prepared (w : TenF) (t : ℝ) (h k : X 3 → Mat 3) (x : X 3) : Prop :=
  w (X.cons t x) = value h x ∧
  pd 0 w (X.cons t x) = vel h k x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
