module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.AxleGear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Schedule
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery

/-!
# Bearing: edge equations vs matches at a drive

Predicate projected from Gait API. This compares:
* Gear (analytic test; through representatives before zoom; eventually in
  the transfer every row of the batch must pass),
* Match (horizontal equation on a pair of H¹ terms).

The depth on the left vertex x is k(n), on y given by
`following` (determined by depth and label); frequency p=2^k(n).
We take cheap sequences of labels, with controlled depth (Drive).
For p large compared to n (High p-regime, 5n≤4p), Gear implies Match.
For 3p=2n (Probe), Match implies Gear. These are *not* converse
propositions at the same parameters!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  {W : D.Swivel dye} {R : Rates K} {I : Batch} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (rot : Rotor K p J)

/-- Gear, tested on transfer rows. -/
def Engaged (I : Batch) (r : Echo.Radar K J) (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ)
    (u : d.Rack B T U I J x k) (v : d.Rack B T U I J y (following l k)) : Prop :=
  ∀ᶠ ω in U.env, ∀ i : I (U.idx ω),
    (U.rep u ω i, U.rep v ω i) ∈ d.Gear dye B.bass T r x y (l (U.idx ω)) (k (U.idx ω))

local notation:max "rackIce " x:arg k:arg => Zoom.ice U (rack d B T I J x k)
local notation "broadcast" => emit (J := J) d B T U W R I

/-- Main Gear-to-REC comparison on page representatives. -/
structure Bearing : Prop where
  /-- Even if Gear is tested on the two inputs after multiplying by
  a common denominator. -/
  grow {x y} : x ≠ y → ∀ {l k}, Drive l k → High k →
    ∀ {u v}, u ∈ rackIce x k room → v ∈ rackIce y (following l k) room →
    ∀ {z}, Den z →
    d.Engaged B T U I (rot.radar R S) x y l k (U.hz _ z u) (U.hz _ z v) →
    d.Match (bat.fleet.roll rot) x y l k (broadcast x k u) (broadcast y _ v)
  probe {x y} : x ≠ y → ∀ {l k}, Drive l k → Probe k →
    ∀ {u v}, u ∈ rackIce x k room → v ∈ rackIce y (following l k) room →
    d.Match (bat.fleet.roll rot) x y l k (broadcast x k u) (broadcast y _ v) →
    d.Engaged B T U I (rot.radar R S) x y l k u v

variable {d B T U bat rot}

lemma Bearing.high (h : d.Bearing B T U bat rot)
    {x y} (ne : x ≠ y) {l k} (dr : Drive l k) (hi : High k)
    {u v} (hu : u ∈ rackIce x k room) (hv : v ∈ rackIce y (following l k) room)
    (e : d.Engaged B T U I (rot.radar R S) x y l k u v) :
    d.Match (bat.fleet.roll rot) x y l k (broadcast x k u) (broadcast y _ v) := by
  apply h.grow ne dr hi hu hv Den.one
  rwa [map_one, map_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
