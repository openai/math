module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import OAI.NumberTheory.Langlands.Fr.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# Observation of framed lattices

API specification, `sensors:observation` (P1), `axes:observe` (P5).
A `Pickup` contains the physical model and the observation variable (valued
in the top lattice). If the pickup receives a framed path `M`, its
observations `Z M t` are well-defined, forming a ray of direction `dir M`.

The interface assumes `Player P.meter w`: model and entropy laws at rate
`w`. `P.Receives M` bundles also the regularity hypotheses on `M`. To
check reception it suffices to exhibit a single precision at a single time,
with struck catalyst (entropy 0); in particular this follows from
uniformity of the observation at that precision. `P.Common M N` (existence
of a common received lower lattice) implies that all mutual distances are
exactly preserved, giving the polarization formula rather than just one
inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticIntersections

open EN Lab LatticeModifications Period ArithmeticShtukas.Pulse

structure Pickup (p : Nat.Primes) (G : Geo finiteKit) (A : Lab finiteKit)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  meter : Meters.PhysicalModel p G
  g : GL ι ℚ_[p.val]
  z : A → lat g

namespace Pickup

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Pickup p G A ι)
section
variable (M N : ℝ → Fr p ι) (b : GL ι ℚ_[p.val]) (t : ℝ)

abbrev D := ALab.ofFinite (Rel P.g b)

/-- The framed digit path experiment. -/
abbrev X : State G (P.D b).lab :=
  P.meter.read (P.D b) (path P.g b M t)

abbrev view (a : A) : P.D b := digit P.g b (P.z a)

abbrev map : Map A (P.D b).lab := ⟨P.view b, True.intro⟩

def Even : Prop :=
  ∀ d, ∃ e : Equiv.Perm A, ∀ a, P.view b (e a) = P.view b a + d

/-- Entropy vanishes at scale `t`, precision `b`. -/
abbrev Strikes : Prop := Struck (listen (P.D b) (P.view b) (P.X M b t))

/-- `P` receives framed lattice `M` on some scale and precision. -/
structure Receives : Prop extends Inside P.g M where
  strikes : ∃ t > 0, ∃ b, Bounds P.g b M t ∧ P.Strikes M b t

/-- Common lower (smaller lattice). -/
def Common : Prop :=
  ∃ K, P.Receives K ∧ (∀ t, SubTo t K M) ∧ (∀ t, SubTo t K N)

/-- Observed state (assuming reception). -/
def Z : State G A :=
  Classical.epsilon fun x =>
    ∃ b', Bounds P.g b' M t ∧ Heard (P.D b') (P.view b') t (P.X M b' t) x

def dir : Tits (State G A) :=
  Classical.epsilon fun ξ => ∀ s, 0 ≤ s → ξ.ray 0 s = P.Z M s

/-- RHS of unequal-times polarization (per unit). -/
def overlap (s r : ℝ) : ℝ :=
  (s-r) * twin P.g M N r + 2 * ∫ u in (0 : ℝ)..r, twin P.g M N u

end

/-- Observation laws for `P`. -/
structure Laws (w : ℝ) : Prop where
  player : Player P.meter w
  exists_bounds {M} (h : Inside P.g M) (t : ℝ) : ∃ b, Bounds P.g b M t
  twin_mono {M N} (h : Inside P.g M) (h' : Inside P.g N) {s t : ℝ}
      (hs : 0 ≤ s) (hst : s ≤ t) : twin P.g M N s ≤ twin P.g M N t
  twin_sub {M N} (h : Inside P.g M) (h' : Inside P.g N) {t : ℝ}
      (ht : 0 ≤ t) (hn : SubTo t M N) : twin P.g M N t = t * rate P.g N

  -- Reception
  uniform {M b t} (ht : 0 ≤ t) (hb : Bounds P.g b M t) (he : P.Even b) :
    P.Strikes M b t
  sub {M N} (h : P.Receives M) (h' : Inside P.g N) {t : ℝ}
      (ht : 0 < t) (hn : SubTo t M N) : P.Receives N
  heard {M} (h : P.Receives M) {t b} (ht : 0 ≤ t) (hb : Bounds P.g b M t)
      {T} (hT : t ≤ T) :
    Heard (P.D b) (P.view b) T (P.X M b t) (P.Z M t)

  -- Further through-catalyst rules
  emit {M} (h : P.Receives M) {t b} (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    Emit (P.D b) (P.map b) (P.Z M t) (P.X M b t)
  push {M} (h : P.Receives M) {t b} (ht : 0 ≤ t) (hb : Bounds P.g b M t)
      {K : Lab finiteKit} (e : Gate A ((P.D b).lab.prod K))
      (he : ∀ a, (e a).1 = P.view b a) :
    push e (P.Z M t) = P.X M b t ⊗ₑ 0

  -- Individual ray
  low {M} (h : P.Receives M) {t : ℝ} (ht : 0 ≤ t) :
    LowAll (P.Z M t) 0
  lon {M} (h : P.Receives M) {t : ℝ} (ht : 0 ≤ t) :
    EN.lon (P.Z M t) = t * w * rate P.g M
  ray {M} (h : P.Receives M) {t : ℝ} (ht : 0 ≤ t) :
    (P.dir M).ray 0 t = P.Z M t
  speed {M} (h : P.Receives M) :
    dist (P.dir M) 0 ^ 2 = w * rate P.g M

  -- Pairings
  overlap_le {M N} (h : P.Receives M) (h' : P.Receives N) {s t : ℝ}
      (ht : 0 ≤ t) (hst : t ≤ s) :
    w * P.overlap M N s t ≤ pairing (P.Z M s) (P.Z N t)
  overlap_eq {M N} (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N) {s t : ℝ}
      (ht : 0 ≤ t) (hst : t ≤ s) :
    pairing (P.Z M s) (P.Z N t) = w * P.overlap M N s t

end Pickup

class Observation : Prop where
  laws {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
      {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pickup p G A ι)
      {w : ℝ} : Player P.meter w → P.Laws w

end OAI.NumberTheory.Langlands.Fr
