module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train

/-!
# Tube correction interface for surgery

Over one slab, possibly long. The room for the ambient wave is a
little larger than the domain. Weight `w(t)=exp(−d t)`, d≥0.
For a trial retarded field v with low cost of H¹ and wave operator,
the residual to be corrected is e. It equals the potential
discrepancy applied to v on the tubes. Off the tubes it is small.
We construct y localized on the tubes with P y ≈ −e.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train

set_option autoImplicit false

open ER Wave Set MeasureTheory

/-- Auxiliary principal symbol, enforcing the eikonal. -/
def adjusted (q : WP) (ξ : X 4) : WP :=
  let r := q.ell.bil ξ ξ / (∑ i : Fin 3, ξ i.succ ^ 2)
  (fun i j => q.c i j + if i = j then r else 0, q.d)

def Packet.opt (p : Packet) (x : X 4) : WP :=
  adjusted (wp (p.slow x)) (grad4 p.φ x)

def room (a t R : ℝ) := {x : X 4 | x 0 ∈ Icc a t} ∩ Cyl.tube R

def nwt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (S : Set (X 4)) (f : X 4 → E) : ℝ :=
  norm2 (volume.restrict S) fun x => Real.exp (-d * x 0) • f x

/-- Retarded strictly inside slab. -/
def late (a : ℝ) (D : Set (X 4)) (u : TenF) : Prop :=
  ∃ a' > a, ∀ x ∈ D, x 0 ≤ a' → u x = 0

def princWP (q : X 4 → WP) (u : TenF) : TenF :=
  fun x => pd 0 (pd 0 u) x - (q x).acc u x

/-- Packet launched in good time, or launched when the amplitude
is particularly small. -/
def Packet.begins (p : Packet) (k a : ℝ) (D : Set (X 4)) : Prop :=
  p.lo 0 < a ∨ ∀ x ∈ D ∩ p.image, x 0 ≤ p.lo 0 + 1 →
    ∀ θ, Jets 3 p.V (x, θ) (k⁻¹ ^ 2)

/-- Geometry of a train and ambient principal part for the surgery case. -/
structure Frame (k H a t : ℝ) (D : Set (X 4)) (b g : TenF) (r s : Frozen)
    (ps : Finset Packet) (q : X 4 → WP) : Prop where
  duration : a < t
  compact : IsCompact D
  area : D ⊆ room a t 1
  ref : ∀ x ∈ D, Jets 2 b x H ∧ Safe (b x) H
  settings : ContinuousOn r.data D ∧ ContinuousOn s.data D
  small : ∀ x ∈ D, ‖r.data x‖ ≤ H ∧ ‖s.data x - r.data x‖ ≤ size k
  reg : COn 2 g D
  safe : ∀ x ∈ D, Safe (g x) H
  models : ∀ p ∈ ps, p.Models k H b g s D
  times : ∀ p ∈ ps, p.begins k a D ∧ t < p.hi 0
  radius : ∀ p ∈ ps, p.image ⊆ Cyl.tube 1
  disjoint : PairwiseDisjoint (ps : Set Packet) (fun p => p.image)
  ambient : ∀ x ∈ room a t 2, Jets 1 q x H
  opt : ∀ p ∈ ps, ∀ x ∈ room a t 2 ∩ p.image, ‖p.opt x - q x‖ ≤ H / k

def CanMend (k H : ℝ) : Prop :=
  ∀ {a t d : ℝ} {D : Set (X 4)} {b g : TenF} {r s : Frozen}
      {ps : Finset Packet} {q : X 4 → WP} {v e : TenF},
    Frame k H a t D b g r s ps q →
    d ∈ Icc 0 H →
    COn 2 v (room a t 2) →
    late a (room a t 2) v →
    nwt d (room a t 2) (first v) ≤ H →
    nwt d (room a t 2) (princWP q v) ≤ H →
    ContinuousOn e D →
    (∀ p ∈ ps, ∀ x ∈ D ∩ p.image, e x = pot r b v x - pot s g v x) →
    (∀ x ∈ D, (∀ p ∈ ps, x ∉ p.image) → ‖e x‖ ≤ k ^ (-(1/100 : ℝ)) * ‖v x‖) →
    ∃ y : TenF, COn 2 y D ∧ late a D y ∧
      (∀ x ∈ D, y x ≠ 0 → ∃ p ∈ ps, x ∈ p.image) ∧
      nwt d D (first y) ≤ k ∧
      nwt d D (s.linF g y + e) ≤ 1/10

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train
