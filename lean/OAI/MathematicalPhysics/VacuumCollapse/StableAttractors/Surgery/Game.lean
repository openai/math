module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Collar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image

/-!
# Adjoining an exterior ([V] N4–5)

We separate the construction from its use. After the collar, one solves
the exterior problem on its own, enforcing agreement with the collar
solution in a neighborhood of the rim. Gluing produces a pair of metrics
on the original cylinders. The same interface works at two very different
wave sizes: in stabilization and site preparation.

* `Addon`: task of solving in enlarged exterior, common interface
  (what else we need depends on application).
* `rig`: setup for final nonlinear wave correction (both cases).
* `Return`: core properties of assembled station.
* `Game`: **site preparation** interface. Player 1 provides the rim
  and collar. Player 2 supplies an exterior solution with the
  requested Hessian smallness (`SoftHess`). Player 1 returns the
  station, also soft.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Focus

variable {c : Source.Config}

/-- Exterior solution up to the rim `r.R`, with collar solution `u`. -/
structure Annex (s : Station c) (r : Rim) (u e : TenF) : Prop where
  periodic : Cyl.Periodic e s.L
  reg : COn ((5*c.M : ℕ) : ℕ∞) e (tube r.R)
  wave : ∀ x ∈ tube r.R, (r.law s.toBackground).F e x = 0
  stable : Wave.Dies ((r.law s.toBackground).linF e) 30 .supp (ball r.R) 0 s.L
  match_rim : ∀ x, |rad x - r.R| ≤ r.d / 8 → e x = u x

/-- Add-on requirements; `u` will be the pull of the collar. -/
structure Addon (s : Station c) (r : Rim) (K : Scale) (u e : ℋ TenF) : Prop where
  annex : Ev (Annex s r u e)
  small : ∀ w : List (Fin 4), w.length ≤ 1 →
    ∀ x : ℋ (X 4), Ev (x ∈ tube r.R) →
      K.Bd (-0.1) (pds w e x - pds w (r.metric s.toCoreModel) x)
  poly : ∀ w : List (Fin 4), w.length ≤ 100 →
    ∀ x : ℋ (X 4), Ev (x ∈ tube r.R) → K.Modt (pds w e x)

namespace Rim

/-- Setup for final correction. -/
def rig (r : Rim) (s : Station c) : Correct.Rig where
  q := 6 * c.M
  r := r.R - r.d / 8
  R := r.R
  buffer := r.R + r.d / 4
  L := s.L
  par := r.par s.toBackground
  g := r.metric s.toCoreModel

/-- Correction setup and retarded estimate at base. -/
structure Rigged (r : Rim) (s : Station c) : Prop where
  sound : (r.rig s).Sound
  base : ∃ D ≥ 1, (r.rig s).Retarded (r.rig s).g D

end Rim

/-- Trace solution on collar, in enlarged outer coordinates. -/
abbrev Rim.trace (r : Rim) : TenF → TenF := pullTen r.back

/-- The choice of collar, and accompanying estimates. -/
structure Prepared (j : Job c) (K : Scale) (b η : ℝ)
    (p : ℋ (Aug.Play c)) (r : Rim) (f : ℋ TenF) : Prop
    extends Collar j.root j.D K b η p r f where
  rigged : r.Rigged j.root
  trace : Ev (CollarTrace j.root r (r.trace f))
  /-- The nodes are away from the enlarged overlap. -/
  away : ∀ x : ℋ (X 4), Ev (x ∈ r.near) → Job.Away j.nodes (p.psi x)

/-- The output after supplying an exterior solution. -/
structure Return (j : Job c) (p : Aug.Play c) (S : Station c) : Prop where
  good : S.Good
  stable : S.Stable
  period : S.L = j.root.L
  par : S.par = j.root.par
  rates : S.v = p.rates
  slots : S.slots = p.slots
  profile : S.profile = p.profile
  agree : EqOn (S.g .inner) p.g p.domain

/-- Envelope for the Hessian comparisons. -/
structure SoftSignal (j : Job c) (p : Aug.Play c) (r : Rim) (e : TenF) (w : ℝ → ℝ) : Prop where
  wedge : ∀ x ∈ p.domain, dist (hes4 p.g x) (hes4 (j.root.g .inner) x) ≤ w (x 0)
  ext : ∀ x ∈ tube r.R, dist (hes4 e x) (hes4 (r.rig j.root).g x) ≤ w (x 0)
  skirt : ∀ x ∈ tube r.R, 0.5 ≤ rad x →
    dist (hes4 e x) (hes4 (r.rig j.root).g x) ≤ w (r.back x 0)

/-- Integrated Hessian comparison for milder insertions. The cross-bound
is an exterior comparison still measured on interior time slices. -/
def SoftHess (j : Job c) (p : ℋ (Aug.Play c)) (r : Rim) (e : ℋ TenF) : Prop :=
  ∀ ε : ℝ, 0 < ε → Ev (
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t, (∫ u in t..t+1, w u) ≤ ε) ∧
      SoftSignal j p r e w)

/-- Surgery proposition for the site preparation. The exterior solution
itself is built separately. -/
def Game (j : Job c) (K : Scale) (p : ℋ (Aug.Play c)) : Prop :=
  ∃ (η : ℝ) (r : Rim) (f : ℋ TenF), Prepared j K 2.25 η p r f ∧
    ∀ e : ℋ TenF,
      Addon j.root r K (r.trace f) e → SoftHess j p r e →
      ∃ S : ℋ (Station c), Ev (Return j p S) ∧
        ∀ ε : ℝ, 0 < ε → Ev (j.root.soft ε S)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
