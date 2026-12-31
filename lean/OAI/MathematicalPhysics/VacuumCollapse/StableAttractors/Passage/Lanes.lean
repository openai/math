module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft

/-!
# Ruling lanes

Interface splitting TubeAPI: the site construction uses the aiming
of rulings as a black box. The open periodic lanes of allowed ruling
momenta may be requested within any aperture around the mark. On
the unit sphere their closure remains separated from the marked
direction by a margin r > 0.

Aim at both horizons is ensured provided:
* Working at any sufficiently soft-perturbed station.
* τ and δ small, B large.
* Launch in lane closure, inside H, close to mark.
* Guide directions close to marked as well, but their displacement from
  marked direction MUCH bigger than the offset of launch position and soft error.

All "small" conditions use the same margin r.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl Ray

structure Lanes where
  lane : ℝ → Set (X 3)
  r : ℝ

namespace Lanes

variable (l : Lanes) {c : Source.Config}

def Openings : Set (ℝ × X 3) := {a | a.2 ∈ l.lane a.1}

/-- Distance in unit momentum at time u. -/
def miss (S : Station c) (u : ℝ) (p : X 3) :=
  dist p (ang (S.mark.z u).2)

/-- Offset of launch position. -/
def offset (S : Station c) (u : ℝ) (x : X 3) :=
  dist x (S.mark.z u).1

/-- Conditions on the lane itself, including separation at its closure. -/
structure Band (S : Station c) (aperture : ℝ) : Prop where
  pos : 0 < l.r
  periodic : Function.Periodic l.lane S.L
  isOpen : IsOpen l.Openings
  nonempty (t) : (l.lane t).Nonempty
  ne (t) : 0 ∉ l.lane t
  cone (t) (p) (s : ℝ) : p ∈ l.lane t → 0 < s → s • p ∈ l.lane t
  bound (t p) : (t, p) ∈ closure l.Openings → len p = 1 →
    miss S t p ∈ Ioo l.r aperture

/-- Rulings launched in the lane (up to closure) are well aimed. -/
structure Works (S : Station c) : Prop where
  aim {T : Station c} (ht : T.Winds) {ε} (he : ε ≤ l.r) (hs : Station.soft ε S T)
      {d : Design} (hτ : d.τ ≤ l.r) (hδ : d.δ ≤ l.r) (hB : l.r⁻¹ ≤ d.B)
      {u : ℝ} {z : Phase 3} (hz : freq z = 1) (hx : offset S u z.1 ≤ l.r)
      (hl : (u, z.2) ∈ closure l.Openings)
      (hi : gap (T.H .inner) (event u z) < 0)
      (hg : ∀ p, len p = 1 → d.Guide (event u z) p →
        miss S u p ≤ l.r ∧ ε + offset S u z.1 < l.r * miss S u p) :
      ∃ stop, Aimed c.count T.G T.H T.zoom d u z stop

end Lanes

def HasLanes {c : Source.Config} (S : Station c) : Prop :=
  ∀ a > 0, ∃ l : Lanes, l.Band S a ∧ l.Works S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
