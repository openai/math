module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

/-!
# Variation data in the interior

Criteria on the raw variation fields, permitting transfer to registered
short decks in the interior. We test in the wedge at level 58, on:

* the macro region, testing anywhere away from the axis by inverse-subpower;
* the fronts, testing down to the minimum depth required in mild optical charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H chart chartInv drum rimWidth tuned uTubeOn album)

variable [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Base rate for variation profiles, upstream of the (more lax)
rate used for optical envelope bounds. -/
def profileCap [Cur] : ℝ := H.val ^ Epoch.tiny 71_000_000

namespace Profile

open Wedge

/-- Macroscopic part of the tests, in aligned coordinates. -/
def bulk (x : ℋ (X 4)) : Prop :=
  Ev (x ∈ (drum 58).wedge) ∧ K.Lo 0 ‖(drum 58).rel x‖

/-- Remaining, near-axis tests, in aligned coordinates. -/
def front (x : ℋ (X 4)) : Prop :=
  (¬ K.Lo 0 ‖(drum 58).rel x‖) ∧
  Ev (let D := drum 58; x ∈ D.wedge ∧
    H.val ^ (-Epoch.big 47_120_000) ≤ D.ρ x ∧
    -0.6 * rimWidth * D.ρ x ≤ D.v x)

/-- In cylinder coordinates. -/
def sees (p : ℋ (X 4)) : Prop := bulk (chartInv p) ∨ front (chartInv p)

/-- Derivative cost for host variations in a comoving box. -/
def cost [Cur] (x : X 4) : X 4 :=
  let D := drum 58
  X.cons profileCap (X.cons profileCap (fun i => profileCap / tVec D.b (D.ρ x) i))

/-- The trace of the difference `f-h` on one tape. -/
def Trace (size : ℋ ℝ) (h f : ℋ (X 4 → E)) (l : ℋ Kit.Lens) (a : ℋ (Readout E)) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ (album l).box) →
    let y : ℋ (X 4) := album.place (uTubeOn tuned) l x
    sees y → Readout.At K profileCap a (album l) x (f y - h y) size

end Profile

/-- A variation in cylinder coordinates `f`, with host part `h`. -/
structure Profile (size : ℋ ℝ) (h f : ℋ (X 4 → E)) : Prop where
  host_bulk (x : ℋ (X 4)) (hx : Profile.bulk x) :
    K.g.Sym ⊤ (h ∘ chart) x (fun _ => profileCap) size
  host_front (x : ℋ (X 4)) (hx : Profile.front x) :
    K.g.Sym ⊤ (h ∘ chart ∘ (drum 58).boxMap x) ((drum 58).boxPt x) (Profile.cost x) size
  off (p : ℋ (X 4)) (hp : Profile.sees p) :
    Ev (p ∉ album.zone (uTubeOn tuned) → f p = h p)
  trace (l : ℋ Kit.Lens) (hl : Ev l.Ok) :
    ∃ a, Profile.Trace size h f l a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
