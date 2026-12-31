module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLag

/-!
# Escape test (Passage.1)

Use a single *arc* in lieu of constructing the integral surface.
A horizontal arc from the pole (tangent to the fast contact plane)
lands on a ray passing the indicated rank tests and actually crossing
the cap-side horizon. We don't build a past-side sign of gap into the
test; see `PersistAPI` for how this follows from rate hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl Ray

/-- Closed interval decomposes into good patches with at most `n` separators.
Used when `a ≤ b`. -/
def Patches (ok : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0, a, b => ok a b
  | n+1, a, b => ok a b ∨ ∃ c ∈ Icc a b, ok a c ∧ Patches ok n c b

def fastI (g : Pair) (h : Side → Horizon) :=
  fastPlane .inner (g .inner) (h .inner)

/-- Spatial velocity with prescribed longitudinal component `-pitch`. -/
def rudder (x : X 3) (pitch : ℝ) (z : Phase 3) : X 3 :=
  x - (ang z.2 ⬝ᵥ x + pitch) • ang z.2

/-- An arc on one time slice `u`, from the pole. Nonfocal throughout,
moving in the fast fiber, with frequency kept constant. The prescription
of spatial velocity means this is an ordinary flow line. The escape
test uses only horizontal arcs (`pitch = 0`). -/
structure RudderArc (g : Pair) (h : Side → Horizon) (pole : ℝ → Phase 3) (u : ℝ)
    (x : X 3) (pitch : ℝ) (f : ℝ → Phase 3) : Prop where
  start : f 0 = dir (pole u)
  inside : ∀ r ∈ Icc (0 : ℝ) 1,
    len (f r).1 < 0.5 ∧ (f r).2 ≠ 0 ∧ Projects 2 (fastI g h u (f r))
  moves : ∀ r ∈ Icc (0 : ℝ) 1,
    let z := f r
    let v := deriv f r
    HasDerivAt f v r ∧
    v ∈ fast .inner (g .inner) (h .inner) u z ∧
    z.2 ⬝ᵥ v.2 = 0 ∧ v.1 = rudder x pitch z

section
variable (g : Pair) (h : Side → Horizon) (u : ℝ) (z : Phase 3)

def fastAt (s : Side) (t : ℝ) : Plane :=
  relay g s u t z (fastI g h u z)

def gapOut (t : ℝ) : ℝ :=
  gap (h .outer) (event t (through g .outer u t z))

/-- Either fast or a sky plane from an anchor time in the same cylinder
projects with rank two. Used on compact intervals within `Window`. -/
def Clear (s : Side) (a b : ℝ) :=
  (∀ t ∈ Icc a b, Projects 2 (fastAt g h u z s t)) ∨
  (∃ v, Window g s u v z ∧
    ∀ t ∈ Icc a b, Projects 2 (prop (g s) v t (through g s u v z) vertPlane))

/-- Passage tests inside the first cylinder. With checkpoint `a`; from
there on we test rank of `L`. In the initial escape we take `a = u`,
`L` the fast contact plane; later we also use a vertical plane. -/
structure EntryTests (n : ℕ) (a : ℝ) (L : Plane) : Prop where
  exits : Exits g u z
  early : a < endTime g u z
  tail : ∀ t ≤ a, Projects 2 (fastAt g h u z .inner t)
  innerPatches : Patches (Clear g h u z .inner) n a (endTime g u z)
  inner : ∀ t ∈ Icc a (endTime g u z), Projects 1 (relay g .inner u t z L)

/-- Passage tests. End time `e` just beyond the crossing.
`n` bounds separators per cylinder on compact parts;
the additional past tail patch uses fast. -/
structure Travels (n : ℕ) (a e : ℝ) (L : Plane) : Prop extends EntryTests g h u z n a L where
  after : birth g u z < e
  gap : gapOut g h u z e < 0
  outerPatches : Patches (Clear g h u z .outer) n (birth g u z) e
  outer : ∀ t ∈ Icc (birth g u z) e, 0.2 < len (through g .outer u t z).1 ∧
    Projects 1 (relay g .outer u t z L) ∧
    (gapOut g h u z t ≤ 0 → Projects 2 (relay g .outer u t z L))

end

/-- One escape suffices. Ultimately used with the marked phase as pole;
normalization is irrelevant. -/
def Escape (n : ℕ) (g : Pair) (h : Side → Horizon) (pole : ℝ → Phase 3) :=
  ∃ u x f e, RudderArc g h pole u x 0 f ∧
    Travels g h u (f 1) n u e (fastI g h u (f 1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
