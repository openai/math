module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# A short propagation slab

Here `R` is an auxiliary scale tending to infinity, often much smaller
than any power of the main scale `K`. The low-derivative conditions in
`Short` guarantee any polynomial losses from through-two metric bounds
are still tiny against inverse duration. High fixed derivatives may grow
fast (`Rich`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

/-- Metric and parameters for a domain in spacetime: time interval and
spatial ball. No openness hypothesis on the interval. -/
structure Slab where
  g : X 4 → Mat 4
  I : Set ℝ
  x : X 3
  r : ℝ
deriving Inhabited

def Slab.zone (b : Slab) : Set (X 4) :=
  {x | x 0 ∈ b.I ∧ dist (X.tail x) b.x ≤ b.r}

/-- In a strictly smaller spatial ball. -/
def Near (b : ℋ Slab) (y : ℋ (X 3)) : Prop :=
  ∃ a : ℝ, a < 1 ∧ Ev (dist y b.x ≤ a * b.r)

/-- Time in interval, space in a strictly smaller ball. -/
def Core (b : ℋ Slab) (x : ℋ (X 4)) : Prop :=
  Ev (x 0 ∈ b.I) ∧ Near b (X.tail x)

/-- Smooth-at-each-point slab, short relative to radius and low geometry.
Note that the radius has no size lower bound beyond strict positivity. -/
structure Short (R : Scale) (b : ℋ Slab) : Prop where
  radius : Ev (0 < b.r ∧ b.r ≤ 1)
  interval : Ev (b.I.OrdConnected)
  duration : Ev (∀ s ∈ b.I, ∀ t ∈ b.I, |s - t| * R.val ≤ b.r)
  temporal : Ev (∀ x ∈ b.zone, TemporalAt ⊤ b.g x)
  size (x : ℋ (X 4)) : Ev (x ∈ b.zone) → R.Bd 0 (Ray.size b.g x)

/-- For the high estimates: also assume through-all-orders metric control
in a band with two free derivatives and `σ` cost for each higher derivative
(if `σ > 0`). Include a spatial coordinate bound, as we want to estimate
functions like phases as well as their derivatives. -/
structure Rich (R K : Scale) (σ : ℝ) (b : ℋ Slab) : Prop extends Short R b where
  r_le_k : Ev (R.val ≤ K.val)
  center : K.Bd 0 b.x
  band : (View.of K b.zone).Band 2 σ 0 b.g

/-- View in the mixed variables (endpoint, input momentum). -/
def mixed (K : Scale) (b : ℋ Slab) : View K (X 4 × X 3) :=
  ⟨fun q => Core b q.1 ∧ K.Mag 0 q.2, fun _ => 1⟩

/-- View in spacetime. -/
def region (K : Scale) (b : ℋ Slab) : View K (X 4) :=
  ⟨fun x => Core b x, fun _ => 1⟩

/-- View for flow arguments (seam time, end time, initial phase point). -/
def starts (K : Scale) (b : ℋ Slab) : View K (ℝ × ℝ × Ray.Phase 3) :=
  ⟨fun q => Ev (q.1 ∈ b.I) ∧ Ev (q.2.1 ∈ b.I) ∧ Near b q.2.2.1 ∧ K.Mag 0 q.2.2.2,
    fun _ => 1⟩

def Slab.flow (b : Slab) (q : ℝ × ℝ × Ray.Phase 3) : Ray.Phase 3 :=
  Ray.flow b.g 0 q.1 q.2.1 q.2.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
