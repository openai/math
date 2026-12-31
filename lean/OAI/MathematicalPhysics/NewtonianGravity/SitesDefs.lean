module
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs

/-!
# Canonical site coordinates

Used especially in Paper I, e.g. §B.

A collection of sites in physical space, one distinguished as the *base* (`none`).
Working modulo translation and Galilean boost, i.e. both centers set to zero, use as
coordinates:

* the position of each non-base site *relative to the base* (`gap`),
* the momentum of each non-base site in the centered frame (`mom`).

This gives canonical coordinates in `Y κ d`. They are adapted to the star-shaped
traffic pattern used for the construction. They are arranged row by row in physical
Cartesian axes: `y a` contains all coordinates (gaps then momenta) in axis `a`.
The symplectic pairing of two rows is the corresponding component of the angular
momentum.

Also defines the operations splitting a site into two (station and *traveler*),
and joining them again. Relative position and velocity for this split use traveler
minus station.

Requires positive site masses for the theory, not for definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open ContinuousLinearMap

/-- Scalar row of site coordinates: gaps and conjugate momenta. -/
abbrev SiteRow (κ : Type) :=
  EuclideanSpace ℝ κ × EuclideanSpace ℝ κ

/-- Canonical site coordinates for `Option κ` labels, one row per axis. -/
abbrev Y (κ : Type) (d : ℕ) :=
  Fin d → SiteRow κ

variable {κ : Type} {d e : ℕ}

def Y.delta (i j : κ) : Config κ d →L[ℝ] V d :=
  (proj i : Config κ d →L[ℝ] V d) - proj j

/-- Assemble a vector. -/
def Y.euc {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (f : κ → E →L[ℝ] ℝ) : E →L[ℝ] EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp (pi f)

def SiteRow.scale [Fintype κ] (a b : ℝ) : SiteRow κ →L[ℝ] SiteRow κ :=
  prodMap (a • 1) (b • 1)

def SiteRow.rev [Fintype κ] : SiteRow κ →L[ℝ] SiteRow κ :=
  SiteRow.scale 1 (-1)

/-- Scalar canonical form. -/
def SiteRow.omega (κ : Type) [Fintype κ] : Symp.Bil (SiteRow κ) :=
  Symp.canon _

namespace Y

def scale [Fintype κ] (a b : ℝ) : Y κ d →L[ℝ] Y κ d :=
  pi fun j => (SiteRow.scale a b).comp (proj j)

/-- Time reversal. -/
def rev [Fintype κ] : Y κ d →L[ℝ] Y κ d :=
  scale 1 (-1)

section
variable {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Assemble rows from the gaps and momenta of non-base sites. -/
def rows (q p : κ → E →L[ℝ] V d) : E →L[ℝ] Y κ d :=
  pi fun j => (euc fun i => (EuclideanSpace.proj j).comp (q i)).prod
    (euc fun i => (EuclideanSpace.proj j).comp (p i))

end

/-- Relative position to the base site. -/
def gap : Option κ → Y κ d →L[ℝ] V d
  | none => 0
  | some i => euc fun j => ((EuclideanSpace.proj i).comp (fst ℝ _ _)).comp (proj j)

/-- Momentum at non-base site. -/
def leafMom (i : κ) : Y κ d →L[ℝ] V d :=
  euc fun j => ((EuclideanSpace.proj i).comp (snd ℝ _ _)).comp (proj j)

/-- Apply a spatial linear map. -/
def act (R : V d →L[ℝ] V e) : Y κ d →L[ℝ] Y κ e :=
  rows (fun i => R.comp (gap (some i))) (fun i => R.comp (leafMom i))

/-- Ordinary set (sites distinct). -/
def dom (κ : Type) (d : ℕ) : Set (Y κ d) :=
  {y | Function.Injective (fun i => gap i y)}

variable [Fintype κ]

/-- Centered momentum. -/
def mom : Option κ → Y κ d →L[ℝ] V d
  | some i => leafMom i
  | none => -∑ i, leafMom i

/-- Canonical symplectic form. -/
def omega (κ : Type) [Fintype κ] (d : ℕ) : Symp.Bil (Y κ d) :=
  Symp.piForm fun _ => SiteRow.omega κ

/-- Angular momentum. -/
def angular (y : Y κ d) : Biv d :=
  ∑ i : κ, wedge (gap (some i) y) (mom (some i) y)

section
variable (m : Mass (Option κ))

def pos : Y κ d →L[ℝ] Config (Option κ) d :=
  m.central.comp (pi gap)

def vel : Y κ d →L[ℝ] Config (Option κ) d :=
  pi fun i => (m i)⁻¹ • mom i

/-- Centered phase point (write). -/
def phase : Y κ d →L[ℝ] Phase (Option κ) d :=
  (pos m).prod (vel m)

/-- Take out both centers and read site coordinates. -/
def ofPhase : Phase (Option κ) d →L[ℝ] Y κ d :=
  rows (fun i => (delta (some i) none).comp (fst ℝ _ _))
    (fun i => m (some i) • ((proj (some i)).comp m.central).comp (snd ℝ _ _))

def kinetic (y : Y κ d) : ℝ :=
  m.K (vel m y)

/-- Force potential. -/
def potential (y : Y κ d) : ℝ :=
  m.U (fun i => gap i y)

/-- Site Hamiltonian with interaction strength ε. -/
def H (ε : ℝ) (y : Y κ d) : ℝ :=
  kinetic m y - ε * potential m y

/-- Free Hamiltonian vector field. -/
def drift : Y κ d →L[ℝ] Y κ d :=
  rows (fun i => (delta (some i) none).comp (vel m)) (fun _ => 0)

/-- Free evolution. -/
def free (t : ℝ) : Y κ d →L[ℝ] Y κ d :=
  1 + t • drift m

end

/-! ### Coordinates relative to a reference site -/

section

def swap (i : Option κ) : Equiv.Perm (Option κ) := by
  classical
  exact Equiv.swap i none

/-- Label of a non-reference site. -/
def other (i : Option κ) (j : κ) : Option κ :=
  swap i (some j)

/-- Positions relative to site i. -/
def relPos (i : Option κ) : Y κ d →L[ℝ] Config κ d :=
  pi fun j => gap (other i j) - gap i

/-- Velocities relative to site i. -/
def relVel (m : Mass (Option κ)) (i : Option κ) : Y κ d →L[ℝ] Config κ d :=
  pi fun j => (delta (other i j) i).comp (vel m)

def rel (m : Mass (Option κ)) (i : Option κ) : Y κ d →L[ℝ] Phase κ d :=
  (relPos i).prod (relVel m i)

/-- Insert zero at label i. -/
def insertZero (i : Option κ) : Config κ d →L[ℝ] Config (Option κ) d :=
  pi fun j => match (swap i).symm j with
    | none => 0
    | some k => proj k

/-- Inverse to `rel`. -/
def ofRel (m : Mass (Option κ)) (i : Option κ) : Phase κ d →L[ℝ] Y κ d :=
  (ofPhase m).comp (prodMap (insertZero i) (insertZero i))

end

/-! ### Splitting off a traveler -/

/-- Label of the traveler in the split system. -/
def traveler : Option (Option κ) := some none

/-- Label of a station in the split system. The base stays `none`. -/
def station (i : Option κ) : Option (Option κ) :=
  i.map some

/-- Eliminate a split label. -/
def labelCases {α : Type} (t : α) (s : Option κ → α) :
    Option (Option κ) → α
  | some none => t
  | none => s none
  | some (some k) => s (some k)

variable (m : Mass (Option (Option κ))) (i : Option κ)

/-- Mass after joining traveler to station i. -/
def joined : Mass (Option κ) := by
  classical
  exact fun j => m (station j) + if j = i then m traveler else 0

/-- Traveler's fraction of mass at i. -/
def fraction : ℝ :=
  m traveler / (m (station i) + m traveler)

/-- Reduced mass of traveler and station i. -/
def red : ℝ :=
  m (station i) * m traveler / (m (station i) + m traveler)

/-- Traveler minus station i. -/
def offset : Config (Option (Option κ)) d →L[ℝ] V d :=
  delta traveler (station i)

/-- Split site i, with supplied relative vector traveler − station. -/
def splitCfg :
    Config (Option κ) d × V d →L[ℝ] Config (Option (Option κ)) d := by
  classical
  exact pi (labelCases
    ((proj i).comp (fst ℝ _ _) + (1 - fraction m i) • snd ℝ _ _)
    (fun j => (proj j).comp (fst ℝ _ _) -
      if j = i then fraction m i • snd ℝ _ _ else 0))

/-- Join traveler to station i. -/
def joinCfg : Config (Option (Option κ)) d →L[ℝ] Config (Option κ) d := by
  classical
  exact pi fun j => proj (station j) +
    if j = i then fraction m i • offset i else 0

/-- Relative position traveler minus station i. -/
def offsetPos : Y (Option κ) d →L[ℝ] V d :=
  gap traveler - gap (station i)

/-- Relative velocity traveler minus station i. -/
def offsetVel : Y (Option κ) d →L[ℝ] V d :=
  (offset i).comp (vel m)

/-- Split at i (`y`, relative position, relative velocity). -/
def splitL : Y κ d × V d × V d →L[ℝ] Y (Option κ) d :=
  (ofPhase m).comp
    (((splitCfg m i).comp (prodMap (pos (joined m i)) (fst ℝ _ _))).prod
     ((splitCfg m i).comp (prodMap (vel (joined m i)) (snd ℝ _ _))))

/-- Split with relative position and velocity (traveler minus station i). -/
def split (y : Y κ d) (r v : V d) : Y (Option κ) d :=
  splitL m i (y,r,v)

/-- Join to i, forgetting the internal motion of the pair. -/
def join : Y (Option κ) d →L[ℝ] Y κ d :=
  (ofPhase (joined m i)).comp ((prodMap (joinCfg m i) (joinCfg m i)).comp (phase m))

/-- Inverse to `splitL`. -/
def unsplit : Y (Option κ) d →L[ℝ] Y κ d × V d × V d :=
  (join m i).prod ((offsetPos i).prod (offsetVel m i))

end Y
end OAI.MathematicalPhysics.NewtonianGravity
