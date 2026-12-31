module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality

/-!
# Ambient representation of augmented states

For Hilbert-space arguments we use torus-distribution-valued data; for
finite-regularity statements both representations are available. `State`
consists of slots and a remainder wave pair on the ambient torus;
`Snap` consists of slots and a pair of fields, taken up to agreement on
the slice. At sufficient regularity we convert by Fourier synthesis;
the conversion is unique in both directions provided we use projected
states corresponding to the universal torus extension.

Use linear propagation even on nonprojected ambient states, simply by
ignoring data on the outside. Thus propagation factors through the
projection `Stage.project` (zero-duration propagation **is** this
projection). This convention lets us avoid families of varying Banach
spaces. These explanations of course assume suitable hypotheses (host,
state regularity, admissible time interval, etc.); definitions alone
make no promises.

See also `Equations` for `Snap` and intrinsic regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

/-- Complex ambient augmented data. -/
abbrev State (c : Config) := Desk c ℂ × Wave.State ER.IdS

def deskScale (c : Config) : HScale (Desk c ℂ) :=
  ((HScale.flat _).prod HScale.scalar).prod (HScale.flat _)

/-- Complex Hilbert scale of augmented states. -/
def level (c : Config) : HScale (State c) := (deskScale c).prod (Wave.Y ER.IdS)

abbrev Space (c : Config) (k : ℕ) : Type := (level c).Space k
abbrev RealSpace (c : Config) (k : ℕ) : Type := ↥((level c).reality k).real

variable {c : Config}

/-- Unbundling. -/
abbrev RealSpace.raw {k : ℕ} (a : RealSpace c k) : State c := a.val.val

namespace State

abbrev slots (v : State c) := v.1
abbrev wave (v : State c) := v.2

/-- To fields. -/
def decode (v : State c) : Snap c ℂ := (v.slots, v.wave.value)

/-- Bundling. -/
def bundle (v : State c) (k : ℕ) : Space c k :=
  Classical.epsilon fun w => w.val = v

def realBundle (v : State c) (k : ℕ) : RealSpace c k :=
  ((level c).reality k).re (v.bundle k)

end State

/-- Canonical cover scale for a family of domains. -/
def coneSize (F : Set (Set (X 3))) :=
  sSup {δ : ℝ | δ ≤ 1 ∧ CommonCones (Torus.cell '' F) δ} / 2

namespace Stage

variable (s : Stage)

/-- We fix a common cone cover for the slices once and for all. -/
def cover : Torus.ConeCover 3 :=
  Torus.grid (range s.slice) (coneSize (range s.slice))

/-- Extend from the slice. -/
def project (t : ℝ) (v : State c) : State c :=
  (v.1, v.2.map (s.cover.extend (s.slice t)))

/-- Convert fields to data on the torus. -/
def encode (t : ℝ) (w : Snap c ℂ) : State c :=
  s.project t (Classical.epsilon fun v : State c =>
    Snap.Agree (s.slice t) w v.decode ∧ (level c).Has 5 v)

end Stage

namespace Play

variable (p : Play c)

/-- Reading off ambient state (real play). -/
def state (t : ℝ) := p.encode t (p.snap t).ofReal

def linState (u : Feed ℝ) (x : Run c ℝ) (t : ℝ) :=
  p.encode t (p.linSnap u x t).ofReal

def linStateC (u : Feed ℂ) (x : Run c ℂ) (t : ℝ) :=
  p.encode t (p.linSnapC u x t)

/-- Linearized flow. Extensions arbitrary, so uniqueness and linearity
are only promised up to `p.Same`. Use for `a < b`. We ask `5 * c.W`
orders to have some slack when gluing seams. -/
def response (free : Bool) (a b : ℝ) (u : Feed ℂ) (v : State c) : Run c ℂ :=
  Classical.epsilon fun x =>
    p.LinWithC free (Icc a b) u x ∧
    Snap.Agree (p.slice a) (p.linSnapC u x a) v.decode ∧
    p.Reg (Icc a b) (5 * c.W) x

def responseR (free : Bool) (a b : ℝ) (u : Feed ℝ) (v : State c) : Run c ℝ :=
  (p.response free a b u.ofReal v).re

/-- Linearized propagation with input (rate, message and force variations). -/
def prop (free : Bool) (a b : ℝ) (u : Feed ℂ) (v : State c) : State c :=
  if a = b then p.project a v
  else p.linStateC u (p.response free a b u v) b

/-- Homogeneous propagation with frozen reads. -/
def freeProp (a b : ℝ) := p.prop true a b 0

/-- Forced period map. -/
def step := p.prop false 0 p.L

/-- Linearized return (monodromy), ambient data. -/
def mon := p.step 0

/-- Linearized return (monodromy), bundled as operator at one level. -/
def mono (k : ℕ) : Space c k →L[ℂ] Space c k :=
  Classical.epsilon fun A => ∀ x, (A x).val = p.mon x.val

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
