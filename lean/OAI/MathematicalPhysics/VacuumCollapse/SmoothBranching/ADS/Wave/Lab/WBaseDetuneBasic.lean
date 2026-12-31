module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WBaseSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# Torus equations: domains and fields

We use compact disk tensors in lab components. See `Speed`. Bulk fields
are functions of phase and cartesian spacetime; wall fields are functions
of phase and boundary spacetime (time, sphere). Use `stamp`, `stamped`
to apply ordinary spacetime operators.

This file defines periodicity, symmetries, wall derivatives and integrals.
Smoothness on closed domains is always through to a neighborhood in the
sense of `SmoothZ`; symmetry and equations are asserted just on the given
domain.

Wall signal convention: angular symmetric trace-free pairs in unperturbed
wall frames, thus matrices 3×3 annihilating the sphere position vector.
Spatial inversion symmetry and projective oddness thus amount to even
parity on the sphere and anti-periodicity in time with period π.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open scoped Matrix

section
variable [Zoom]

/-- Spacetime domain *slice*: all times; spatial coordinate in closed shell. -/
def shell (R r : K) : Set (KV 4) := {x | krad (space x) ∈ Set.Icc R r}

/-- Spatial inversion matrix in disk coordinates. -/
def mirDisk : KMat 4 4 := Matrix.diagonal (Fin.cons 1 (-1))

def skewAxle (b : KV 3) : KMat 3 3 := Matrix.of fun i j => cross3 b (Pi.single j 1) i

end

variable [Request] [Design] [Block] [Loom]

abbrev WField (A : Type) := Phase → KCyl → A
abbrev LabTen := TField (KMat 4 4)
abbrev WallTen := WField (KMat 3 3)

variable {A T : Type}

structure PerT (f : TField A) (U : Set (KV 4)) : Prop where
  phase (x) (hx : x ∈ U) : Phase.Per (fun θ => f θ x)
  time (θ t x) (hx : ktx t x ∈ U) (j : K) (hj : IntK j) :
    f θ (ktx (t + 2 * K.pi * j) x) = f θ (ktx t x)

structure PerW (f : WField A) : Prop where
  phase (x) : Phase.Per (fun θ => f θ x)
  time (θ t x) (j : K) (hj : IntK j) :
    f θ (t + 2 * K.pi * j, x) = f θ (t, x)

section
variable [Reps A T]

structure SmoothT [Arcs A] (f : TField A) (U : Set (KV 4)) : Prop extends PerT f U where
  smooth : SmoothZ (Function.uncurry f) (Set.univ ×ˢ U)

structure SmoothW [Arcs A] (f : WField A) : Prop extends PerW f where
  smooth : SmoothZ (Function.uncurry f) Set.univ

variable {X R : Type} [Reps X R]

def JointT (f : X → TField A) (V : Set X) (U : Set (KV 4)) : Prop :=
  LiftsOn (fun p => f p.1 p.2.1 p.2.2) (V ×ˢ (Set.univ ×ˢ U))

def JointW (f : X → WField A) (V : Set X) : Prop :=
  LiftsOn (fun p : X × Phase × KCyl => f p.1 p.2.1 p.2.2) (V ×ˢ Set.univ)

end

/-! ## Symmetries -/

def DeckT (f : TField A) (U : Set (KV 4)) : Prop :=
  ∀ θ t x, ktx t x ∈ U → f (θ + Phase.deck) (ktx (t + K.pi) x) = f θ (ktx t x)

def InvtT (f : LabTen) (U : Set (KV 4)) : Prop :=
  ∀ θ t x, ktx t x ∈ U →
    f θ (ktx t (-x)) = mirDisk * f θ (ktx t x) * mirDisk

def DeckW (f : WField A) : Prop :=
  ∀ θ t x, f (θ + Phase.deck) (t + K.pi, x) = f θ (t, x)

/-- For angular signals: spatial inversion invariance. -/
def InvtW (f : WallTen) : Prop :=
  ∀ θ t x, f θ (t, -x) = f θ (t, x)

def OddW [Neg A] (f : WField A) : Prop :=
  ∀ θ t x, f θ (t + K.pi, x) = -f θ (t, x)

def oddW [Sub A] [SMul K A] (f : WField A) : WField A := fun θ x =>
  (2 : K)⁻¹ • (f θ x - f θ (x.1 + K.pi, x.2))

def ATFW (Λ : WallTen) : Prop :=
  ∀ θ x, (Λ θ x).IsSymm ∧ Λ θ x *ᵥ x.2.1 = 0 ∧ (Λ θ x).trace = 0

structure SignalW (Λ : WallTen) : Prop extends SmoothW Λ where
  atf : ATFW Λ
  odd : OddW Λ
  deck : DeckW Λ
  invt : InvtW Λ

/-! ## Derivatives -/

def dPhase {X : Type} [Sub A] [SMul K A] [Prices A]
    (b : Phase) (f : Phase → X → A) : Phase → X → A :=
  fun θ x => difZ (fun z => f z x) θ b

def wTime [Sub A] [SMul K A] [Prices A] (f : WField A) : WField A :=
  fun θ x => difZ (fun t => f θ (t, x.2)) x.1 1

/-- Infinitesimal rotation of wall angular tensors, convention: pullback. -/
def wAxle (b : KV 3) (f : WallTen) : WallTen := fun θ x =>
  difZ (fun v => f θ (x.1, KSph.toSph v)) x.2.1 (cross3 b x.2.1) +
    ((skewAxle b)ᵀ * f θ x + f θ x * skewAxle b)

/-! ## Integrals -/

def wholeW (f : WField K) : K :=
  ∫ᶻ θ, (∫ᶻ t in 0..(2*K.pi), ∫ᶻ v, f θ (t,v) ∂kArea2) ∂Phase.haar

/-- Signal pairing (may be degenerate unless low-order in phase). -/
def pairW (Λ P : WallTen) : K :=
  wholeW fun θ x => ((Λ θ x)ᵀ * P θ x).trace

def skin (r : K) (f : TField K) : K :=
  r^2 * wholeW (fun θ x => f θ (ktx x.1 (r • x.2.1)))

def bulk (R r : K) (f : TField K) : K :=
  ∫ᶻ u in R..r, skin u f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
