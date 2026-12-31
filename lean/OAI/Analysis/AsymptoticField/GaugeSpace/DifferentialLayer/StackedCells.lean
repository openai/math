module

public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation


namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace.DifferentialLayer

variable {A B : Type} {J : ℕ}

/-! ## Relations and predicates respected by cell operations -/

def VRel (r : A → B → Prop) (a : Vec A) (b : Vec B) : Prop := ∀ i, r (a i) (b i)

def MRel (r : A → B → Prop) (a : Mat3 A) (b : Mat3 B) : Prop := ∀ i j, r (a i j) (b i j)

def SRel (r : A → B → Prop) (a : State A) (b : State B) : Prop :=
  VRel r a.1 b.1 ∧ r a.2 b.2

def DRel (r : A → B → Prop) (a : Defo A) (b : Defo B) : Prop :=
  MRel r a.1 b.1 ∧ MRel r a.2 b.2

def VPred (P : A → Prop) (v : Vec A) : Prop := ∀ i, P (v i)

def MPred (P : A → Prop) (F : Mat3 A) : Prop := ∀ i j, P (F i j)

def SPred (P : A → Prop) (X : State A) : Prop := VPred P X.1 ∧ P X.2

def DPred (P : A → Prop) (F : Defo A) : Prop := MPred P F.1 ∧ MPred P F.2

namespace Cell

variable [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
variable [TopologicalSpace A] [TopologicalSpace B]

/-- Closed relation respecting elementary operations. -/
structure Rel0 (c : Cell A) (c' : Cell B) (r : A → B → Prop) : Prop where
  zero : r 0 0
  add : ∀ ⦃a b a' b'⦄, r a a' → r b b' → r (a + b) (a' + b')
  neg : ∀ ⦃a a'⦄, r a a' → r (-a) (-a')
  mul : ∀ ⦃a b a' b'⦄, r a a' → r b b' → r (a * b) (a' * b')
  rat : ∀ q : ℚ, ∀ ⦃a a'⦄, r a a' → r (q • a) (q • a')
  closed : IsClosed {p : A × B | r p.1 p.2}
  d : ∀ i, ∀ ⦃a a'⦄, r a a' → r (c.d i a) (c'.d i a')
  b : ∀ i, ∀ ⦃a a'⦄, r a a' → r (c.b i a) (c'.b i a')
  dt : ∀ ⦃a a'⦄, r a a' → r (c.dt a) (c'.dt a')
  prim : ∀ ⦃a a'⦄, r a a' → r (c.prim a) (c'.prim a')
  init : ∀ ⦃a a'⦄, r a a' → r (c.init a) (c'.init a')
  avg : ∀ ⦃a a'⦄, r a a' → r (c.avg a) (c'.avg a')

structure Rel (c : Cell A) (c' : Cell B) (r : A → B → Prop) : Prop
    extends c.Rel0 c' r where
  one : r 1 1

/-- Closed invariant (possibly nonunital) subalgebra. -/
structure Inv (c : Cell A) (P : A → Prop) : Prop where
  zero : P 0
  add : ∀ ⦃a b⦄, P a → P b → P (a + b)
  neg : ∀ ⦃a⦄, P a → P (-a)
  mul : ∀ ⦃a b⦄, P a → P b → P (a * b)
  rat : ∀ q : ℚ, ∀ ⦃a⦄, P a → P (q • a)
  closed : IsClosed {p : A | P p}
  d : ∀ i, ∀ ⦃a⦄, P a → P (c.d i a)
  b : ∀ i, ∀ ⦃a⦄, P a → P (c.b i a)
  dt : ∀ ⦃a⦄, P a → P (c.dt a)
  prim : ∀ ⦃a⦄, P a → P (c.prim a)
  init : ∀ ⦃a⦄, P a → P (c.init a)
  avg : ∀ ⦃a⦄, P a → P (c.avg a)

structure Inv1 (c : Cell A) (P : A → Prop) : Prop extends c.Inv P where
  one : P 1

structure Ideal (c : Cell A) (P : A → Prop) : Prop extends c.Inv P where
  mul_right : ∀ ⦃a⦄ b, P a → P (a * b)

end Cell

section

variable [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]

/-- Condition on a ring homomorphism that allows one to move it
through cell operations. -/
structure Cell.Hom (c : Cell A) (c' : Cell B) (f : A →+* B) : Prop where
  cont : Continuous f
  d : ∀ i a, f (c.d i a) = c'.d i (f a)
  b : ∀ i a, f (c.b i a) = c'.b i (f a)
  dt : ∀ a, f (c.dt a) = c'.dt (f a)
  prim : ∀ a, f (c.prim a) = c'.prim (f a)
  init : ∀ a, f (c.init a) = c'.init (f a)
  avg : ∀ a, f (c.avg a) = c'.avg (f a)

end

/-! ## Stack -/

/-- Shared geometry of the stack (not the states).

* `ell` and `ei` are wavelengths and their inverses; the last
  wavelength is a dummy.
* `dx` is full spatial differentiation in labels, before scaling
  by wavelengths.
* `pref` imposes locality conditions at each node (in particular, no
  dependence on later angles); `core` imposes support constraints. -/
structure Stack (A : Type) (J : ℕ) [CommRing A] where
  cell : Fin (J + 1) → Cell A
  ell : Fin (J + 2) → A
  ei : Fin (J + 2) → A
  dx : Vec (Der A)
  dt : Der A
  init : A →+* A
  prim : A →+ A
  pref : Fin (J + 2) → A → Prop
  core : A → Prop

/-- Node deformations, cell states and cell covector inputs. -/
structure Frame (A : Type) (J : ℕ) where
  F : Fin (J + 2) → Defo A
  X : Fin (J + 1) → State A
  m : Fin (J + 1) → Vec A

/-- All variables for stack equations, including stresses in squared
node wavelength units. -/
structure Run (A : Type) (J : ℕ) extends Frame A J where
  S : Fin (J + 2) → Mat3 A

namespace Stack

section

variable [CommRing A] (s : Stack A J)

/-- Constants (as used for wavelengths). -/
structure Const (x : A) : Prop where
  pref : ∀ i, s.pref i x
  dx : ∀ k, s.dx k x = 0
  dt : s.dt x = 0

/-- Qualitative laws. For example cell derivatives agree with
the scaled full derivatives on the prefix algebra of the child node. -/
structure Structure [Algebra ℚ A] [TopologicalSpace A] : Prop where
  laws : ∀ i, (s.cell i).Laws
  dt : ∀ i, (s.cell i).dt = s.dt
  init : ∀ i, (s.cell i).init = s.init
  prim : ∀ i, (s.cell i).prim = s.prim
  d (i : Fin (J + 1)) (k) ⦃x⦄ : s.pref i.succ x → (s.cell i).d k x = s.ell i.castSucc * s.dx k x
  shorter (i : Fin (J + 1)) (x) : s.pref i.castSucc x ↔ s.pref i.succ x ∧ (s.cell i).slow x
  pref : ∀ i, (s.cell i).Inv1 (s.pref i.succ)
  left : ∀ i, (s.cell i).Inv1 (s.pref i.castSucc)
  core : ∀ i, (s.cell i).Ideal s.core
  ell : ∀ i, s.Const (s.ell i)
  ei : ∀ i, s.Const (s.ei i)
  inv : ∀ i, s.ell i * s.ei i = 1
  xx : ∀ i j, Function.Commute (s.dx i) (s.dx j)
  tx : ∀ i, Function.Commute s.dt (s.dx i)
  px : ∀ i, Function.Commute s.prim (s.dx i)

-- Counterparts of Cell operations, here in stack units (no wavelength scaling).
def velocity (Y : Vec A) : Vec A := s.dt ∘ Y

def deform (Y : Vec A) : Defo A := (jacobian s.dx Y, jacobian s.dx (s.velocity Y))

def Momentum (Y : Vec A) (S : Mat3 A) (r : Vec A) : Prop :=
  Mom s.dx s.prim (jacobian s.dx Y) (s.velocity Y) S r

def ratio (i : Fin (J + 1)) : A := s.ei i.castSucc * s.ell i.succ

/-- Node stress decoded in stack units. -/
def stress (z : Run A J) (j : Fin (J + 2)) : Mat3 A :=
  (s.ell j) ^ 2 • z.S j

/-- Child stress, as supplied to the cell, in cell units. -/
def supplied (z : Run A J) (i : Fin (J + 1)) : Mat3 A :=
  s.ratio i ^ 2 • z.S i.succ

def compactAt (i : Fin (J + 2)) (x : A) : Prop := s.pref i x ∧ s.core x

structure Local (z : Frame A J) : Prop where
  F : ∀ j, DPred (s.pref j) (z.F j)
  X : ∀ i, SPred (s.compactAt i.succ) (z.X i)
  m : ∀ i, VPred (s.compactAt i.succ) (z.m i)

/-- Locality of all variables of a run. -/
structure Region (z : Run A J) : Prop extends s.Local z.toFrame where
  S : ∀ j, MPred (s.compactAt j) (z.S j)

/-- Launch condition for a covector: static in material time
and cell mean zero. -/
def LaunchCov (i : Fin (J + 1)) (m : Vec A) : Prop :=
  s.init ∘ m = m ∧ (s.cell i).avg ∘ m = 0

/-- Sum the cell launch covectors up to a node (zero at the root). -/
def launchAt (z : Frame A J) (j : Fin (J + 2)) : Vec A :=
  Fin.induction 0 (fun i m => m + s.ell i.castSucc • z.m i) j

variable [Algebra ℚ A]

/-- The node parcel motion, computed from a supplied root motion. -/
def traj [TopologicalSpace A] (z : Run A J) (Y : Vec A) (j : Fin (J + 2)) : Vec A :=
  Fin.induction Y (fun i y => y + s.ell i.castSucc •
    ((s.cell i).displ (z.F i.castSucc) (z.X i).1).1) j

end

/-- Quantitative stack assumptions including wavelength gaps. -/
structure Good [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
    (s : Stack A J) (g : Gauge A) (p gap : ℝ) : Prop extends s.Structure where
  cell : ∀ i, (s.cell i).Good g p gap
  coarse : ∀ i, g.B (s.ell i) (-gap)
  gapLen : ∀ i, g.B (s.ratio i) (-gap)

end Stack
end GaugeSpace.DifferentialLayer

end

end OAI.Analysis.AsymptoticField
