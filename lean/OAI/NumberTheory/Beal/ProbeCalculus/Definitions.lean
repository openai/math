module
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.ProbeCalculus.ReadBridge
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeProducts

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι}

def Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] : Type 1 :=
  Internal.Probe L I X

/-- A collection of probe readings on functions defined on the assignment
space of letters `X` typed according to `A`. Always with the convention that
the entire letter is tapped at site 0.

Readings are quotiented by equivalence so form an upper semilattice:
join for union of lists, bottom for asking nothing. -/
def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  Internal.Read L A

/-- Saturated world. Models supply with literal witnesses for positive
primitive conditions like meet. -/
def World (L : Series u) : Type 1 :=
  Internal.World L

def Samples (L : Series u) : Type 1 :=
  Internal.Samples L

instance (L : Series u) : Nonempty (Samples L) :=
  (inferInstance : Nonempty (Internal.Samples L))

variable {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane}

namespace World

/-- World assignment space. Same across worlds in L for convenience. -/
abbrev Ω (_W : World L) := Samples L

/-- World values in X: ordinary dependent functions of two arguments, no
quotient. Thus one can use pointwise operations directly. The typing and
supply predicates below include an implicit condition of admissibility. -/
abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

/-- x is of type I. -/
def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  Internal.World.Typed W I x

/-- x is tapped at the specified site sequence. -/
def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  Internal.World.AtSeq W s x

/-- x is tapped at site a. -/
@[expose] def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

/-- x is admissible for the specified letter environment and tapped at zero. -/
def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  Internal.World.Assigns W A x

/-- The world supplies probe P on x. Includes `W.Typed I x`. -/
def Has [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  Internal.World.Has W P x

/-- The world supplies reading R on letter x. Includes `W.Assigns A x`. -/
def Sees [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  Internal.World.Sees W R x

/-- Shift the world in site space. -/
def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  Internal.World.shiftSeq W s

@[expose] def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

end World

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

@[no_expose] instance : Lattice (Probe L I X) :=
  Internal.Probe.instLattice

def len (P : Probe L I X) : Asymptotic u :=
  Internal.Probe.len P

@[expose] def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

def tapSeq (s : ι → Plane) : Probe L I X :=
  Internal.Probe.tapSeq s

@[expose] def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

@[expose] def cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (tap a : Probe L I X).len

def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  Internal.Probe.shiftSeq P s

@[expose] def shift (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

/-- Pull at floor a (includes tap on input). No condition on P. -/
def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  Internal.Probe.pull P a f

/-- On y, asks ∃x supplying P(x) and Q(y-fx). -/
def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  Internal.Probe.transfer Q f P

/-- Tuple probe. -/
def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  Internal.Probe.pi Q

def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  Internal.Probe.prod P Q

/-- Restrict to subsector (meaningful when J ≤ I). -/
def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  Internal.Probe.res P J

/-- Extend by a tap outside J (meaningful when J ≤ I). -/
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  Internal.Probe.focus P I a

/-- When J ≤ I: b on J, a outside. -/
@[expose] def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a

/-- Symmetric bound on defects. -/
@[expose] def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

end Probe

/-- Ask for P on f. Constructor does not require proof of typing,
but the specification `World.sees_read` does. -/
def Probe.read [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Probe.read P f

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

@[no_expose] instance : SemilatticeSup (Read L A) :=
  Internal.Read.instSemilatticeSup
@[no_expose] instance : OrderBot (Read L A) :=
  (inferInstance : OrderBot (Internal.Read L A))

def cost (R : Read L A) : Asymptotic u :=
  Internal.Read.cost R

def tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Read.tapSeq s f

/-- Ask for a tap of f at site a. -/
@[expose] def tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f

/-- Substitute f for the letter. Specification assumes (eventually) Local f. -/
def comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  Internal.Read.comap R f

/-- Vertical shift by nonnegative t (includes tap on letter at t). -/
def raise (R : Read L A) (t : ℝ) : Read L A :=
  Internal.Read.raise R t

/-- R costs at most d extra compared to S, in any list. -/
@[expose] def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

/-- Universal bound (strengthens Bound, stable under substitution). -/
def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  Internal.Read.UB R S d

/-- Interpolation relation on readings.
Orientation: cost m ≤ (1-t) cost 0 + t cost 1. -/
def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  Internal.Read.Interp t R₀ R₁ Rm

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
