module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Helix

/-!
# Algebraic force engine

We use low-frequency units. Differential D is divided by L;
auxiliaries scale accordingly by inverse powers of L. In addition,
each nilpotent slot variable scales by L, and we take each coefficient
of the lineup with its phase factored out (stripped). This makes D on
the full lineup a twisted differential, obtained from D by slotwise
closed-form phase data. With variations we continue to strip by the
*current* phase, not the nominal phase.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache

open ER DualNumber

variable {R : Type} [CommRing R] [Algebra ℚ R]

def Worth.Separates (W : Worth R) : Prop :=
  ∀ x, (∀ a, W.pay a x) → x = 0

structure Worth.Complete (W : Worth R) : Prop where
  separates : W.Separates
  converge (f : ℕ → R) (a d : ℝ) : 0 < d →
    (∀ n : ℕ, W.pay (a - n*d) (f (n+1) - f n)) →
    ∃ x, ∀ n : ℕ, W.pay (a - n*d) (f n - x)

namespace Fifth.Canon

variable {D : Diff (Fin 4) R}

/-! ## Proper wave extensions -/

namespace Rig

variable (r : Rig D)

/-- Higher proper slots solve the reduced equation. Base and singles
here are *not* assumed to solve any equation. -/
structure Higher (b : Sheet R) (y : Sheet (Band R)) : Prop extends Lineup b y where
  eq (s) : 2 ≤ s.card → s ≠ Finset.univ →
    coeffV (y.F r.high.diff) s = 0

/-- Budget and closeness to a possibly different base. Used in
off-resonant inversion. -/
structure Stage (W : Worth R) (e d : ℝ) (b : Sheet R) : Prop where
  nonneg : 0 ≤ d
  lt : d < e
  hi : e ≤ 0.01
  slope : W.Slope (d-e) D
  sized : r.Sized e d W
  funded : b.Funded W (d-e)
  close : W.vec (-1) (b.u - r.base.u)

/-- Extract amplitude from singleton metric coefficient.
The coefficient itself has the extra factor h. -/
def amp (x : Sheet (Band R)) (j : Slot) : Ten R :=
  Ring.inverse r.h • coeffV x.g {j}

def force (x : Sheet (Band R)) : Ten R :=
  -coeffV (x.F r.high.diff) Finset.univ

end Rig

/-- All slot coefficients priced. -/
def Reasonable (W : Worth R) (x : Sheet (Band R)) : Prop :=
  ∀ s, ∃ a, W.vec a (coeffV x.g s)

/-! ## Force engine -/

/-- Data including canonical base, chart, and *actual* lineup Sol.
Scale `m` for canonical base, constant in variation. -/
structure Engine (D : Diff (Fin 4) R) where
  rig : Rig D.onDual
  n : Bool → Four R
  cost : Worth R
  trace : Bool → R →+* R
  primitive : Bool → R → R
  m : R
  mInv : R
  chart : Four R
  boost : R
  actual : Sheet R[ε]
  sol : Sheet (Band R[ε])

namespace Engine
open scoped Price

variable (u : Engine D)

def view (v : Option Bool → Worth R) (r : ℝ) : Outlook D :=
  ⟨u.rig, u.n, r, v, u.trace⟩

def everywhere : Outlook D := u.view (fun _ => u.cost) 4

def amp (j : Slot) : Ten R[ε] := u.rig.amp u.sol j
def freq (j : Slot) : Four R[ε] := u.rig.high.freq j
def low (j : Slot) : Four R[ε] := u.rig.low.freq j

/-- Diverting from the base chart to the canonical chart. -/
structure Scene [Epoch] (e d : ℝ) : Prop where
  speeds : Speeds e d
  ok : u.everywhere.Ok e d
  complete : u.cost.Complete
  primitive (j x) : u.everywhere.along j (u.primitive j x) = x
  trace_primitive (j x) : u.trace j (u.primitive j x) = 0
  trace_trace (j x) : u.trace j (u.trace j x) = u.trace j x
  along_trace (j x) : u.everywhere.along j (u.trace j x) = 0

  h_fixed : u.rig.h.snd = 0
  I_fixed (j) : (u.rig.I j).snd = 0
  scaled : u.rig.base.Scaled D.onDual (still u.m) (still u.mInv)
  factor : u.cost.pay 0 u.m
  inv : u.cost.pay 0 u.mInv
  canonical :
    u.rig.base.lam.snd = 0 ∧
    sndV u.rig.base.f = 0 ∧
    sndV (u.rig.base.C D.onDual) = 0

  repositions : u.actual.Repositions D u.rig.base u.chart u.boost
  chart : u.cost.vec 0.005 u.chart
  boost : u.cost.pay 0.005 u.boost
  actual : u.actual.Funded (u.cost.dual 4) (d-e)
  actualScaled : ∃ p q, u.actual.Scaled D.onDual p q

abbrev budget [Epoch] : Worth R[ε] := u.cost.dual variationGap

@[price_unfold] def tolIn [Epoch] : ℝ := -1.972 * Ep.b
@[price_unfold] def tolOut [Epoch] : ℝ := -1.971 * Ep.b

/-- The actual lineup is given in **current** stripped convention.
No assumptions on payload here. -/
structure Input [Epoch] : Prop where
  lineup : Lineup u.actual u.sol
  mode (s) : mid s → coeffV (u.sol.F u.rig.high.diff) s = 0

  nominal (j) : u.cost.vec 0.006 (fstV (u.amp j))
  variation (j) : u.cost.vec 130 (sndV (u.amp j))

  lam : u.budget.pay tolIn u.actual.lam
  f : u.budget.vec tolIn u.actual.f
  C : u.budget.vec tolIn (u.actual.C D.onDual)
  F : u.budget.vec tolIn (u.actual.F D.onDual)
  constraint (j : Slot) :
    u.budget.vec tolIn (coeffV (u.sol.C u.rig.high.diff) {j})

/-- Focus to a local event and ray segments. -/
structure Local [Epoch] (e d : ℝ) (v : Option Bool → Worth R) (r : ℝ) : Prop where
  ok : (u.view v r).Ok e d
  inherit_cost (loc) {a x} : u.cost.pay a x → (v loc).pay a x

/-! ## Sharp readings

`lead` and `shift` are only used under the local prices; they need
not come from a plot family. Positive screen axis inherently uses the
slot-dependent signed imaginary.
-/

structure Reading (R : Type) where
  screen : Bool → Basis2 R
  reset : Slot → R
  lead : Slot → R
  shift : Slot → R

/-- LF-amplitude derivative, including nominal LF phase differentiation. -/
def lfDeriv (j : Slot) (a : Ten R) : Four (Ten R) :=
  fun i => d4 D a i + (u.low j i).fst • a

/-- Nominal carrier multiple (I*K/L). -/
def k (j : Slot) : R := (Ring.inverse u.rig.h * u.rig.imag j).fst

/-- Nominal reading. -/
def T (j : Slot) (axis : Four R) (a : Ten R) : R :=
  let y := u.rig.base.fst
  let p := fstV (u.rig.P j.1)
  Helix.T y.g y.u (d4 D y.g) y.z p (d4 D p)
    (u.n j.1) axis (Ring.inverse (u.k j)) a (u.lfDeriv j a)

/-- Reconstruct the variation reading using the reset + rephasing
multiple (`Reading.reset`). -/
def dT (q : Reading R) (j : Slot) (axis : Four R) : R :=
  let a := fstV (u.amp j)
  let b := sndV (u.amp j) + q.reset j • a
  let p := fstV (u.rig.P j.1)
  u.T j axis b +
    Helix.chart u.rig.base.snd.g u.chart (d4 D u.chart) u.boost
      u.rig.base.fst.z p (d4 D p) (u.n j.1) (q.screen j.1) axis a (u.lfDeriv j a)
    - (q.reset j - u.k j * (u.chart ⬝ᵥ p)) * u.T j axis a

def pos (q : Reading R) (j : Slot) : Four R :=
  Helix.circ (u.rig.imag j).fst (q.screen j.1)

def neg (q : Reading R) (j : Slot) : Four R :=
  Helix.circ (-(u.rig.imag j).fst) (q.screen j.1)

/-- Sharp inputs. Estimates on a ray (often applied to traced quantities). -/
structure Clear (e : ℝ) (v : Option Bool → Worth R) (r : ℝ) (q : Reading R) : Prop where
  screen (j) : Raw.Screen u.rig.base.fst.g (fstV (u.rig.P j)) (q.screen j)
  transverse (j i) : Raw.bil u.rig.base.fst.g (q.screen j i) (u.n j) = 0
  null (j) : Raw.quad u.rig.base.fst.g (u.n j) = 0
  reset (j i) : D i (q.reset j) = (u.freq j i).snd
  trace (j) : u.trace j.1 (q.shift j) = q.shift j

  axes (j i) : (v (some j)).vec 0 (q.screen j i)
  dP (j) : (v (some j)).vec 0.10 (sndV (u.rig.P j))
  da (j) : (v (some j)).vec 0.12 (sndV (u.rig.a j))
  amp (j) : (v (some j.1)).vec 1.13 (sndV (u.amp j))

  lead (j) : (v (some j.1)).pay 0 (q.lead j)
  shift (j) : (v (some j.1)).pay r (q.shift j)

  plus (j) : (v (some j.1)).pay (-0.95*e)
    (u.trace j.1 (u.T j (u.pos q j) (fstV (u.amp j))) - q.lead j)
  dPlus (j) : (v (some j.1)).pay (r - 0.95*e)
    (u.trace j.1 (u.dT q j (u.pos q j)) - q.shift j * q.lead j)
  minus (j) : (v (some j.1)).pay (-0.869)
    (u.trace j.1 (u.T j (u.neg q j) (fstV (u.amp j))))
  dMinus (j) : (v (some j.1)).pay 0.194
    (u.trace j.1 (u.dT q j (u.neg q j)))

def Reading.leadPair (q : Reading R) (j : Bool) : R :=
  q.lead (j, true) * q.lead (j, false)

def Reading.shiftPair (q : Reading R) (j : Bool) : R :=
  q.shift (j, true) + q.shift (j, false)

/-! ## Response -/

/-- All quantities are top coefficients; lift records just the
variation (zero nominal). -/
structure Response (R : Type) where
  actual : Targets R[ε]
  canon : Targets R[ε]
  lift : Ten R

def Paid (W : Worth R) (t : Targets R[ε]) (a : ℝ) : Prop :=
  (W.dual 0).vec a t.f ∧ (W.dual 0).vec a t.p ∧ (W.dual 0).vec a t.g

def Response.Paid (ρ : Response R) (W : Worth R) (a : ℝ) : Prop :=
  Engine.Paid W ρ.actual a ∧ Engine.Paid W ρ.canon a ∧ W.vec a ρ.lift

/-- Put in top slots, for applying phase-aware operators. -/
def atTop {R ι : Type} [Zero R] (x : ι → R) : ι → Band R :=
  vecMap (Nil.single Finset.univ) x

def targets (t : Targets R) : Targets (Band R) where
  f := atTop t.f
  p := atTop t.p
  g := atTop t.g

variable [Epoch]

def Equations (b : Sheet R[ε]) (t : Targets R[ε]) : Prop :=
  (u.budget.nil 0).vec tolOut ((targets t).matchErr u.rig.high.diff (vecMap Nil.C b)) ∧
  (u.budget.nil 0).vec tolOut ((targets t).divErr u.rig.high.diff (vecMap Nil.C b))

structure Correct (e d : ℝ) (ρ : Response R) : Prop where
  cost : ρ.Paid u.cost 2000
  force : ρ.actual.f = u.rig.force u.sol
  sameF : fstV ρ.canon.f = fstV ρ.actual.f
  sameP : fstV ρ.canon.p = fstV ρ.actual.p
  sameG : fstV ρ.canon.g = fstV ρ.actual.g
  actual : u.Equations u.actual ρ.actual
  canon : u.Equations u.rig.base ρ.canon
  covariance : (u.budget.nil 0).vec tolOut
    (covErr u.rig.high.diff (vecMap Nil.C u.rig.base)
      (vecMap Nil.C (pairVar 0 u.chart)) (targets ρ.actual) (targets ρ.canon)
      (atTop (pairVar 0 ρ.lift)))
  mute {v r j} : u.Local e d v r →
    (∀ a, ((v (some j.1)).dual 0).vec a (u.amp j)) →
    ∀ a, ρ.Paid (v none) a
  sharp {v r q} : u.Local e d v r → u.Clear e v r q →
    Weather.Report e (u.view v r) q.leadPair q.shiftPair ρ.canon.f

end Engine
end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
