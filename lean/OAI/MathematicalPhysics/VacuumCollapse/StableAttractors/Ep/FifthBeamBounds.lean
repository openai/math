module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd

/-!
# Bounds for a beam

Estimates and equations on solutions, including the frozen
acceleration residual.
Unless otherwise specified, the estimates for entries are only on
`carrier.charges`, as for `View.Env`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth ER

/-- Complexified displacement (or residual) fields. -/
abbrev CTenF := X 4 → Ten ℂ

def jetC (h : CTenF) (x : X 4) : Inp ℂ :=
  Inp.mk (h x) (grad4 h x) (hes4 h x) 0

/-- Real part. -/
def unC (u : CTenF) : TenF := fun x i => (u x i).re

def toC (u : TenF) : CTenF := fun x i => u x i

def Entry.low (v : Entry) : CTenF := v .lf

variable [Epoch]

section
variable [Cur]

/-- High wave, realized from an entry of envelope fields. -/
def Entry.wave (v : Entry) : CTenF := carrier.realize v.high

/-- Local ER input at metric increment h over prescribed low input. -/
def beamInput (f : LF) (h : CTenF) (x : X 4) : Inp ℂ :=
  (fun i => ((frozen f).input (metric f) x i : ℂ)) + jetC h x

/-- The corresponding (complex) acceleration. -/
def beamF (f : LF) (h : CTenF) : CTenF :=
  fun x => (beamInput f h x).acc

end

/-! ## View relations -/

variable (d : View K (X 4))

def EntryPlots (m : PlotKind) (u : ℋ (ℝ → Entry)) : Prop :=
  ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) → d.Plot m (fun t => u t q)

def EntryReal (u : ℋ Entry) : Prop :=
  d.EnvNull carrier (u - u.flip)

/-- On the past, after epoch shift. -/
def EntrySync (τ : RefTime) (u v : ℋ Entry) : Prop :=
  ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) → τ.Agrees d (u q) (v q)

/-! ## Relations between feeds -/

/-- Trace disk on given slots. Argument `e` in physical cap units;
`e - a` the label cap. -/
def Fed (s : ℋ (Finset Addr)) (e cost : ℝ) (u : ℋ Feed) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ s) → Safe (e-a) cost (u i)

def FedPlots (s : ℋ (Finset Addr)) (m : PlotKind) (u : ℋ (ℝ → Feed)) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ s) → K.TrPlots m (fun t => u t i)

def FedReal (s : ℋ (Finset Addr)) (u : ℋ Feed) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ s) → K.TrReal (u i)

/-- Agreement up to negligible on given slots. -/
def FedEq (s : ℋ (Finset Addr)) (u v : ℋ Feed) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ s) → K.TrSimilar (u i) (v i)

/-! ## Solution conditions -/

/-- LF input bound. -/
structure BeamLF (e : ℝ) (f : ℋ LF) : Prop where
  cap : BeamCap e
  good : LFGood e 1.001 f

namespace Cell

variable (c : ℋ Cell)

/-- Gain exponent, standard part of macrotime elapsed. -/
def duration : ℝ := stdPart (delay (c.outEp - c.ep))

/-- The basic input disk. -/
def disk (e : ℝ) (u : ℋ Feed) : Prop :=
  Fed c.inputs e (20 + duration c) u

/-- Estimates for one computed entry. Gains accounted in view weights,
at twice the exponent for low channels (quadratic bound).
The unweighted `env` follows from `weight` in use; recorded for
use without geometry. -/
structure Bounds (e cost : ℝ) (z : ℋ Entry) : Prop where
  env : (view c).Env carrier e (5 - cost) z
  weight : (viewGain c).Env carrier e (5 - cost) z
  low : (viewGainSq c).Band 0 e (10 - 2*cost) z.low
  support : ((view c).restrict fun x => ¬ beamActive x).EnvNull carrier z

/-- Bounds and restriction on channels used only at low. -/
structure PageBounds (e cost : ℝ) (z : ℋ Page) : Prop where
  at_field (r : FieldTag) : Bounds c e cost (z r)
  low (r : FieldTag) (_ : r.lowOnly) : (view c).EnvNull carrier (z r).high

/-- Radiation equation on charge-realized fields (raw when `h = 0`). -/
def RawEq (f : ℋ LF) (h : ℋ CTenF) (z : ℋ Entry) : Prop :=
  (view c).Null (beamF f (h + z.wave) - beamF f h + z.low)

/-- Radiation equations and cancellation identity after low correction.
To complete the system add the elliptic operator identities (see `Driver`). -/
structure Eqns (f : ℋ LF) (z : ℋ Page) : Prop where
  act : RawEq c f (z .bound).low (z .act)
  cmp : RawEq c f 0 (z .cmp)
  identity : (view c).Null
    (beamF f ((z .bound).low + (z .act).wave) - beamF f 0 + (z .cmp).low + (z .rem).low)

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
