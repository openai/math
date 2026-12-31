module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilJetCosts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthNilSheet

/-!
# Canonical force comparison contract

`Clean` has nominal and varied input hypotheses. The nominal case by
itself uses this contract with zero variations. The canonical-base
reduction varies its metric by the geometric chart rule but otherwise
only varies the gauge-source slots, to maintain gauge there.

`Ink` is the index for the force certificate. We carry *all* its channels
through the mesh superposition. Many users only need the three force channels.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Reckon.DualCache

open ER Wave
open Ep (K)

@[expose] public section
open scoped Price

def Base.p (b : Base) : LinearEq IdS :=
  b.frozen.eWave b.g

/-- Canonical base variation. -/
def GFix.trim (c : GFix) (b δ : Base) : Base where
  g := c.metric b δ
  a x := Raw.aux 0 0 0 (-b.frozen.linC b.g (c.metric b δ) x)
  s := 0

variable [Epoch]

structure Base.Regular (b : ℋ Base) : Prop extends Base.Ok b where
  grad : ∀ x : ℋ (X 4), World x → K.Bd 0 (grad4 b.g x)
  hes : ∀ x : ℋ (X 4), World x → K.Bd 0 (hes4 b.g x)
  grad_a : ∀ x : ℋ (X 4), World x → K.Bd 0 (grad4 b.a x)
  hyp : ∀ x : ℋ (X 4), World x → Ev ((wp (b.g x)).Good)
  lower : ∀ x : ℋ (X 4), World x → ∀ ξ : ℋ (X 3), K.Lo 0 ξ →
    K.Lo 0 ((wp (b.g x)).quad ξ)

structure Clean (b δ : ℋ Base) (c : ℋ GFix) : Prop where
  regular : Base.Regular b
  scales : Base.Scales b
  sized : Base.Sized δ 0.001
  scales_var : Base.ScalesVar b δ
  chart : GFix.Sized c 0.001
  nominal : ∀ x : ℋ (X 4), World x → K.Bd (-1.98 * Ep.b)
    (b.frozen.C b.g x, b.frozen.F b.g x, b.lam x, b.f x)
  variation : ∀ x : ℋ (X 4), World x → K.Bd (-0.08 * Ep.b)
    (b.frozen.varC b.g δ.frozen δ.g x, b.frozen.varF b.g δ.frozen δ.g x,
     δ.lam x, δ.f x)

/-- Channels F nominal, dF actual variation, new canonical variation.
Both variations are reduced by the common scalar reset *if using one*. -/
inductive Ink
  | F (i : IdS)
  | dF (i : IdS)
  | new (i : IdS)
  | G (i : Fin 4)
  | dG (i : Fin 4)
  | newG (i : Fin 4)
  | P (i : IdS)
  | dP (i : IdS)
  | newP (i : IdS)
  | lift (i : IdS)
  deriving DecidableEq, Fintype

abbrev Germ := K.J (Fin 4) ℂ
abbrev DGerm := DualNumber Germ
abbrev dualDiff : Diff (Fin 4) DGerm := (Diff.jet _ _).onDual

def Jc {ι : Type} (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℂ)) : ι → Germ :=
  fun i => K.jet x (fun y => f y i)

def Jr {ι : Type} (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℝ)) : ι → Germ :=
  Jc x (fun y i => Complex.ofReal (f y i))

def Base.germ (b : ℋ Base) (x : ℋ (X 4)) : Sheet Germ :=
  Jr x (b.frozen.sheet b.g)

def Base.paired (b δ : ℋ Base) (x : ℋ (X 4)) : Sheet DGerm :=
  pairVar (Base.germ b x) (Base.germ δ x)

/-- Triple of targets: reduced equation, stress, gauge. -/
structure Targets (R : Type) where
  f : Ten R
  p : Ten R
  g : Four R

section
variable {R : Type}

def Ink.actual (s : Ink → R) : Targets (DualNumber R) where
  f i := ⟨s (.F i), s (.dF i)⟩
  p i := ⟨s (.P i), s (.dP i)⟩
  g i := ⟨s (.G i), s (.dG i)⟩

def Ink.canon (s : Ink → R) : Targets (DualNumber R) where
  f i := ⟨s (.F i), s (.new i)⟩
  p i := ⟨s (.P i), s (.newP i)⟩
  g i := ⟨s (.G i), s (.newG i)⟩

variable [CommRing R] [Algebra ℚ R] (D : Diff (Fin 4) R)

/-- Compatibility of each of the two target triples. -/
def Targets.matchErr (b : Sheet R) (t : Targets R) : Ten R :=
  t.p + b.B D t.g - b.unacc t.f

/-- Conservation error. -/
def Targets.divErr (b : Sheet R) (t : Targets R) : Four R :=
  b.div D t.p

/-- Error in stress covariance law. `b` the canonical base. -/
def covErr (b : Sheet R) (v : Four R) (act canon : Targets R) (lift : Ten R) : Ten R :=
  canon.p - (act.p + lieTen D v act.p + b.linEin D (Sheet.wave lift))

end

/-- Extra price allowed on a varied error. -/
@[price_unfold] def variationGap : ℝ := 1.895 * Ep.b

def dCost (slope : ℝ) : Worth DGerm := (K.jetWorth slope).dual variationGap

def cheap (slope price : ℝ) {ι : Type} (x : ι → DGerm) : Prop :=
  ∀ i, (dCost slope).pay price (x i)

structure Targets.Correct (slope price : ℝ) (b : Sheet DGerm) (t : Targets DGerm) : Prop where
  matches_eq : cheap slope price (t.matchErr dualDiff b)
  divergence : cheap slope price (t.divErr dualDiff b)

structure Sealed (slope price : ℝ) (ba bc : Sheet DGerm) (v : Four Germ)
    (s : Ink → Germ) : Prop where
  actual : Targets.Correct slope price ba (Ink.actual s)
  canon : Targets.Correct slope price bc (Ink.canon s)
  covariance : cheap slope price (covErr dualDiff bc (pairVar 0 v)
    (Ink.actual s) (Ink.canon s) (pairVar 0 fun i => s (.lift i)))

/-- Covariance certificate for a source, on the print patch.
Rough derivative bounds also included. -/
structure Certified (b δ : ℋ Base) (c : ℋ GFix) (s : ℋ (X 4 → Ink → ℂ)) : Prop where
  cost (x : ℋ (X 4)) (hx : World x) : K.Sym 1 100000 s x
  sealed (x : ℋ (X 4)) (hx : World x) :
    Sealed 1 (-1.97 * Ep.b)
      (Base.paired b δ x) (Base.paired b (c.trim b δ) x)
      (Jr x c.v) (Jc x s)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
