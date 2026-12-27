module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Uncolored, or colored by a single label at a finite level. -/
inductive Tint
  | all
  | single (F : Level) (g : F.G)

/-- Part of the finite places (not necessarily unramified). -/
inductive Sector
  | whole (p : Nat.Primes)
  | single (F : Level) (v : FPlace F)

/-- Color and sector at a common level (or level-free). -/
inductive Route
  | whole (p : Nat.Primes)
  | single (F : Level) (v : FPlace F) (g : F.G)

def Sector.p : Sector → Nat.Primes
  | .whole p => p
  | .single _ v => v.p

def Sector.pole : Sector → Pole
  | .whole p => Pole.atBase (.finite (ratPlace p))
  | .single F v => (Cell.place F (.finite v)).pole

namespace Tint

def level : Tint → Option Level
  | .all => none
  | .single F _ => some F

def deg : Tint → ℕ
  | .all => 1
  | .single F _ => F.degree

def Allowed (allow : Set Level) : Tint → Prop
  | .all => True
  | .single F _ => F ∈ allow

end Tint
namespace Route

def tint : Route → Tint
  | .whole _ => .all
  | .single F _ g => .single F g

def sec : Route → Sector
  | .whole p => .whole p
  | .single F v _ => .single F v

def prime (r : Route) := r.sec.p

/-- The finite places addressed in this sector and color. -/
def target : Route → Sector
  | .whole p => .whole p
  | .single F v g => .single F (g • v)

def Unram : Route → Prop
  | .whole _ => True
  | .single F v _ => F.Unram v.p

def turn (r : Route) (i : ℤ) : Tint :=
  match r with
  | .whole _ => .all
  | .single F v g => .single F (g * v.frobOver ℚ ^ i)

end Route

open Real

/-- Logarithmic period at a prime. -/
def logPeriod (p : Nat.Primes) : ℝ := log p.val

def Route.group : Route → Set GQ
  | .whole _ => Set.univ
  | .single F v g => {σ | F.res σ • v = g • v}

open Classical in
/-- A full period on the colors addressing one target, normalized to
thickness 1 / log p. Mass equal to that of the target cylinder. -/
def Route.pool (a : Route) (x : ℝ) : Pole :=
  Pole.ofFun (Sum.elim 0 fun z =>
    if z.t ∈ Set.Ico x (x + logPeriod a.prime) ∧ z.g ∈ a.group then (logPeriod a.prime)⁻¹ else 0)

namespace FreqBox
variable (B : FreqBox)

def cell (F : Level) (g : F.G) : TimeCell :=
  ⟨F, g, B.x, B.y, B.xy⟩

/-- Band (height 1), all colors. -/
def strip : Pole :=
  Pole.ofFun (Sum.elim 0 (({z : TimeAxis | z.t ∈ B.band} : Set TimeAxis).indicator 1))

def pole (t : Tint) : Pole := B.h • (match t with
  | .all => B.strip
  | .single F g => (B.cell F g).pole)

def bound (t : Tint) (r : Option Level → ℝ) (w : ℝ) :=
  B.ν / (t.deg : ℝ) * (w + r t.level * B.h * B.len⁻¹)

def Active (p : Nat.Primes) (w : ℝ) := B.h * logPeriod p ≤ w

def digitDur (p : Nat.Primes) (s : ℝ) := exp B.x * (s - B.h * logPeriod p)
def crossDur (p : Nat.Primes) (C : FreqBox) :=
  min (exp B.x) (exp C.x) * logPeriod p * (C.h - B.h)

end FreqBox

/-- An independence test against an intersection of preceding kernels.
`period`: bands disjoint within a period, fixed active thickness.
`colors`: distinct colors of an unramified subfield in one active box. -/
inductive PeriodTest (p : Nat.Primes) (B : FreqBox) {ι : Type} (s : Finset ι) :
    Tint → (ι → FreqBox) → (ι → Tint) → Prop
  | period (x : ℝ) (C : ι → FreqBox) (b : B.band ⊆ Set.Ico x (x + logPeriod p))
      (c : ∀ i ∈ s, (C i).band ⊆ Set.Ico x (x + logPeriod p))
      (eq : ∀ i ∈ s, (C i).h = B.h)
      (disj : ∀ i ∈ s, Disjoint B.band (C i).band)
      (pair : (s : Set ι).PairwiseDisjoint (fun i => (C i).band)) :
      PeriodTest p B s .all C (fun _ => .all)
  | colors (F : Level) (unram : F.Unram p) (g : F.G) (f : ι → F.G) (hne : ∀ i ∈ s, g ≠ f i)
      (inj : Set.InjOn f s) :
      PeriodTest p B s (.single F g) (fun _ => B) (fun i => .single F (f i))

/-- Tests of cost (negative degree of a primal cut), and of containments of
reductions. `span v K X Y`: on reduction, `K ≤ X ⊔ Y` through every duration;
`le v d X Y`: on reduction, `X ≤ Y` through duration `d`. -/
structure LocTests (X : Type*) where
  costLe : X → ℝ → Prop
  span : Sector → X → X → X → Prop
  le : Sector → ℝ → X → X → Prop

variable {X : Type*} [SemilatticeInf X]

/-- Local tests for box kernels and pins. Last: digit inclusion.
On primary tapes (`full`) this goes through the mass endpoint even
if boxes are inactive; later we transfer through depth w. -/
structure Period (r : Option Level → ℝ) (allow : Set Level) (w : ℝ) (L : LocTests X)
    (cut : Pole → X) (full : Bool := false) : Prop where
  cost (B : FreqBox) (t : Tint) (hw : B.μ ≤ w) (ht : t.Allowed allow) :
    L.costLe (cut (B.pole t)) (B.bound t r w)
  span {p B} {ι : Type} {s : Finset ι} {t C f} (test : PeriodTest p B s t C f)
      (hs : s.Nonempty) (act : B.Active p w) (ht : t.Allowed allow) :
    L.span (.whole p) (cut 0) (cut (B.pole t)) (s.inf' hs (fun i => cut ((C i).pole (f i))))
  cross (a : Route) (i : ℤ) (B C : FreqBox) (unram : a.Unram) (ok : a.tint.Allowed allow)
      (band : (B.trans (i * logPeriod a.prime)).band = C.band) (lt : B.h < C.h)
      (act : C.Active a.prime w) :
    L.le a.sec (B.crossDur a.prime C) (cut (C.pole (a.turn i))) (cut (B.pole a.tint))
  digit (a : Route) (x : ℝ) {t s : ℝ} (ok : a.tint.Allowed allow)
      (ht : 0 < t) (lt : t < s)
      (hw : (if full then s * a.target.pole.width else s) ≤ w) :
    L.le a.sec (exp x * (s - t)) (cut (s • a.target.pole)) (cut (t • a.pool x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
