module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic
public import Mathlib.Algebra.Polynomial.Monic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

/-!
## Event words and the local opening scheme

Words are in chronological order (an action would be on the right).
Dilation is used with positive factors only. Inversion, used on
paper in calculations and not in realized schedules, plays the
word and its motions along events backwards.

The `Scheme` builds the current excursion given the material of trips:
a descent word indexed by rotation choice, and a return word similarly
indexed (typically containing both the excursion at the next level
and the ascent).
-/

namespace Hyperfinite.Excursion

open AsymptoticField

variable {α β : Type}

@[ext] structure Evt (α : Type) where
  atom : α
  /-- Signed duration multiplier; negative indicates play backwards. -/
  dur : ℝ
  deriving Inhabited

abbrev Word (α : Type) := List (Evt α)

def Evt.scale (e : Evt α) (d : ℝ) : Evt α := ⟨e.atom, d * e.dur⟩

def Evt.flip (e : Evt α) : Evt α := ⟨e.atom, -e.dur⟩

def Evt.recolor (e : Evt α) (f : α → β) : Evt β := ⟨f e.atom, e.dur⟩

namespace Word

def back (w : Word α) : Word α := (w.map Evt.flip).reverse

def dil (w : Word α) (d : ℝ) : Word α := w.map (·.scale d)

def recolor (w : Word α) (f : α → β) : Word β := w.map (·.recolor f)

/-- Play with a signed duration multiplier; omit at zero. -/
def signed (w : Word α) (d : ℝ) : Word α :=
  if d = 0 then [] else if 0 < d then w.dil d else w.back.dil (-d)

def subst (w : Word α) (f : α → Word β) : Word β :=
  w.flatMap fun e => (f e.atom).signed e.dur

def unit (a : α) : Word α := [⟨a, 1⟩]

def repeatN (w : Word α) (n : ℕ) : Word α := (List.replicate n w).flatten

def Positive (w : Word α) : Prop := ∀ e ∈ w, 0 < e.dur

end Word

/-- Trip scheme parameters. -/
structure Scheme where
  /-- Number of opening and cyclic repetitions. -/
  q : ℕ
  /-- Number of rotation choices; assumed positive. -/
  n : ℕ
  deriving Inhabited

structure Trip where
  /-- Rotation index, modulo n. -/
  rot : ℕ
  /-- Duration multiplier on the descent, zero when skipped. -/
  k : ℕ
  deriving Inhabited

namespace Scheme

/-- Leaves of the opening recursion. At `p` the new row pair
starts with old rows at `p`, then appends the opposite rows at
`p+1`. At completion we use p=0. -/
def nodes : ℕ → ℕ → Bool → List (ℕ × Bool)
  | 0, p, o => [(p, o)]
  | m + 1, p, o => nodes m p o ++ nodes m (p + 1) (!o)

/-- Outbound (descent) duration multipliers in order. -/
def downs (m p : ℕ) (o : Bool) : List ℕ :=
  (nodes m p o).map fun i => if i.2 then i.1 else i.1 + 1

/-- Cyclic recursion orders, starting at a. -/
def around (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, a => [a % n]
  | j + 1, a => (List.range n).flatMap (fun i => around n j (a + i))

def block (s : Scheme) (opened : Bool) (a : ℕ) : List Trip :=
  (downs s.q 0 opened).map (Trip.mk a)

/-- Optionally open in the first rotation block. -/
def trips (s : Scheme) (opened : Bool) : List Trip :=
  match around s.n s.q 0 with
  | [] => []
  | a :: L => s.block opened a ++ L.flatMap (s.block false)

/-- Number of trips. -/
def count (s : Scheme) : ℕ := (s.n ^ s.q) * 2 ^ s.q

end Scheme

def Trip.word (t : Trip) (desc ret : ℕ → Word α) : Word α :=
  ((desc t.rot).signed t.k) ++ ret t.rot

def Scheme.word (s : Scheme) (opened : Bool) (desc ret : ℕ → Word α) : Word α :=
  (s.trips opened).flatMap fun t => t.word desc ret

/-! ## Lifted to the ultrapower -/

abbrev Event (α : Type) := Hyper (Evt α)

abbrev Schedule (α : Type) := Hyper (Word α)

abbrev HScheme := Hyper Scheme

end Hyperfinite.Excursion

namespace Hyperfinite.Hyper

open Excursion

variable {α β : Type}

def event (a : Hyper α) (d : Hyper ℝ) : Event α := ⌜Evt.mk ↧a ↧d⌝

def atom (e : Event α) : Hyper α := ⌜(↧e).atom⌝

def dur (e : Event α) : Hyper ℝ := ⌜(↧e).dur⌝

def back (w : Schedule α) : Schedule α := ⌜(↧w).back⌝

def dil (w : Schedule α) (d : Hyper ℝ) : Schedule α := ⌜(↧w).dil ↧d⌝

def recolor (w : Schedule α) (f : Hyper (α → β)) : Schedule β := ⌜(↧w).recolor ↧f⌝

def signed (w : Schedule α) (d : Hyper ℝ) : Schedule α := ⌜(↧w).signed ↧d⌝

def subst (w : Schedule α) (f : Hyper (α → Word β)) : Schedule β := ⌜(↧w).subst ↧f⌝

def unit (a : Hyper α) : Schedule α := ⌜Word.unit ↧a⌝

def repeatN (w : Schedule α) (n : Hyper ℕ) : Schedule α := ⌜(↧w).repeatN ↧n⌝

def Positive (w : Schedule α) : Prop := ⌜(↧w).Positive⌝.truth

def q (s : HScheme) : Hyper ℕ := ⌜(↧s).q⌝

def n (s : HScheme) : Hyper ℕ := ⌜(↧s).n⌝

def count (s : HScheme) : Hyper ℕ := ⌜(↧s).count⌝

def trips (s : HScheme) (opened : Bool) : Hyper (List Trip) := ⌜(↧s).trips opened⌝

def word (s : HScheme) (opened : Bool) (desc ret : Hyper (ℕ → Word α)) : Schedule α :=
  ⌜(↧s).word opened ↧desc ↧ret⌝

end Hyperfinite.Hyper

/-! ## Analytic actions -/

namespace Hyperfinite.Excursion

open AsymptoticField

variable [Scale] {α X I : Type}

/-- Admissible schedules: length/durations subpower, and the atoms fit. -/
@[mk_iff] structure ScheduleFits (A : Hyper α → Prop) (w : Schedule α) : Prop where
  length : w.length.Small
  dur ⦃e⦄ : e ∈ w → e.dur.Slow
  atom ⦃e⦄ : e ∈ w → A e.atom

/-- Action of schedules on a domain of states.
`sig` is the signature: a disc of maps for each admissible schedule. -/
structure Action (α X I : Type) where
  allowed : Hyper α → Prop
  dom : X → Prop
  obs : I → X → 𝓡
  sig : Schedule α → 𝓡 → X → X

namespace Action

variable (a : Action α X I)

abbrev Fits := ScheduleFits a.allowed

def Near (x y : X) (r : ℝ) : Prop :=
  ∀ i, ‖a.obs i x - a.obs i y‖ ≤ r

def Agrees (x y : X) : Prop :=
  ∀ i, a.obs i x = a.obs i y

/-- Equivalent schedules for this action. -/
def Same (w v : Schedule α) : Prop :=
  ∀ ⦃u⦄, ‖u‖ < 1 → ∀ ⦃x⦄, a.dom x → a.Agrees (a.sig w u x) (a.sig v u x)

def coeff (w : Schedule α) (x : X) (i : I) : ℕ → 𝓡 :=
  dcoeff (fun u => a.obs i (a.sig w u x))

structure Param (u : 𝓡 → 𝓡) : Prop where
  disc : BDisc u 1
  maps ⦃t⦄ : ‖t‖ < 1 → ‖u t‖ < 1

/-- For joint analyticity: a class of disc plots, stable under the
actions even with varying disc parameter. -/
structure Atlas where
  plot : (𝓡 → X) → Prop
  const {x} : a.dom x → plot (fun _ => x)
  maps {f} : plot f → ∀ ⦃t⦄, ‖t‖ < 1 → a.dom (f t)
  disc {f} : plot f → ∀ i, BDisc (fun t => a.obs i (f t)) 1
  act {w u f} : a.Fits w → Param u → plot f →
    plot (fun t => a.sig w (u t) (f t))

structure Laws : Prop where
  atlas : Nonempty a.Atlas
  ni ⦃u x⦄ : ‖u‖ < 1 → a.dom x → ∀ i,
    NearlyInternalOn (fun w => a.obs i (a.sig w u x)) {w | a.Fits w}
  lip ⦃w u x y r⦄ : a.Fits w → ‖u‖ < 1 → a.dom x → a.dom y → a.Near x y r →
    a.Near (a.sig w u x) (a.sig w u y) r
  nil ⦃u x⦄ : ‖u‖ < 1 → a.dom x → a.Agrees (a.sig Hyper.nil u x) x
  zero ⦃w x⦄ : a.Fits w → a.dom x → a.Agrees (a.sig w 0 x) x
  append ⦃w v u x⦄ : a.Fits w → a.Fits v → ‖u‖ < 1 → a.dom x →
    a.Agrees (a.sig (w ++ v) u x) (a.sig v u (a.sig w u x))
  back ⦃w u x⦄ : a.Fits w → ‖u‖ < 1 → a.dom x →
    a.Agrees (a.sig w.back u (a.sig w u x)) x
  dil ⦃w u x⦄ : a.Fits w → ‖u‖ < 1 → a.dom x →
    ∀ ⦃d : Hyper ℝ⦄, 0 < d → d.Slow →
      a.Agrees (a.sig (w.dil d) u x) (a.sig w (d.col * u) x)

/-- The "planar" class in the domain allows patching by replacing
bad coordinates (the ones whose change we target to kill). -/
def Patches (planar : X → Prop) (bad : I → Prop) : Prop :=
  ∀ ⦃x y⦄, a.dom x → planar x → a.dom y →
    ∃ z, a.dom z ∧ planar z ∧ (∀ i, bad i → a.obs i z = a.obs i x) ∧
      ∀ i, ¬ bad i → a.obs i z = a.obs i y

def Good (planar : X → Prop) (bad : I → Prop) (w : Schedule α) : Prop :=
  ∀ ⦃u⦄, ‖u‖ < 1 → ∀ ⦃x⦄, a.dom x → planar x →
    ∀ i, bad i → a.obs i (a.sig w u x) = a.obs i x

end Action

end Hyperfinite.Excursion

/-!
## Positive peeling: data

The algebra problem is separating rates in the absence of negative
times. This is for Paper I's tail construction, its algebraic
extraction of shortened factors, and use of positive durations.

There is a long sample at depth N. We permit other samples, indexed
by depths at least j. These are the atoms of a schedule. Suppose we
have a family of actions of schedules, and a rate recurrence: varying
the depth by a common shift in all the samples, we have linear
recurrences for each output degree. There is a common annihilator
polynomial for positive degrees; and one factor of it already
annihilates the bad components on planar inputs.

Then the long sample can be padded (by appending short samples) so
as to have a short representative modulo a good action; with this
good action first, i.e. applied to the input.

The schedules constructed don't depend on the action; they use only
the recurrence data. We package here the construction of the recurrence
polynomials themselves, from specified root sets.

Everything is in Hyper degree/length parameters, which is essential
to conclude for **all** standard degrees.
-/

open Polynomial

namespace Hyperfinite.Hyper

open Excursion

def moved (P : Schedule ℕ) (l : Hyper ℕ) : Schedule ℕ :=
  P.recolor ⌜fun k => ↧l + k⌝

def natDegree (p : Hyper ℝ[X]) : Hyper ℕ := ⌜(↧p).natDegree⌝

def coeffAt (p : Hyper ℝ[X]) (i : Hyper ℕ) : Hyper ℝ := ⌜(↧p).coeff ↧i⌝

def evalAt (p : Hyper ℝ[X]) (x : Hyper ℝ) : Hyper ℝ := ⌜(↧p).eval ↧x⌝

def Monic (p : Hyper ℝ[X]) : Prop := ⌜(↧p).Monic⌝.truth

def stencilDot (p : Hyper ℝ[X]) (f : Hyper (ℕ → ℝ)) : Hyper ℝ :=
  ⌜∑ i ∈ Finset.range ((↧p).natDegree + 1), (↧p).coeff i * (↧f) i⌝

/-- Stencil from zero. In applications f is NI on the range;
we ask for vanishing in Col, expressed using representatives. -/
def Kills [Scale] (p : Hyper ℝ[X]) (f : Hyper ℕ → 𝓡) : Prop :=
  ∀ F : Hyper (ℕ → ℝ), (∀ i ≤ p.natDegree, (F i).ProjectsTo (f i)) →
    (p.stencilDot F).ProjectsTo 0

end Hyperfinite.Hyper

namespace Hyperfinite.Excursion

open AsymptoticField

structure Stencil where
  /-- Factor for negative rates. -/
  neg : Hyper ℝ[X]
  /-- The complementary factor. -/
  pos : Hyper ℝ[X]
  /-- Number of slots. -/
  slots : Hyper ℕ

def Stencil.both (s : Stencil) := s.neg * s.pos

def Stencil.fullPower (s : Stencil) := s.both.ipow s.slots

def Stencil.badPower (s : Stencil) := s.neg.ipow s.slots

variable [Scale]

structure SeparatedRoots (negative positive : Set (Hyper ℝ)) : Prop where
  countable_neg : negative.Countable
  countable_pos : positive.Countable
  weak : ∀ x ∈ negative, 2 * |x| ≤ 1
  slow : ∀ x ∈ positive, x.Slow
  apart : ∀ x ∈ negative, ∀ y ∈ positive, x ≠ y ∧ ((y - x)⁻¹).Slow

/-- Budget on the per-slot polynomial.
Room is allowed also for summing over the slots simultaneously. -/
@[mk_iff] structure SlotBound (slots j : Hyper ℕ) (p : Hyper ℝ[X]) : Prop where
  monic : p.Monic
  space : slots * (2 * (p.natDegree + 1)).ipow slots ≤ j
  limit : ∃ C : Hyper ℝ, 1 ≤ C ∧ (C.ipow slots).Slow ∧ ∀ i, |p.coeffAt i| ≤ C

structure Stencil.Valid (s : Stencil) (j : Hyper ℕ) (negative positive : Set (Hyper ℝ)) :
    Prop where
  roots_neg : ∀ x ∈ negative, s.neg.evalAt x = 0
  roots_pos : ∀ x ∈ positive, s.pos.evalAt x = 0
  large : s.slots.Big
  small : s.slots.Small
  neg : SlotBound s.slots j s.neg
  both : SlotBound s.slots j s.both

@[mk_iff] structure ShortSample (j : Hyper ℕ) (h : Schedule ℕ) : Prop where
  fits : ScheduleFits (fun k => j ≤ k ∧ k ≤ j + j) h
  pos : h.Positive
  inv ⦃e⦄ : e ∈ h → (e.dur⁻¹).Slow

namespace Action

variable {S I : Type}

/-- Kills on all tests at the specified inputs and coordinates,
over every standard degree above zero. The depth shifts are
simultaneous in all samples of a word P, and must fit the range
j to U. -/
def Recurs (a : Action ℕ S I) (x : S) (i : I) (j U : Hyper ℕ) (p : Hyper ℝ[X]) : Prop :=
  ∀ (P : Schedule ℕ) l s, ScheduleFits (· ≤ s) P →
    j ≤ l → l + s + p.natDegree ≤ U →
    ∀ n, 0 < n → p.Kills (fun k => a.coeff (P.moved (l + k)) x i n)

/-- Rate recurrence hypothesis. -/
structure Rates (a : Action ℕ S I) (planar : S → Prop) (bad : I → Prop)
    (j U : Hyper ℕ) (s : Stencil) : Prop where
  full ⦃x⦄ : a.dom x → ∀ i, a.Recurs x i j U s.fullPower
  bad_coord ⦃x i⦄ : a.dom x → planar x → bad i → a.Recurs x i j U s.badPower

end Action

/-- After action by a schedule preserving bad coordinates on planar
inputs, the long sample (followed by short padding) has the same
effect as a positive schedule of short samples; likewise in reverse.
The conclusion states the preservation (`Good`); the action laws
supply matching. -/
structure Peels (j N : Hyper ℕ) (s : Stencil) (h k : Schedule ℕ) : Prop where
  short_h : ShortSample j h
  short_k : ShortSample j k
  good {S I : Type} (a : Action ℕ S I) (planar : S → Prop) (bad : I → Prop) :
    a.Laws → (∀ m, j ≤ m → m ≤ N + j → a.allowed m) →
    a.Patches planar bad → a.Rates planar bad j (N + j) s →
    a.Good planar bad ((N.unit ++ k) ++ h.back) ∧
    a.Good planar bad (h ++ (N.unit ++ k).back)

end Hyperfinite.Excursion

end

end OAI.Analysis.AsymptoticField
