module

public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import OAI.NumberTheory.Langlands.BlochKato.Curve

/-!
# Thermal tilt specification

See P9 SW/E4. This file gives lightweight syntax independent of the decomposition
of an ordinary thermal model into slots.

At a phase pair we see two axes and relative legs ("beams"). Each has a thermal
tone, with all but finitely many zero in applications. We may tilt if the tones
are realizable in one common coordinatization of the external labels, on disjoint
coordinates ("lanes") per beam. Diagonal shifts from the seen temperatures on
each lane have Dirichlet cost. Additionally one "relay" shift in mixed coordinates
is allowed with restricted range, at its own Dirichlet cost.

The relay supports a sequential mode: two lanes whose temperatures, AFTER diagonal
shifts, are equal through the stop. After a gate on these two lanes one may shift the
temperature on the first by a one-sign curve supported before the stop. On any beams
touched by the pair require linearity of original beam factors through stop; similarly
for those two lanes individually after diagonal shifts. This is under either orientation
of the mesh; on the backward range "linear" means constant in standard ray coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

inductive Beam
| h
| v
| leg (n : ℤ)
deriving DecidableEq

namespace Tilt

open Lab

variable (A : Lab finiteKit) (M : Mesh)

/-- One lane optionally assigned to a beam. -/
structure Origin where
  beam : Option Beam := none
  temp : ℝ := 0

def Origin.coeff (o : Origin) (b : Beam) : ℝ := if o.beam = some b then o.temp else 0

/-- `m b j` is the factor (e.g. `min 1 (e^x · s)`) scaling a tone at ray j. -/
def Origin.depth {M : Mesh} (m : Beam → M.Index → ℝ) (o : Origin) (j : M.Index) : ℝ :=
  match o.beam with
  | some b => m b j * o.temp
  | none => 0

structure Plan where
  I : Type
  [finite : Fintype I]
  L : I → Lab finiteKit
  p : Parts A L
  origin : I → Origin
  diag : I → Curve M

attribute [instance] Plan.finite

variable {A M}

abbrev Factors (M : Mesh) := Beam → M.Index → ℝ

def Plan.base (p : Plan A M) (b : Beam) : Tone A :=
  Tone.ofParts p.p (fun i => (p.origin i).coeff b)

/-- Twice diagonal cost, i.e. sum of Dirichlet norm squares times rates. -/
def Plan.normSq (rate : Lab finiteKit → ℝ) (p : Plan A M) : ℝ :=
  ∑ i, rate (p.L i) * (p.diag i).pair (p.diag i)

/-- Temperatures after diagonal shifts, before relay. -/
def Plan.post (p : Plan A M) (m : Factors M) (j : M.Index) (i : p.I) :=
  (p.origin i).depth m j + (p.diag i).eval j.val

def Plan.tone (p : Plan A M) (m : Factors M) (j : M.Index) :=
  Tone.ofParts p.p (p.post m j)

structure Range (M : Mesh) where
  stop : M.Index
  backward : Bool

def Range.thru (r : Range M) (j : M.Index) : Prop :=
  if r.backward then r.stop ≤ j else j ≤ r.stop

def Range.Linear (r : Range M) (f : M.Index → ℝ) : Prop :=
  ∃ c : ℝ, ∀ j, r.thru j → f j = if r.backward then c else c * j.val

structure Relay (p : Plan A M) where
  i₁ : p.I
  i₂ : p.I
  r : Range M
  h : Curve M
  after : Parts A p.L

namespace Relay

variable {p : Plan A M}

def Valid (t : Relay p) (m : Factors M) : Prop :=
  let i := t.i₁
  let k := t.i₂
  let pair (z : Parts A p.L) (a : A) := (z.get i a, z.get k a)
  i ≠ k ∧
  (∀ a b, pair t.after a = pair t.after b ↔ pair p.p a = pair p.p b) ∧
  (∀ l, l ≠ i → l ≠ k → t.after.get l = p.p.get l) ∧
  (∀ j, t.r.thru j → p.post m j i = p.post m j k) ∧
  t.r.Linear (fun j => p.post m j i) ∧
  (∀ b, (p.origin i).beam = some b ∨ (p.origin k).beam = some b → t.r.Linear (m b)) ∧
  (∀ j, ¬ t.r.thru j → t.h.eval j.val = 0) ∧
  t.h.eval t.r.stop.val = 0 ∧
  ((∀ j : M.Index, 0 ≤ t.h.eval j.val) ∨ (∀ j : M.Index, t.h.eval j.val ≤ 0))

def normSq (rate : Lab finiteKit → ℝ) (t : Relay p) : ℝ :=
  rate (p.L t.i₁) * (t.h.pair t.h)

open scoped Classical in
def tone (t : Relay p) (m : Factors M) (j : M.Index) : Tone A :=
  if t.r.thru j then
    Tone.ofParts t.after (fun i => p.post m j i + if i = t.i₁ then t.h.eval j.val else 0)
  else p.tone m j

end Relay

end Tilt

/-- The active thermal tilt criterion with budget on **twice** cost. -/
def CanTilt (rate : Lab finiteKit → ℝ) {A : Lab finiteKit} {M : Mesh}
    (base : Beam → Tone A) (m : Tilt.Factors M)
    (final : M.Index → Tone A) (twice : ℝ) : Prop :=
  ∃ p : Tilt.Plan A M, p.base = base ∧
    ((final = p.tone m ∧ p.normSq rate ≤ twice) ∨
      ∃ t : Tilt.Relay p,
        t.Valid m ∧ final = t.tone m ∧ p.normSq rate + t.normSq rate ≤ twice)

end OAI.NumberTheory.Langlands.BlochKato
