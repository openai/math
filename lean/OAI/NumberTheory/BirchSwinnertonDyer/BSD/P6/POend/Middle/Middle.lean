module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Isolated

/-!
# The Middle Criteria

Coordinate theorem specification between PO endgame and Pipe geometry.
The [proof of `Principle`](Principle.lean) applies
the arithmetic rank lemmas to the comparisons furnished by Post.
The only assumptions are on actual arithmetic Seeds and
their flags. In particular no Ad synthetic primitives in the theorem
statement. `Principle` is the target.

## Setup

We are given a batch of generating seeds, all at a common arithmetic
base, a unimodular integral basis change on the total ambient space,
and a pair of nested coordinate subspaces K ⊆ L in the new coordinates.
The **middle** refers to L modulo K.

Monodromy at the puncture preserves K,L and acts identically on the middle.
Sufficiently near the identity in the absolute Galois group, the arithmetic
action preserves K,L too. This yields a local Galois action Y on the dyadic
middle.

An ambient complex flag step hits a middle vector if that vector lifts
in L to a vector in the step. For a fixed integral row e on the middle,
a dyadic middle vector is "dead" if e kills its orbit locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
open Matrix Filter Topology
open BSD.Ad.Door BSD.Common.TruncPath

section Ambient

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `x` is attained by U on the middle space (in the new coordinates). -/
def Hit (b : Rotor ι) (s : Split ι) (U : Submodule ℂ (ι → ℂ)) (x : s.V → ℂ) : Prop :=
  ∃ y, Split.On s.L y ∧ s.drop y = x ∧ b.write ℂ *ᵥ y ∈ U

end Ambient

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
variable (d : Batch L t a) (b : Rotor d.I) (s : Split d.I)

/-- Rational monodromy in new coordinates. -/
def loopQ : Matrix d.I d.I ℚ :=
  b.spin ℚ ((Int.castRingHom ℚ).mapMatrix d.mon)

/-- Galois action in new coordinates. -/
def gal₂ (g : L.G) : Matrix d.I d.I ℚ_[2] :=
  b.spin ℚ_[2] (PadicInt.Coe.ringHom.mapMatrix (d.gal g))

/-- Middle Galois action as a local family (without group law in the type). -/
def Y (g : L.G) : Matrix s.V s.V ℚ_[2] :=
  s.mid (gal₂ d b g)

/-- Hypotheses common to the three criteria. -/
structure Steady : Prop where
  loop : s.Stable (loopQ d b)
  mid_loop : s.mid (loopQ d b) = 1
  gal : ∀ᶠ g in 𝓝 (1 : L.G), s.Stable (gal₂ d b g)

/-- Space cut out by translates in a neighborhood of 1. -/
def Dead (e : s.V → ℤ) (x : s.V → ℚ_[2]) : Prop :=
  ∀ᶠ g in 𝓝 (1 : L.G), (fun i => (e i : ℚ_[2])) ⬝ᵥ (Y d b s g *ᵥ x) = 0


/-- Extra hypotheses for Criterion B, using flags evaluated along quill arcs.
As usual high means eventually as imaginary part tends to infinity. -/
structure Calyx (e : s.V → ℤ) (q : d.J → Quill) (j : s.V) : Prop where
  zero_full : ∀ᶠ z in high, ∀ x, Hit b s (d.F (d.points q z) 0) x
  upper : ∀ᶠ z in high, ∀ x, Hit b s (d.F (d.points q z) 1) x →
    (fun i => (e i : ℂ)) ⬝ᵥ x = 0
  special : ∀ᶠ z in high, ∃ x, Hit b s (d.F (d.points q z) 1) x ∧ x j = 1

/-- Extra hypotheses for Criterion C.
The middle has at least two coordinates. Locally Galois acts by matrices
with v-th row and column as in the identity matrix. v is an isolated unit
frame coordinate (think appended trivial factor). The limit flag hits
everything at step zero and only the zero vector at step one. -/
structure Marker (v : s.V) : Prop where
  other : ∃ u, u ≠ v
  axis : ∀ᶠ g in 𝓝 (1 : L.G), ∀ i,
    Y d b s g v i = (1 : Matrix s.V s.V ℚ_[2]) v i ∧
    Y d b s g i v = (1 : Matrix s.V s.V ℚ_[2]) i v
  isolated : ∀ p, Isolated v.val (b.read ℂ * d.g p)
  zero_full : ∀ x, Hit b s (d.limit 0) x
  upper : ∀ x, Hit b s (d.limit 1) x → x = 0


/-- The criteria.

A. The dead space is rational (spanned by its rational vectors).
B. Under the Calyx hypotheses the dead space is nonzero.
C. Under the Marker hypotheses a nonzero vector off the axis is Galois-fixed locally.
-/
structure Criteria : Prop where
  rational (e : s.V → ℤ) (x : s.V → ℚ_[2]) : Dead d b s e x →
    x ∈ Submodule.span ℚ_[2] {y | Dead d b s e y ∧
      ∃ z : s.V → ℚ, y = fun i => (z i : ℚ_[2])}
  calyx {e : s.V → ℤ} {q : d.J → Quill} {j : s.V} :
    Calyx d b s e q j → ∃ x, x ≠ 0 ∧ Dead d b s e x
  marker {v : s.V} :
    Marker d b s v → ∃ x : s.V → ℚ_[2], x ≠ 0 ∧ x v = 0 ∧
      ∀ᶠ g in 𝓝 (1 : L.G), Y d b s g *ᵥ x = x

/-- The universal statement for Middle Criteria. -/
def Principle : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {d : Batch L t a} {b : Rotor d.I} {s : Split d.I},
    Steady d b s → Criteria d b s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
