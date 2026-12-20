module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.API
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Stencil

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits

/-- Inputs of a quadratic problem. -/
abbrev Problem.Wire (A : Problem ι) := A.X ⊕ A.Y

def Problem.color (A : Problem ι) : A.Wire → Sector ι := Sum.elim A.sx A.sy

namespace Grouping
variable (G : Grouping A)

abbrev Port := G.X ⊕ G.Y

def mark : A.Wire → G.Port := Sum.map G.gx G.gy

def parses (z : G.Z) : G.Port → G.Port → Prop
  | .inl x, .inr y => G.E x y z
  | _,_ => False

end Grouping

variable {S : Scene}

/-- Physical tap depth used on outputs. Small enough to keep probe thresholds
safely below the valuation of `2`. -/
def beat := Real.log 2 / 8

lemma beat_pos : 0 < beat := by unfold beat; positivity

/-- Bottom of the spectral band for each input. -/
def Tint.minima (T : Tint) : A.Wire → ℝ := Sum.elim (fun _ => 1) (fun _ => T.δ)

/-- Stencil for the Bank payout with additional control relating slots and
probes to sectors and bands. `point` assigns each probe an output group. -/
structure Beacon (A : Problem ι) (a : Chart S ι) where
  T : Tint
  G : Grouping A
  F : Fleet
  J : Stencil (frame a) F G.Port
  point : F.Entry → G.Z

namespace Beacon
variable {a : Chart S ι} (B : Beacon A a)

/-- The `level` requirement will ensure Out can pay probe thresholds;
`margin` ensures robust momentum localization. -/
structure Good : Prop where
  tint : B.T.Good
  range : A.Range ((1-B.T.q)*B.T.δ) ((1+B.T.q)*B.T.δ)
  groups : B.G.Valid
  bank : B.J.Good
  edge (j) : B.J.edge j = B.G.parses (B.point j)
  cover : ∀ s, ∀ p ∈ closure (B.J.D s), ∃ i : A.Wire, B.J.tag s = B.G.mark i ∧
    mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (B.T.minima i) (2 * B.T.minima i)
  low k : B.J.h k ≤ 2 * beat
  level : ∀ j, ∀ p ∈ B.J.Z j, B.J.h j.1 ≤ beat * p.fst
  margin : ∀ j, ∀ p ∈ closure (B.J.Z j),
    mom ι p ∈ interior {q | B.G.CoverZ (B.point j) q} ∧
    p.fst ∈ Ioo (1+10*B.T.q) (2-10*B.T.q)

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
