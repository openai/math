module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Moment
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Call
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Chain
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {v : Dims kindBlocks}

/-- One instance photographed in paired coordinates. -/
structure Photo (O : Orchard v) (n : ℕ) where
  basic : O.Basic
  Z : Subst v (jointDims n)
  stage : O.Stage
  chain : FChain O.Term
  ok (e) : O.Interval stage (chain.lo e) (chain.hi e)
  pos (e) : 0 < O.r stage (chain.hi e) - O.r stage (chain.lo e)

variable {n : ℕ}

namespace Photo
variable {O : Orchard v} (p : Photo O n)

abbrev lane : Deck where
  α := O.Lane
  w := O.w
  nonneg s := (p.basic.w_pos s).le
  sum := p.basic.weight_sum

abbrev step : Deck where
  α := p.chain.ι
  w e := O.r p.stage (p.chain.hi e) - O.r p.stage (p.chain.lo e)
  nonneg e := (p.pos e).le
  sum := by rw [p.chain.telesc, p.basic.r_top, p.basic.r_bot, sub_zero]

def color (s : O.Lane) : Palette n := p.Z.pull (O.g s)

def call (e : p.chain.ι) (x : Test n) (t : ℝ) : ℝ :=
  O.call p.stage (p.chain.lo e) (p.chain.hi e) (p.Z.probe x) t

end Photo

/-- Sequence of photos at fixed dimension. -/
structure Album {v : ℕ → Dims kindBlocks} (O : ∀ i, Orchard (v i)) (n : ℕ) where
  atIndex (i : ℕ) : Photo (O i) n

namespace Album

variable {v : ℕ → Dims kindBlocks} {O : ∀ i, Orchard (v i)}

instance : CoeFun (Album O n) (fun _ => ∀ i, Photo (O i) n) := ⟨atIndex⟩

variable (P : Album O n)

abbrev D (i : ℕ) : Deck := (P i).lane
abbrev E (i : ℕ) : Deck := (P i).step
def G : Labels n P.D := fun i => (P i).color

/-- Moment comparison with call-price realization on step labels. -/
structure Success (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ)
    (H : Labels n P.E) : Prop where
  moments : Moments l β M P.G H
  err (x : Test n) (t : ℝ) :
    Tendsto (fun i => ∑ e, |(P i).call e x t -
      (P.E i).w e * max (t + eval (H i e) x) 0|) l (𝓝 0)

end Album

end OAI.NumberTheory.BSD.RADCOM.C05.Law
