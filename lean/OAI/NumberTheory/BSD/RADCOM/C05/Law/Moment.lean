module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Deck
public import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Equal-sized coordinates for paired axes. -/
abbrev jointDims (n : ℕ) : Energy.Dims kindBlocks where
  dim _ := Fin n

end OAI.NumberTheory.BSD.RADCOM.C05

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

abbrev Palette (n : ℕ) := Form (jointDims n)
abbrev Test (n : ℕ) := Probe (jointDims n)

variable {n : ℕ}

def eval (A : Palette n) (x : Test n) : ℝ := x.sq.dot A

/-- Squared pairing, nonzero only across kinds. -/
def link (x y : Test n) : ℝ :=
  if x.idx = y.idx then 0 else (dotProduct x.vec y.vec)^2

theorem link_self (x : Test n) : link x x = 0 := ite_eq_left rfl

abbrev Labels (n : ℕ) (D : ℕ → Deck) :=
  ∀ i, (D i).α → Palette n

variable {D E : ℕ → Deck}

def Bounded (l : Filter ℕ) (M : ℕ → ℝ) (G : Labels n D) : Prop :=
  ∀ (j : ℕ) (c : kindBlocks) (a b : Fin n), ∀ᶠ i in l,
    ((D i).avg fun s => |(G i s c).mat a b| ^ j) ≤ M j

def Covary (l : Filter ℕ) (β : ℝ) (G : Labels n D) (H : Labels n E) : Prop :=
  ∀ x y : Test n, Tendsto (fun i =>
    (E i).avg (fun e => eval (H i e) x * eval (H i e) y) -
    (D i).avg (fun s => eval (G i s) x * eval (G i s) y)) l (𝓝 (β * link x y))

structure Moments (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ)
    (G : Labels n D) (H : Labels n E) : Prop where
  lane : Bounded l M G
  step : Bounded l M H
  covary : Covary l β G H
  orth {m} (x : Fin m → Test n) :
    (∀ a b, link (x a) (x b) = 0) →
    Tendsto (fun i =>
      (E i).avg (fun e => ∏ j, eval (H i e) (x j)) -
      (D i).avg (fun s => ∏ j, eval (G i s) (x j))) l (𝓝 0)

end OAI.NumberTheory.BSD.RADCOM.C05.Law
