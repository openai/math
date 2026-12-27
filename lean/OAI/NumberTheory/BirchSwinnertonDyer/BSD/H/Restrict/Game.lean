module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Cube


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real SharedCat P2 Primary

variable {ι : Type} [Fintype ι] {r : Round ι}

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

variable {V : Type}

namespace Round

variable (r : Round ι)

/-- Maximal overhead (singleton budget sum over desired mass). -/
def overhead := r.L ^ (32 * (r.D + 1))

/-- Lower-order scale (total negligible even after overhead). -/
def fee := r.δ / (1000 * r.overhead)

/-- Tiny errors from the showcase. -/
def tiny := Showcase.tiny ι r.N

/-- Extra large-parameter conditions used in moves. -/
structure Ready : Prop extends r.Ok where
  depth : 1000 * r.D * r.ε ≤ 1
  asym : 1 / √r.N ≤ r.fee ^ 2

attribute [irreducible] fee overhead tiny

end Round

namespace Move

structure Bank (X : Type) [CompleteLattice X] where
  set : Finset (Score X)
  target : ℝ

namespace Bank

def reserve (P : Bank X) (s : Stage r) := (P.set.card + 1) * (s.q * r.L)

structure Good (P : Bank X) (s : Stage r) : Prop where
  pos : 0 < P.target
  std ⦃F⦄ : F ∈ P.set → s.Standard F
  card : P.reserve s ≤ r.overhead * P.target

variable (P : Bank X) (s : Stage r) (G : Score X → Score Y)

/-- Join of all high levels. -/
def join (j : ℝ) : Y := ⨆ F ∈ P.set, s.hi G F j

def profile (f : Score X) : Profile where
  m z := size (P.join s G z) / P.target
  gap u z := dirDist (P.join s G z) ((s.zoom G f).level u) / P.target

attribute [irreducible] join reserve

end Bank

/-- Costs are scaled within each move. Here `Offer` asks for at least
the specified total parameter in original units, and with the indicated
local comparisons (up to tiny similarity error). -/
def Offer (r : Round ι) (e : Effects X V) (target : ℝ)
    (R : Score X → Score X → Prop) : Prop :=
  ∃ (S : Finset V) (α : V → ℝ), target ≤ ∑ v ∈ S, e.weight v * α v ∧
  ∀ v ∈ S, 0 < α v ∧ ∃ f g, R f g ∧
    (e.similar f g v (α v) r.tiny ∨ e.similar g f v (α v) r.tiny)

/-- A pricing rule in current normalized units. -/
structure Ledger (s : Stage r) (e : Effects X V)
    (G : Score X → Score Y) (M : ℝ) where
  finite : Y → Prop
  cost : Y → ℝ
  bot : finite ⊥
  sup {x y} : finite x → finite y → finite (x ⊔ y)
  inf {x y} : finite x → finite y → finite (x ⊓ y)
  nonneg {x} : finite x → 0 ≤ cost x
  zero : cost ⊥ = 0
  submod {x y} : finite x → finite y →
    cost (x ⊔ y) + cost (x ⊓ y) ≤ cost x + cost y
  /-- Bonus on excess intersection; `b` bounds total directed gap
  error, averaged on an interval of score length `h`. -/
  rebate {x y} : finite x → finite y →
    ∀ ⦃q R⦄, Offer r e (M*q) R → 0 ≤ q →
    ∀ (l : ℝ) ⦃h⦄, 0 < h → ∀ b,
    (∀ f g, R f g →
      dirDist ((s.zoom G f).level l) x +
      (∫ t in (0:ℝ)..1, dirDist y ((s.zoom G g).level (l + h*t))) ≤ b) →
    cost (x ⊔ y) + cost (x ⊓ y) ≤
      cost x + cost y - q * (h * (dirDist y x - b) - r.tiny)
  /-- Crude price bound for all levels. -/
  cheap {f} : 0 ≤ f → f ≤ Score.const 1 → e.cheap f (M * r.tiny) →
    ∀ l, finite ((s.zoom G f).level l) ∧ cost ((s.zoom G f).level l) ≤ r.tiny
  /-- Sharper price of a witness high level (using Tails.degree in the
  construction). -/
  high {F} (hF : s.Standard F) (h : e.cheap F (M * (1+r.fee))) {j : ℝ} (hj : |j| ≤ log r.L) :
    finite (s.hi G F j) ∧
    cost (s.hi G F j) ≤ (1 + 2*r.fee) * size (s.hi G F j) + 2*s.τ

/-- Stage hypotheses. -/
structure Trusted (s : Stage r) (e : Effects X V)
    (G : Score X → Score Y) : Prop where
  tails : s.Tails G
  add ⦃f g : Score X⦄ : f.Bounded → g.Bounded → s.zoom G (f + g) = s.zoom G f + s.zoom G g
  ledgers : ∀ M : ℝ, 0 < M → Nonempty (Ledger s e G M)

/-- One move: comparisons offered for
* each old witness, matching a new witness (or nearly);
* an auxiliary test with low predictions on every new witness,
  matching tests with high predictions on every new witness;
* current test, matching or exceeding next test. -/
structure Switch (s : Stage r) (e : Effects X V) (M : ℝ)
    (i : WithBot ι) (d : ℝ) (P Q : Bank X) (f g : Score X) : Prop where
  pos : 0 < M
  ratio : P.target = s.K i * Q.target
  old : P.Good s
  new : Q.Good s
  old_price : ∀ F ∈ P.set, e.cheap F (M * r.tiny)
  new_price : ∀ F ∈ Q.set, e.cheap F (M * (1+r.fee))

  raise : ∀ F ∈ P.set, Offer r e (M * ((1-4*r.ε) * s.v i)) fun a b =>
    b = F ∧ s.Standard a ∧
    ∃ F' ∈ Q.set, r.W * s.σ^2 * (1-r.spacing) ≤ a.inner F'

  aux : ∃ a : Score X, 0 ≤ a ∧ a ≤ Score.const 1 ∧ e.cheap a (M * r.tiny) ∧
    (∀ F ∈ Q.set, s.pred F a ≤ 0) ∧
    Offer r e (M * (1-r.fee)) (fun a' b =>
      a' = a ∧ 0 ≤ b ∧ b ≤ Score.const 1 ∧ ∀ F ∈ Q.set, 1-r.fee ≤ s.pred F b)

  d_lo : 1 / r.N ≤ d
  old_test : 0 ≤ f ∧ f ≤ Score.const 1 ∧ e.cheap f (M * r.tiny)
  nonneg : 0 ≤ g
  comp : ∀ t, IsComplemented (g.strict t)
  test : Offer r e (M * ((1-r.fee) / d)) fun a b =>
    a = f ∧ g ≤ b ∧ b ≤ Score.const 1

end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
