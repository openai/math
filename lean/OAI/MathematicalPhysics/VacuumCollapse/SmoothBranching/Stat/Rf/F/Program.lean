module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Hit

/-!
# Preparing data for one statistical evolution

* Take an effective slab and give it a `Program`: longitudinal gauge,
  spectral prescription, and an open seed for statistical fields.
* The play condition: for the **given** noise realization, some parameter
  in that seed hits a set of geometric Cauchy data.
* This is used on each of the two decks of a door. In particular, there
  is no need to express all the possible welds in a single parameter
  space after the programs are selected. The open seed is fixed; what
  it will hit may depend arbitrarily on the realization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open Ultra DeckStat

/-- Weighted initial increment. The reference Cartan solution uses
the unsplit variables (zero connection potential); reference
momentum comes only from the auxiliary field (not the gas). -/
def shot (s : Slab) (b : Slab.Bottom) : FSeq 3 I :=
  load (fun x => b.sp x - (s.u (tx 0 x)).toSplit.spatial)
       (fun x => b.mom x - s.Y (tx 0 x) 0)

lemma vflipConj_shot (s : Slab) (b : Slab.Bottom) : vflipConj (shot s b) = shot s b :=
  vflipConj_load _ _

section
variable [Freq]

set_option genSizeOf false in
set_option genInjectivity false in
structure Program where
  long : Hy Long
  ink : Hy Ink
  P : Hy Type
  test : Testable P
  seed : Family (P → Blocks I NoiseSlot)

namespace Program

variable (a : Program) (s : Hy Slab)

def medium : Hy (MSym 3 I I) := qInit Freq.N (fun x => s.u (tx 0 x)) a.long a.ink

structure Good : Prop where
  long : LongGood a.long
  ink : Ink.Good a.ink
  paint : Ink.Paint a.ink (fun x => s.f (tx 0 x))
  seed : Seed a.seed

def Play (g : Family Dice) (b : Hy Slab.Bottom) : Prop :=
  ∃ p : Family a.P, Hit (a.medium s) g (shot s b) (a.seed p)

end Program
end

open Filter

/-- Return from a played program: with high probability, for every
bottom whose weighted state is hit, if it also meets the geometric
initial requirements, we obtain an actual solution with the
specified finite orders and scale parameters. -/
class ReturnAPI : Prop where
  evolve [Freq] [Later] {f : Hy (ℝ → Slab)} {δ ℓ : Hy ℝ}
    (hf : Std 2 f) (hδ : Std 2 δ) (havef : ∀ n : ℕ, Ev (Slab.Family f n δ))
    (hℓ : Ev (|ℓ| ≤ δ))
    {a : Program} (h : a.Good (f ℓ)) :
    ∀ᶠ g in odds, ∀ b : Hy Slab.Bottom,
      (∀ n : ℕ, Ev ((f ℓ).Initial b n)) → a.Play (f ℓ) g b →
      ∀ (k m : ℕ) (M τ : Hy ℝ), Std 2 M → Std 2 τ → Ev (0 < τ) →
        Ev (∃ s : Geometry.Kernel.Scale, s.Good m ∧ M < s.K ∧ s.reach * s.K ^ 2 ≤ τ ∧
          ∃ u, (f ℓ).Back b k τ s u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
