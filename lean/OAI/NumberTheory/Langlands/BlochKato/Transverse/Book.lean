module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Seed
public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Global

/-!
# Resolution with displacement variance

This file adds the finite mesh canopy result and global half-line energy theorem.
Still tilt needs no certificate assumption: it is always Optimized at zero cost.
Global result is for still tilt.

We use doubled conventions, e.g. in the global theorem means and variance canopy
share a budget of **twice** the model surplus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

variable (R : Radar F) (M : F.Model) (C : FlagChain F.Generic n)
    {p : Nat.Primes} {S : Finset Nat.Primes}

namespace Basin

variable (b : Basin F p)

/-- Canopy at phase z. See Curve.canopy_mono, canopy_concave, le_canopy, canopy_le. -/
def roof (z : PhasePair G p) :=
  Curve.canopy fun s => Real.sqrt (b.spread R M C s z)

/-- Pick just one vertex. -/
def peek (s : b.m.Index) :=
  ∫ z, b.spread R M C s z / s.val ∂legMeasure G p

end Basin

namespace Trial

variable (b : Trial F S)

def claim :=
  ∑ p : S, ∫ z, ‖(b p).roof R M C z‖ ^ 2 ∂legMeasure G p

/-- The integrated canopy claim is the supremum of panel settlements and
fits along with strain in the energy budget. -/
structure Covered (cost : ℝ) : Prop where
  measured (p : S) : (b p).Measured R M C
  memLp (p : S) : MemLp ((b p).roof R M C) 2 (legMeasure G p)
  lub : IsLUB (Set.range (b.variance R M C)) (b.claim R M C)
  single (s : (p : S) → (b p).m.Index) :
    ∑ p : S, (b p).peek R M C (s p) ≤ b.claim R M C
  energy : b.strain R M C + b.claim R M C ≤ 2*surplus M C + 2*cost

end Trial

def Coverage :=
  ∀ {S} {b : Trial F S} (_ : b.Level R M) {cost : ℝ}, b.Optimized R M cost →
    ∀ {n} {C : FlagChain F.Generic n}, RegularFlag C → b.Covered R M C cost

namespace Still

abbrev waves (B : Surface G) (p : B.good) :=
  legMeasure G p

/-- Height for means at prime, step, ray and phase. -/
def e (p : B.good) (i : Fin n) (s : ℝ) (z : PhasePair G p) :=
  let o := shadow R M p z
  o.step s (o.still s) C i / Real.sqrt (C.mass i)

/-- Obstacle height. -/
def height (p : B.good) (s : ℝ) (z : PhasePair G p) :=
  let o := shadow R M p z
  Real.sqrt (o.spread s (o.still s) C)

def Global :=
  ∀ {n} {C : FlagChain F.Generic n}, RegularFlag C →
    Canopy.Global (waves B) (e R M C) (height R M C) (2 * surplus M C)

end Still

structure Resolution (c : Corners F) : Prop extends Seed R c where
  cover (M : F.Model) : M.Admissible → Coverage R M
  field (M : F.Model) : M.Admissible → Still.Global R M

end OAI.NumberTheory.Langlands.BlochKato.Transverse
