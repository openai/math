module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shadow

/-!
# Phase-integrated tilt energy: trajectories formulation

With any finite selection of primes and rays. Notation:
* Basin - chosen trajectories at one prime.
* Panel - a strictly bent polygon at that prime, permitted to vary between
  finitely many measurable phase patches.
* Trial - collection of Basins.
* Receipted - our certificate criterion, with a *summed* bill.
  Allowed-condition kernel must reach the tilted trajectories (or ones
  differing by sub-leading gap).
* Sponsored - weaker: pointwise calibrated (see `Shadow.Paid`).
* Optimized - sponsored at every choice of panels.

We do not address here how to achieve certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

variable {p : Nat.Primes}

/-- A family/polygon at a prime, piecewise constant on phase patches. -/
structure Panel (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (m : Mesh) (p : Nat.Primes) where
  shape : SimpleFunc (PhasePair G p) (Curve m)
  pos (z s) : 0 < (shape z).curv s

structure Basin (F : Fam B.D) (p : Nat.Primes) where
  m : Mesh
  Y : PhasePair G p → m.Index → ℝ → F

/-- Two-stage tests of measurability of gaps; enough for the bill. -/
structure Gaps (R : Radar F) (f : PhasePair G p → F) : Prop where
  rhs (x) : AEMeasurable (fun z => R.j p z x (f z)) (legMeasure G p)
  lhs (x y w) : AEMeasurable (fun z => R.j p z (((f z) ⊓ x) ⊔ y) w) (legMeasure G p)

variable (R : Radar F) (M : F.Model) (C : FlagChain F.Generic n)

def surplus :=
  (∑ i, (M.chiOn (C.lo i) (C.hi i)).toReal) - M.chi.toReal

namespace Basin

variable (b : Basin F p)

structure Level : Prop where
  floats : ∀ᵐ z ∂legMeasure G p, ∀ s,
    (shadow R M p z).Floats s.val (b.Y z s) 0
  gaps (s t) : Gaps R (fun z => b.Y z s t)

/-- Kernel criterion for this slope and bill. -/
def Pass (z : PhasePair G p) (P : Curve b.m) (twice : ℝ) :=
  ∃ Z : b.m.Index → ℝ → F,
    (∀ s, F.Rolls p s.val (Z s)) ∧ (shadow R M p z).Near (b.Y z) Z ∧ ∃ k,
      Reaches (R.j p z) k Z P ∧ Budgeted (R.j p z) M k P 0 twice

def curve (i : Fin n) (z : PhasePair G p) :=
  let e := (shadow R M p z).profile (b.Y z)
  e (C.hi i) - e (C.lo i)

def spread (s : b.m.Index) (z : PhasePair G p) :=
  (shadow R M p z).spread s.val (b.Y z s) C

def strain (z : PhasePair G p) :=
  Radar.strain C ((shadow R M p z).profile (b.Y z))

def variance (A : Panel G b.m p) (z : PhasePair G p) :=
  (shadow R M p z).varianceTerm (b.Y z) C (A.shape z)

structure Measured : Prop where
  displacement : ∀ᵐ z ∂legMeasure G p, ∀ s,
    (shadow R M p z).Displacement s.val (b.Y z s) C
  memLp (i) : MemLp (b.curve R M C i) 2 (legMeasure G p)
  spread (s) : Integrable (b.spread R M C s) (legMeasure G p)
  strain : Integrable (b.strain R M C) (legMeasure G p)
  variance (A) : Integrable (b.variance R M C A) (legMeasure G p)

end Basin

abbrev Trial (F : Fam B.D) (S : Finset Nat.Primes) := ∀ p : S, Basin F p

namespace Trial

variable {S : Finset Nat.Primes} (b : Trial F S)

structure Level : Prop where
  good : ∀ p ∈ S, p ∈ B.good
  level (p : S) : (b p).Level R M

abbrev Panels := ∀ p : S, Panel G (b p).m p

def Receipted (A : b.Panels) (cost : ℝ) :=
  ∃ᶠ t : ℝ in atTop, ∃ d : (p : S) → PhasePair G p → ℝ,
    (∀ p : S, Integrable (d p) (legMeasure G p)) ∧
    ∑ p : S, ∫ z, d p z ∂legMeasure G p ≤ 2*cost ∧
    ∀ p : S, ∀ᵐ z ∂legMeasure G p, (b p).Pass R M z (t • (A p).shape z) (d p z)

def Sponsored (A : b.Panels) (cost : ℝ) :=
  ∃ d : (p : S) → PhasePair G p → ℝ,
    (∀ p : S, Integrable (d p) (legMeasure G p)) ∧
    ∑ p : S, ∫ z, d p z ∂legMeasure G p ≤ 2*cost ∧
    ∀ p : S, ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Paid ((b p).Y z) 0 ((A p).shape z) (d p z)

def Optimized (cost : ℝ) :=
  ∀ A, b.Sponsored R M A cost

def strain := ∑ p : S, ∫ z, (b p).strain R M C z ∂legMeasure G p

def variance (A : b.Panels) := ∑ p : S, ∫ z, (b p).variance R M C (A p) z ∂legMeasure G p

/-- Integrated bound, including existence and moments of displacement laws.
Both strain and variance use the doubled conventions. -/
structure Bound (A : b.Panels) (cost : ℝ) : Prop where
  measured (p : S) : (b p).Measured R M C
  energy : b.strain R M C + b.variance R M C A ≤ 2*surplus M C + 2*cost

end Trial

/-- Integrated energy law (trajectory variant). -/
structure Fair : Prop where
  sponsored {S} {b : Trial F S} (h : b.Level R M) {A cost} :
    b.Receipted R M A cost → b.Sponsored R M A cost
  bound {S} {b : Trial F S} (h : b.Level R M) {A cost} (s : b.Sponsored R M A cost)
    {n} {C : FlagChain F.Generic n} (hc : RegularFlag C) :
      b.Bound R M C A cost
