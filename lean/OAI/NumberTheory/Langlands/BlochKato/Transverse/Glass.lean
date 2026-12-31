module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fair

/-!
# Displacement laws across phases; slab reading

Paper 9 sw:B:energy, displacement variances and means. We prove that they are
the ones given by projected-slab readings. This explains how closely we
follow even the slab quantities in the MS, though not using the same framework.

`Shadow.through` is the raw loss used for two readings:
* At fixed suffix K and depth a≤L, the gap measured from an inherited
  image to the intrinsic anchor at depth a in a slab from depth -K through L
  (-K ≤ a). This gap doesn't use L (additions of that denominator,
  contained in target anchor, have no effect).
* At depth a=L ≥ 0 (for K ≥ 0), the length of the projected image
  in that slab. The anchor itself at depth 0, measured similarly,
  has normalized slab length tending to L·mass. We use their difference for
  a signed length reading.

Here the inherited object is:
1. impose the tilt on M and take inverse image at upper pole K in
   the larger prefix,
2. map to step,
3. consider modulo the lower pole.
All are lattice operations. For the sandwich-bounded tilts emphasized in the
MS and applications, with Y containing the triangle at t+L, this is literally
the inverse and image on finite slabs: testing Y needs no deeper denominator.

`Reflects` means that in the slab limit (we have actual limits in slab depth t):
* the gap readings exhaust the call payoff on removing the upper pole cutoff K;
* the signed length readings, removing first the lower then the upper pole
  cutoff, are exactly the steps of our energy law.
Everything holds also upon integrating on any phase patch.

Thus calls do reflect pole displacements on these slabs, without needing a
lattice-completion formalism here. We don't define abstract compact
subobjects; our comparison is via measurable quantities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

variable {p : Nat.Primes}

namespace Shadow
variable (o : Shadow F) (s : ℝ) (Y : ℝ → F)
  (C : FlagChain F.Generic n) (i : Fin n)

/-- Clip the upper prefix to pole bound K before projecting. -/
def view (K t : ℝ) :=
  Y t ⊓ F.triangle o.p s (t-K) (o.M.tip (C.hi i)) ⊔ F.rep (C.lo i)

def through (K a t : ℝ) :=
  o.g (o.view s Y C i K t) (F.triangle o.p s (t+a) (o.space C i))

def shine (K a) := buoy o.g o.p (o.space C i) (o.view s Y C i K) s a

def signed (K a) := o.shine s Y C i K a - C.mass i * a

def surplusAt (K) := limUnder atTop (o.signed s Y C i K)

structure Reflects : Prop where
  pole (K t) : o.view s Y C i K t ≤ F.triangle o.p s (t-K) (o.space C i)
  finite (K a t) : o.through s Y C i K a t ≠ ⊤
  slab (K a) : Trail s (o.through s Y C i K a) 0 (o.shine s Y C i K a)
  call_limit (a) : Tendsto (fun K => o.shine s Y C i K a) atTop (𝓝 (o.call s Y C i a))
  lower (K) : Tendsto (o.signed s Y C i K) atTop (𝓝 (o.surplusAt s Y C i K))
  exhaust : Tendsto (o.surplusAt s Y C i) atTop (𝓝 (o.step s Y C i))

/-- Criterion that uniquely defines a displacement measure. -/
structure Reports (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  integrable : Integrable (fun d => d) μ
  call (a) : o.call s Y C i a = ∫ d, max 0 (d+a) ∂μ

def displacement := Classical.epsilon (o.Reports s Y C i)

end Shadow

/-- Convergence on arbitrary measurable patches (indeed, arbitrary restrictions).
We include integrability. -/
structure Patchwise {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : ℝ → X → ℝ) (g : X → ℝ) : Prop where
  integrable : Integrable g μ
  stages : ∀ᶠ t in atTop, Integrable (f t) μ
  limit (A : Set X) : Tendsto (fun t => ∫ z in A, f t z ∂μ) atTop (𝓝 (∫ z in A, g z ∂μ))

variable (R : Radar F) (M : F.Model) (C : FlagChain F.Generic n)
namespace Basin
variable (b : Basin F p) (s : b.m.Index) (i : Fin n)

local notation "o" => shadow R M p
local notation "leg" => legMeasure G p

abbrev mean (z) := (o z).step s.val (b.Y z s) C i
abbrev scatter (z) := (o z).variance s.val (b.Y z s) C i
abbrev payoff (a z) := (o z).call s.val (b.Y z s) C i a
abbrev law (z) := (o z).displacement s.val (b.Y z s) C i

structure Moments : Prop where
  characterize : ∀ᵐ z ∂leg, ∀ μ, (o z).Reports s.val (b.Y z s) C i μ ↔ μ = b.law R M C s i z
  step : MemLp (b.mean R M C s i) 2 leg
  scatter : Integrable (b.scatter R M C s i) leg
  payoff (a) : Integrable (b.payoff R M C s i a) leg
  squared : Integrable (fun z => ∫ d, d^2 ∂(b.law R M C s i z)) leg
  tail (a) : AEMeasurable (fun z => b.law R M C s i z (Set.Ioi a)) leg

abbrev raw (K a t z) := s.val/t * ((o z).through s.val (b.Y z s) C i K a t).toReal
abbrev shine (K a z) := (o z).shine s.val (b.Y z s) C i K a
abbrev signed (K a z) := (o z).signed s.val (b.Y z s) C i K a
abbrev net (K z) := (o z).surplusAt s.val (b.Y z s) C i K

/-- The displacement laws and signed lengths are recovered from slabs. -/
structure Mirrors : Prop where
  pointwise : ∀ᵐ z ∂leg, (o z).Reflects s.val (b.Y z s) C i
  slab (K a) : Patchwise leg (b.raw R M C s i K a) (b.shine R M C s i K a)
  call_limit (a) : Patchwise leg (fun K => b.shine R M C s i K a) (b.payoff R M C s i a)
  lower (K) : Patchwise leg (b.signed R M C s i K) (b.net R M C s i K)
  exhaust : Patchwise leg (b.net R M C s i) (b.mean R M C s i)

end Basin

def MomentFacts :=
  ∀ p ∈ B.good, ∀ (b : Basin F p), b.Level R M →
    ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → b.Measured R M C →
      ∀ s i, b.Moments R M C s i

def MirrorFacts :=
  ∀ p ∈ B.good, ∀ (b : Basin F p), b.Level R M →
    (∀ {n} (C : FlagChain F.Generic n), RegularFlag C → b.Measured R M C) →
    ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → ∀ s i, b.Mirrors R M C s i
