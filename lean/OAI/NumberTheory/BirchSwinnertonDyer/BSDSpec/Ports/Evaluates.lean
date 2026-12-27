module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Curvature and length on a disk (entire-series variant)

For an arbitrary paired complex of entire series, suppose Sector:
nuclearity-type polynomial bounds on costs, decay in a sector.
Assemble the potential from determinants of the pivots. Its Laplacian
measure is described on every closed disk (even points) by an Euler
characteristic on germs there.

The bounds here are a variant: e.g. decay of sixth order on
a narrower sector; and the hypothesis of entire series for all
blocks includes a tameness assumption (see Canvas). These are
particularly suitable for the applications to depth sequences and BSD.

Definitions:

* For germ realizations see Germs; Spray here means a system of them.
* For Priceable, logDet, Normalized, Subharmonic, Copolar see Price.
* For the paired format of complexes, and their Readings (= actual
  complexes), see Pair.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open MeasureTheory

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Disk

structure Spray (B : Board L ℂ) where
  C : Canvas B
  W (i : Index) : Lens L i
  germ (i : Index) : Water C (W i)

/-! ### Scalar measures and disk lengths -/

/-- Presentation for a locally finite signed measure (not necessarily
reduced). -/
structure Mass where
  pos : Measure ℂ
  neg : Measure ℂ
  finite (K : Set ℂ) (h : IsCompact K) : pos K < ∞ ∧ neg K < ∞

def Mass.val (μ : Mass) (K : Set ℂ) : ℝ :=
  μ.pos.real K - μ.neg.real K

def Mass.integral (μ : Mass) (φ : ℂ → ℝ) : ℝ :=
  (∫ z, φ z ∂μ.pos) - ∫ z, φ z ∂μ.neg

open InnerProductSpace Laplacian in
/-- Distributional Laplacian of f equals 2π μ. -/
structure Curvature (f : ℂ → ℝ) (μ : Mass) : Prop where
  locallyIntegrable : LocallyIntegrable f
  test (φ : ℂ → ℝ) (smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
      (supp : HasCompactSupport φ) :
    (∫ z, f z * Δ φ z) = 2 * Real.pi * μ.integral φ

variable {i : Index}

/-- Cohomology length by degree, using the entropy on the lens site. -/
def lengths (W : Lens L i) (K : CochainComplex W.Q.Δ ℤ) (j : ℤ) : ℝ≥0∞ :=
  W.len (K.homology j)

/-- Euler characteristic in terms of cohomology lengths is well defined
(absolutely summable lengths) and equals c. -/
def Euler (W : Lens L i) (K : CochainComplex W.Q.Δ ℤ) (c : ℝ) : Prop :=
  (∑' j, lengths W K j) < ∞ ∧
  c = ∑' j, (-1)^j * (lengths W K j).toReal

/-- Pair gives this Euler characteristic under a realization. -/
def Reads (W : Lens L i) {C : Type 1} [LargeCategory C] [Preadditive C]
    (Q : BPair C) (H : C ⥤ W.Q.Δ) [H.Additive] (c : ℝ) : Prop :=
  Nonempty (Q.Reading H) ∧
    ∀ K : Q.Reading H, Euler W K.chain c

/-! ### Family of pivot operators -/

/-- Family of pivot operators -/
structure Rows (B : Board L ℂ) where
  X : ℤ → B.C
  pivot (j : ℤ) (z : ℂ) : X j ⟶ X j

namespace Rows

variable (F : Rows B)

def u (j : ℤ) (z : ℂ) : EReal :=
  B.logDet (F.pivot j z)

/-- Potential. Values only intended on absolute convergence locus
(i.e. `absSum` finite); we assert its complement polar. -/
def Φ (z : ℂ) : ℝ :=
  ∑' j, (-1)^(j+1) * (F.u j z).toReal

def absSum (z : ℂ) : ℝ≥0∞ :=
  ∑' j, (F.u j z).abs

/-- Scalar regularity conclusions. -/
structure Stable : Prop where
  priceable (j z) : B.Priceable (F.pivot j z)
  subharmonic (j) : Subharmonic (F.u j)
  summability : Copolar fun z => F.absSum z < ∞
  normalized : Normalized (fun z => (F.absSum z).toReal)

/-- Joint cost of pivot perturbations at log-radius -t. -/
def jointCost (z : ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑' j, B.cost (F.pivot j z - 𝟙 _) (-t)

/-- Polynomial growth. -/
def Growth : Prop :=
  ∃ n : ℕ, ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
    F.jointCost z t ≤ ENNReal.ofReal ((2 + (‖z‖ + t))^n)

/-- Decay in sector (variant used here). -/
def Thin : Prop :=
  ∃ x : ℂ, ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.im| ≤ z.re → ∀ t : ℝ, 0 ≤ t →
    F.jointCost (x+z) t ≤ ENNReal.ofReal (K * Real.exp (t/4) / (1 + ‖z‖)^6)

end Rows

/-! ### Disk result -/

variable {C : Canvas B}

/-- Series-complex pivots, evaluated. The sum converges by
`Canvas.shift_sum` at coefficient zero. -/
def rows (Q : BPair C.C) : Rows B where
  X j := C.base (Q.R j)
  pivot j z := ∑' n : ℕ, z^n • C.coeff (Q.p j) n

/-- Bounds on pivots (additional to the weight estimates in Canvas). -/
structure Sector (Q : BPair C.C) : Prop where
  coeff (j : ℤ) : ∃ n : ℕ, ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
    B.cost (C.coeff (Q.p j - 𝟙 _) k) (-t) ≤ ENNReal.ofReal ((2 + (k+t))^n)
  growth : (rows Q).Growth
  thin : (rows Q).Thin

def Evaluates (S : Spray B) : Prop :=
  ∀ Q : BPair S.C.C, Sector Q →
    (rows Q).Stable ∧
    ∃ μ, Curvature (rows Q).Φ μ ∧
      ∀ i d, Reads (S.W i) Q ((S.germ i).O d) (μ.val d.set)

end Disk

def P3Disk (B : Board L ℂ) : Prop :=
  ∃ S : Disk.Spray B, Disk.Evaluates S

def AnalyticDisks : Prop :=
  ∀ S : TestSite, ∃ (P : Plaza) (L : Alphabet P) (B : Board L ℂ),
    L.S = S ∧ P3Disk B

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
