module

public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension.Push

/-!
# Calibration conditions on ordinary gauges

We require the core laws and a mass bound. Furthermore, each axis
gauge must come by restriction from a gauge in the corner. Horizontal
relative changes and the two axes thereby have the expected charges.
Vertical relative changes are postponed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Gauge

structure Fits {Ω : Type} [MeasurableSpace Ω] (sym : F.Aut → Prop)
    (i : Bool) (μ : Measure Ω) (atDiv : B.D → Ω → ℝ) (g : Ω → Gauge F) : Prop where
  reads (z) : (g z).Reads
  val (d) : ∀ᵐ z ∂μ, (g z).val d = atDiv d z
  invariant (z) {σ} (hσ : sym σ) (M) :
    (g z).ht (σ.model M) = (g z).ht M
  dominates (z) {M N} (h : M ≤ N) (he : M.charges i = N.charges i) :
    (g z).ht M = (g z).ht N
  unit : ∃ (u : ℕ → B.D) (k : Ω → ℕ), Measurable k ∧
    ∀ᵐ z ∂μ, (g z).unit = u (k z)
  integrable (M) : Integrable (fun z => (g z).ht M) μ
  cost {M N} (h : M ≤ N) :
    ∫ z, (g z).ht N - (g z).ht M ∂μ ≤ N.charges i - M.charges i

abbrev RelFits (sym : F.Aut → Prop) :=
  Fits sym false (TimeGroup.kappa G) (fun d => B.age d)

abbrev AxisFits (sym : F.Aut → Prop) (i) (p) :=
  Fits sym i (phaseMeasure G p) (fun d => B.depth p (B.side i d))

/-- Radar calibration data. -/
structure Calibrated (c : Corners F) (sym : F.Aut → Prop)
    (rel : TimeGroup G → Gauge F)
    (axis : Bool → (p : Nat.Primes) → Phase G p → Gauge F) : Prop where
  relFit : RelFits sym rel
  axisFit (i) {p} (hp : p ∈ B.good) : AxisFits sym i p (axis i p)
  corner (i) (p : B.good) :
    ∃ g : Phase G p.val → Gauge (c.atPrime p).world,
      AxisFits (fun _ => True) i p.val g ∧
      ∀ z M, (axis i p.val z).ht M = (g z).ht ((c.atPrime p).inc.push M)

end Gauge

abbrev Radar.Calibrated (R : Radar F) (c : Corners F) :=
  Gauge.Calibrated c R.symm R.rel R.axis

end OAI.NumberTheory.Langlands.BlochKato
