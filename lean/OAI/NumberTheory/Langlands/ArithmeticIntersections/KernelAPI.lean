module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Profile.Rectangle

/-!
# Kernel theorem interface

Assume `[KernelAPI]` and use `hg.sectionLaws`, `hg.pair hg'`, `hg.regular` for
`hg : k.Good s m`. Also `KernelAPI.jet` (uniform jet error).

Covers `transfer:kernel`, the width laws from `transfer:regular`,
`transfer:masked`, one-factor removal (`transfer:volume`),
`transfer:jets` except the jet degree formula, and the zero capacity
part of `transfer:slope`. For transport along strong extensions use
the general `SectionLaws.map_sections`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R}

/-- Excess over the baseline height. -/
def surcharge (k : KernelSource R G) (f : Profile G) (w : ℝ) : ℝ≥0∞ :=
  k.height w f - ENNReal.ofReal ((w - f.mass) * f.moment)

variable [Arith.Coherent R]

/-- Capacity surface in normalized units, extended by zero for negative source width. -/
def surface (k : KernelSource R G) (f : Profile G) (w v : ℝ) : ℝ :=
  if 0 ≤ w then (k.T w).degree.capacity (k.ker w f) v / k.mult else 0

/-- Regularity laws for the cost. -/
structure RegularLaws (k : KernelSource R G) : Prop where
  /-- `transfer:slope`. -/
  slope {f : Profile G} (hf : LowerSemicontinuous f) {w : ℝ} (hw : 0 ≤ w) :
    (k.T w).degree.capacity (k.ker w f) f.moment = 0
  height_lb {f : Profile G} (hf : LowerSemicontinuous f) (w : ℝ) :
    ENNReal.ofReal ((w - f.mass) * f.moment) ≤ k.height w f
  height_right (f : Profile G) (z : TimeGroup G) (w : ℝ) :
    k.height w (f.right z) = ENNReal.ofReal (scale z) * k.height w f
  height_left {f : Profile G} (hf : LowerSemicontinuous f) (z : TimeGroup G) (w : ℝ) :
    k.height w (f.left z) = ENNReal.ofReal (scale z) * k.height w f
  height_smul {f : Profile G} (hf : LowerSemicontinuous f) (c : ℝ≥0) (w : ℝ) :
    k.height (c * w) (c • f) = (c : ℝ≥0∞)^2 * k.height w f
  monotone_height {f : Profile G} (hf : LowerSemicontinuous f) :
    Monotone (k.height · f)
  monotone_surcharge {f : Profile G} (hf : LowerSemicontinuous f) :
    Monotone (k.surcharge f)
  concave_surcharge {f : Profile G} (hf : LowerSemicontinuous f) :
    ConcaveOn ℝ≥0 (Set.Ici f.mass) (k.surcharge f)
  finite {f : Profile G} (hf : LowerSemicontinuous f) {w : ℝ} (hw : f.mass < w)
      (h : k.height w f ≠ ⊤) (v : ℝ) :
    k.height v f ≠ ⊤

/-- Laws comparing two kernel sources. -/
structure PairLaws (k l : KernelSource R G) (s : Sample P G) : Prop where
  rectangles {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
      {f : Profile G} (hf : LowerSemicontinuous f) :
    k.diagonal l s w v f =
      ⨅ a, ⨅ b, ⨅ _ : f.Rect a b, (k.ker w a).boxPlus (l.ker v b)
  diagonal_dual {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
      {f : Profile G} (hf : LowerSemicontinuous f) :
    k.diagonal l s w v f = (tBraid _ _).hom.pull (l.diagonal k s v w f.dual)
  transpose {f : Profile G} (hf : LowerSemicontinuous f) (w v : ℝ) :
    k.surface f w v = l.surface f.dual v w
  height_eq {f : Profile G} (hf : LowerSemicontinuous f) (w : ℝ) :
    k.height w f = l.height w f
  /-- No lower semicontinuity needed. -/
  diagonal_le {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
      {f a b : Profile G} (h : f.Rect a b) :
    k.diagonal l s w v f ≤ (k.ker w a).boxPlus (l.ker v b)
  masked {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
      {f a b : Profile G} (h : f.Rect a b) (M N : Profile G) :
    k.diagonal l s w v f ⊓ (k.ker w M).tensor (l.ker v N)
      ≤ (k.ker w (M + a)).boxPlus (l.ker v (N + b))
  /-- One-factor removal. -/
  remove {w v : ℝ} (hv : 0 ≤ v) {A : R.Bundle} {X Y : A.Cut}
      (hX : s.Core A X) (hY : s.Core A Y) {M : Profile G} (hw : w - M.mass = v) :
    rk (k.prior s w A X M ⊓ (tRight _).sub Y) / k.mult =
    rk (l.sections s v A X ⊓ (tRight _).sub Y) / l.mult
  push_sections {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) {p : Mor (k.T w).gen (l.T v).gen}
      (hp : ∀ᶠ f in Profile.thin G, ∀ z, p.push (k.ker w (f.right z)) ≤ l.ker v (f.right z))
      {A : R.Bundle} {X : A.Cut} (hX : s.Core A X) :
    (A.gen ◁ₐ p).push (k.sections s w A X) ≤ l.sections s v A X
  pull_sections {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) {p : Mor (k.T w).gen (l.T v).gen}
      (hp : ∀ᶠ f in Profile.thin G, ∀ z, k.ker w (f.right z) = p.pull (l.ker v (f.right z)))
      {A : R.Bundle} {X : A.Cut} (hX : s.Core A X) :
    k.sections s w A X = (A.gen ◁ₐ p).pull (l.sections s v A X)

end KernelSource

class KernelAPI : Prop extends CoreAPI where
  laws {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) :
    k.SectionLaws s ∧ k.RegularLaws ∧ ∀ {l : KernelSource R G}, l.Good s m → k.PairLaws l s
  /-- Uniform jet error. -/
  jet {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} (m : ℝ)
      {A : R.Bundle} {X : A.Cut} (hX : s.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, ∀ {k : KernelSource R G}, k.Good s m → ∀ {w : ℝ}, 0 ≤ w →
      ∀ M z, gap (k.prior s w A X M) ((s.act A z X).boxPlus (k.ker w (M + f.right z)))
        ≤ k.mult * f.mass * ε

namespace KernelSource.Good

variable [KernelAPI]
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R}
variable {s : Sample P G} {m : ℝ} {k l : KernelSource R G}

theorem sectionLaws (hk : k.Good s m) : k.SectionLaws s :=
  (KernelAPI.laws hk).1

theorem regular (hk : k.Good s m) : k.RegularLaws :=
  (KernelAPI.laws hk).2.1

theorem pair (hk : k.Good s m) (hl : l.Good s m) : k.PairLaws l s :=
  (KernelAPI.laws hk).2.2 hl

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
