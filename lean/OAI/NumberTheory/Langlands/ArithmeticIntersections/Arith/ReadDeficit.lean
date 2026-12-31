module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossAt
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.RectReader

/-!
# Reading specialization deficits over passive grids

Arithmetic combination via `Bundle.reader`. `ReadDeficit` is the
integration rule for addition deficit at one width. `CanRead` grants
it over any clear grid and neutral bundles of strictly positive rank.

See also RectReads (reading calculus including rank integration),
PrismRead (proof via prism models).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open MeasureTheory

variable {R : Arith} [R.Coherent]
  {Ω : Type} [MeasurableSpace Ω] [Preorder Ω]

/-- Grid on clear cuts. Typically used with neutral bundles. -/
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearGrid (Y : R.Bundle) (G : Grid Ω Y.Cut) : Prop :=
  ∀ s, UpperEvent s → Y.Clear (G.cut s)

/-- Generic arithmetic rectangle reader (active left / passive right). -/
abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.reader (X Y : R.Bundle) (G : Grid Ω Y.Cut) :
    RectReader Ω X.Cut (X.tensor Y).Cut :=
  (Sb.pair X.gen Y.gen).reader G

variable {v : R.Place} (s : Specialization v) (len : R.C → ℝ)
  (X Y : R.Bundle) (G : Grid Ω Y.Cut)

/-- Tuple readings integrate deficit at each width. -/
def ReadDeficit : Prop :=
  ∀ (d : PosReal) {ι : Type} [Fintype ι] {f : Ω → ι → X.Cut}
    {y : ι → (X.tensor Y).Cut},
    (∀ i, (X.reader Y G).Reads (fun ω => f ω i) (y i)) →
      Integrable (fun ω => s.deficitAt len d X (f ω)) G.law ∧
      s.deficitAt len d (X.tensor Y) y =
        ∫ ω, s.deficitAt len d X (f ω) ∂G.law

/-- Can read over passive grids. -/
def CanRead : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [Preorder Ω]
    {X Y : R.Bundle} {G : Grid Ω Y.Cut},
    X.Neutral → Y.Neutral → 0 < X.rank → 0 < Y.rank →
    Y.ClearGrid G → s.ReadDeficit len X Y G

namespace ReadDeficit

variable {s len X Y G} (h : s.ReadDeficit len X Y G)
    {ι : Type} [Fintype ι] {f : Ω → ι → X.Cut} {y : ι → (X.tensor Y).Cut}
    (hr : ∀ i, (X.reader Y G).Reads (fun ω => f ω i) (y i))
    {w : PosReal} (hc : ∀ᵐ ω ∂G.law, s.Captured len w X (f ω))

include h hr hc

lemma captured : s.Captured len w (X.tensor Y) y := by
  intro d
  rw [(h d hr).2, (h w hr).2]
  exact integral_mono_ae (h d hr).1 (h w hr).1 (hc.mono fun _ hw => hw d)

lemma integrable : Integrable (fun ω => s.lossAt len X (f ω)) G.law :=
  (h w hr).1.congr (hc.mono fun _ hw => hw.loss.symm)

lemma loss : s.lossAt len (X.tensor Y) y = ∫ ω, s.lossAt len X (f ω) ∂G.law := by
  rw [(h.captured hr hc).loss, (h w hr).2]
  exact integral_congr_ae (hc.mono fun _ hw => hw.loss.symm)

end ReadDeficit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
