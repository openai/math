module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Weft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated
public import OAI.NumberTheory.Langlands.Meter.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API

/-! Word calibration output.

A score meter lives on the invariant-cut lattice `Pool`, so provides cells
at all widths. `Price` tables assign to tickets a linear functional on widths.
Every shot (common column-direction, any phase, any list of row probes)
will be rated at that sample-wise price. By polarity the prices across the
two directions are related. At singleton probes, rank bounds.

`m` is raw mass, unnormalized; in applications a probability measure.
No Borel assumption on labels except measurable space.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var
open scoped Ac

abbrev Price (M : ModeAlg) (w : Tree) :=
  Ticket M w → Width w.channel →ₗ[ℚ] ℝ

variable {M : ModeAlg} {w : Tree}

def Price.mid (f : Price M w) (b : Grip M w) : Width w.channel →ₗ[ℚ] ℝ :=
  (2 : ℝ)⁻¹ • (f b.z - f b.x - f b.y)

/-- Common price properties. -/
structure Balanced (f : Price M w) : Prop where
  legal (W) : Currency.Legal (fun t => f t W)
  across (t : Ticket M w) (n : w.channel → ℤ) :
    t.Transverse n → f t (Width.sq fun i => n i) = 0
  pos (b : Grip M w) (r s : ℝ) (x) :
    0 ≤ f (b.shot r s) (Width.sq x)

/-- Additional score property for final labels. -/
structure Qualified (f : Price M w) : Prop extends Balanced f where
  gram (p v) :
    let b : Grip M w := ⟨p,[v]⟩
    ∃ G : Matrix w.pos w.pos ℂ,
      RankUpper.Scores (f b.x) (f b.y) (f.mid b) G ∧ (G.rank : ℝ) ≤ 2 * M.a

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    (F : Cloth S A) [F.Still]

/-- Candidate calibration data. -/
structure Reel (Ω : Type) [MeasurableSpace Ω] where
  m : Meter F.Pool Ω
  score : Ω → Price M w

namespace Reel

variable {F} {Ω : Type} [MeasurableSpace Ω] (r : Reel F Ω)

/-- Rated on event intervals, at all shots. -/
structure Valid : Prop where
  qualified (ω) : Qualified (r.score ω)
  shot (b : Grip M w) (u v : ℝ) (W) :
    Rated r.m.measure (fun E => r.m.cell E W)
      (F.val (b.shot u v) W) (fun ω => r.score ω (b.shot u v) W)

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
