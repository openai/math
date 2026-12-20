module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LastSeat
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.SectionSeal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

variable [PrismAPI] [z.toPlayhouse.OffBook]

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma widthClamp (x : ℝˢ) :
    0 ≤ min z.bar (max 0 x) ∧ min z.bar (max 0 x) ≤ z.cfg.bar := by
  change 0 ≤ min z.cfg.bar (max 0 x) ∧ min z.cfg.bar (max 0 x) ≤ z.cfg.bar
  trop

/-- Install full strip package using axis results. -/
lemma hem_bound : Hem.Bound z.sheets where
  unit_nonneg := z.unit_pos.le
  bound x := by
    change (z.axis _).dim ≤ z.base.unit * z.G.res z.cfg.bar
    rw [z.axis_dim (z.strip_fits (z.widthClamp x))]
    exact mul_le_mul_of_nonneg_left (by
      change z.cfg.G.res (min z.cfg.bar (max 0 x)) ≤ z.cfg.G.res z.cfg.bar
      rtrop) z.unit_pos.le
  dim h := by rw [z.axis_strip h]; exact z.axis_dim (z.strip_fits h)
  height x := z.free_axis (z.strip_fits (z.widthClamp x))
  track hx hy ok c := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_track (z.strip_fits hx) (z.strip_fits hy) ok c
  split hx hy p e := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_pair (z.strip_fits hx) (z.strip_fits hy) p e

/-- Supplies the Gallery sections contract. -/
theorem span : z.Span := by
  let := z.hem_bound
  exact ⟨z.star_on,⟨z.scope_sheet,z.seat_covers⟩,Hem.stub _, Hem.page z.sheets⟩
