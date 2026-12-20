module
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.TicketHall

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]

lemma stitch_colored {p : Printing z.sheets} (s : z.Colored p) (h : Printing z.sheets) :
    z.Colored ((z.plates p).stitch h) where
  toSectionPage := letI := s.toSectionPage; (z.plates p).hoist_sections h
  toColdPage := letI := s.toColdPage; (z.plates p).hoist_cold h
  toPlusPage := letI := s.toPlusPage; (z.plates p).hoist_plus h
  sale := s.sale
  ev_card := s.ev_card
  br_card := s.br_card
  cart := s.cart
  guard_MM := s.guard_MM

/-- All parts for one run. -/
structure Engagement where
  starry : z.Starry
  scope : ScopeLaw (t := z.sheets) z.motor
  canopy : Canopy scope.action StageSize.rolls
  printing : Printing z.sheets
  colored : z.Colored printing
  pages : Pages (z.plates printing)
  gauge : Gauges (z.plates printing)
  air : ∃ a : Air (z.plates printing), AirPage a

/-- Use Hall in order: span, guard, launch, regatta.
Stitch color data through the final pages. -/
lemma engage [Spectrum.WAPI] (hall : Hall) (supplies : Provisions z.p)
    (refund : z.NilSale) : Nonempty z.Engagement := by
  have spans := hall.span z
  obtain ⟨a,can⟩ := spans.2.1
  obtain ⟨p,color⟩ := hall.guard z spans refund
  obtain ⟨k,fair⟩ := hall.launch z supplies spans.1 p color
  obtain ⟨h,pages,cost,air⟩ := hall.regatta (z.boat p k) fair
  exact ⟨⟨spans.1, a, can, (z.plates p).stitch h, z.stitch_colored color h, pages, cost, air⟩⟩

end Run
end OAI.NumberTheory.EllipticRank.Casting
