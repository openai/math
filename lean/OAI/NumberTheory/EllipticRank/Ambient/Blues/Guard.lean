module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.ReturnTickets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

variable [PrismAPI] [Spectrum.WAPI] [z.toPlayhouse.OffBook]

section
variable [z.Starry] (sale : z.NilSale) (p : Printing z.sheets)
include sale

lemma club_sale : (z.club p).Sale := by
  intro c f hc hf
  have e : ((z.club p).X c.s).hull ⊥ = ⊥ := by
    apply Obj.Sub.zone_injective
    simp [HX.Obj.hull]
  rw [Plates.costCart,Plates.bill,e]
  change z.base.height (z.targetCart p c f).zone ≤ _
  rw [z.cart_zone p sale hc hf]
  exact z.cartzone_price sale hc hf

lemma colored_jazz (sec : SectionPage (z.plates p)) :
    z.Colored (z.jazz p) where
  toSectionPage := z.kept_sections p sec
  toColdPage := z.club_cold p sec
  toPlusPage := z.club_plus p sec
  sale := z.club_sale sale p
  ev_card hs hx := z.cast_zone (z.lamp hs) hx.strip z.handy_one
  br_card hs a := z.cast_zone (z.lamp_live hs) hs.mu.strip (z.cheap_handy z.v a)
  cart hc hf := z.cart_zone p sale hc hf
  guard_MM hs hx hy a := z.mm_guard (z.lamp_live hs) hx.strip hy.strip (z.cheap_handy z.v a) p

end

theorem blues : z.Guard := by
  rintro ⟨stars,_,p,sec⟩ sale
  exact ⟨z.jazz p,z.colored_jazz sale p sec⟩
