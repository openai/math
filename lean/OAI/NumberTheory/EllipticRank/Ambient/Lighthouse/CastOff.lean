module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.TicketHall
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beacon
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Daymark
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Till
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Ration
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Swell

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]

abbrev flotilla : Buoyant z.base where
  master := z.fleet
  hot := z.raft
  hotPair := z.raft₂
  legal_master := z.legal_fleet
  legal_hot := z.legal_raft
  legal_hotPair := z.legal_raft₂
  germ := z.deep

variable [Spectrum.WAPI]

lemma fair [z.Starry] (g : Provisions z.p)
    {t : Printing z.sheets} (col : z.Colored t) :
    Fair (z.boat t z.flotilla) where
  toSectionPage := col.toSectionPage
  toColdPage := col.toColdPage
  toPlusPage := col.toPlusPage
  sharp_eq := rfl
  space := rfl
  unit_pos := z.unit_pos
  dim_strip hx := Eq.trans (congrArg Zone.dim (z.axis_strip hx)) (z.dims (z.strip_fits hx))
  under hx _ := by
    exact Eq.trans_le (congrArg (z.base.red₂ _) (z.axis_strip hx))
      (z.aboard_fleet _ (z.strip_fits hx))
  hot_le := z.raft_le
  hotPair_le := z.raft₂_le
  dim_hot := z.raft_dim g
  dim_hotPair := z.raft₂_dim g
  hot_sea := z.raft_sea
  hot_earth := z.raft_earth g
  color_iff hp _ low m := z.deep_raft g hp m low
  pair_color_iff hp _ low m n := z.deep_raft₂ g hp m n low
  color_add hp m n := (z.sonar_add hp m n).filter_mono (z.deep_sonar ..)
  hot_roll hp k _ low m := z.raft_roll hp k low m
  clears {p x j} hp hx hj l := by
    change z.base.red₂ p (z.sheets.v x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥
    rw [z.axis_strip hx]; exact z.clears hp (z.strip_fits hx) hj l
  color_track hp ok m _ := (z.sonar_track hp m ok).filter_mono (z.deep_sonar ..)
  color_prune hp l m f := by
    obtain ⟨j,u,h⟩ := z.sonar_prune hp l m f
    exact ⟨j,u,h.filter_mono (z.deep_sonar ..)⟩
  monochrome hp hs hx := z.monochrome col hp g hs hx
  duplex hp hs hx hy ha m _ _ n pay := z.duplex col hp hs hx hy ha m n pay

theorem launch : z.Launch :=
  fun g _ _ col => ⟨_,z.fair g col⟩

end Run

end OAI.NumberTheory.EllipticRank.Casting
