module

public import OAI.Geometry.PlaneColoring.CarrierSampling

import OAI.Geometry.PlaneColoring.Tiles.Capture
import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Mark
import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Orientation

/-!
# Grid sampling of a carrier

A radial homeomorphism places a triangulated grid in the carrier so that each face
lies within a neighborhood with a valid stamp. Near a wheel corner the map acts by
dilation, letting us recover its incidences exactly.

Tiles are monochromatic components of grid vertices. We trace bands along the grid
sides between tricolor triangles. Pairing the resulting directed edges recovers the
oriented stars at wheels. Marks on the grid localize the supports of the cut
cochains used for separation.

`Tiles.Capture` samples the geometry. `Tiles.Snapshot.Mark` and
`Tiles.Snapshot.Orientation` describe its combinatorics.
-/

noncomputable section
namespace OAI.Geometry.PlaneColoring

namespace Tiles.Snapshot

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

def atlas : Atlas where
  δ := δ
  h := S.h
  Tile := S.Tile
  label := S.label
  tile := S.tile
  Sys := S.Sys
  sys := S.sys
  triple := S.triple
  back := S.back
  Near := S.Near
  Center := S.Center
  δ_pos := S.posδ
  δ_small := S.smallδ
  h_radial := S.radial
  mesh := S.mesh
  tile_surj := S.tile_surj
  tile_conn := S.tile_conn
  tile_eq := S.tile_eq
  near_refl := S.near_refl
  near_symm := S.near_symm
  near_label := S.near_label
  near_dist := S.near_dist
  back_back := S.back_back
  src_back := S.src_back
  sys_surj := S.sys_surj
  triple_spec := S.mem_colors
  sys_back := S.sys_back
  sys_dist := S.sys_dist
  center_active := S.center_active
  center_near := S.center_near
  center_link := S.center_link
  center_single := S.center_single
  compare := S.compare
  compare_left := S.compare_left
  Mark := S.Mark
  mark := S.mark
  pal := Mark.pal
  mark_card := Mark.card
  mark_symm := S.mark_symm
  mark_triangle := S.mark_triangle
  mark_label := S.mark_label
  mark_dist := S.mark_dist

def radials {c} (w : S.Wheel c) : Radials S.atlas c where
  star := w.star
  hub := S.hub w.center
  tip := w.tip
  center := S.center_hub _
  label_hub := (S.carries_hub w.center).color.symm
  label_tip := w.label_tip
  link := w.link
  tip_eq := w.tip_eq
  oppose := w.oppose
  oriented := w.oriented
  third := w.third
  shield := w.shield
  cover hp := by
    obtain ⟨_,h,hd⟩ := S.center_locate w.center hp
    exact ⟨_, (S.hub_iff _ h).mpr rfl, hd⟩

theorem profile_tile {j k i r s t I} (e : S.region j i = S.region k r) (h : P.AA s t I) :
    S.B.b (S.wit j i) s = S.B.b (S.wit k r) s :=
  S.tile_profile (S.carries_wit ..) (by rw [e]; exact S.carries_wit ..) h

def sampling : Sampling C S.atlas where
  locate := S.locate
  light := S.light
  fan _ hc := S.radials (S.wheel hc).some
  centers _ h := by
    obtain ⟨_,ht,hc⟩ := h
    exact ⟨_,hc,((S.hub_iff hc ht).mpr rfl).symm⟩
  comp := S.B
  site j := S.site j.1
  rep := S.wit
  rep_mem := S.wit_mem
  rep_color := S.wit_color
  site_close j := S.site_near j.1
  site_dist := S.site_dist
  Cluster := _
  cluster := S.cluster
  cluster_sys := S.cluster_sys
  cluster_dist := S.cluster_dist
  profile_cluster := S.profile_cluster
  profile_tile := S.profile_tile
  profile_active := S.profile_active
  band_compare := S.band_compare
  mismatch := S.mismatch

end Tiles.Snapshot

/-- Sample any carrier at an admissible scale. -/
public theorem Carrier.sample {P : Post} (C : Carrier P) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/100000) (hc : C.Close δ) :
    ∃ A : Atlas, A.δ = δ ∧ Nonempty (Sampling C A) := by
  obtain ⟨S⟩ := Tiles.capture C hδ hδ' hc
  exact ⟨S.atlas, rfl, ⟨S.sampling⟩⟩

end OAI.Geometry.PlaneColoring
