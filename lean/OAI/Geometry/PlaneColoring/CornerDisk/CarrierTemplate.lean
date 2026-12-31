module

public import OAI.Geometry.PlaneColoring.CornerDisk.CarrierTree

/-!
# Abstract corner disk

Extend a cyclic covering of the rim inwards, with a tree resolving the
south-north diagonal and two exact junctions.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric
open scoped unitInterval

namespace OAI.Geometry.PlaneColoring.CornerDisk
open Slot

/-- Rim data: possibly larger angular hulls containing the four sectors. -/
structure Template where
  fan : Fan
  hull : Slot → Set ℂ
  unit {i z} : z ∈ hull i → ‖z‖ = 1
  sector (i) : fan.rays i ⊆ hull i
  compact (i) : IsCompact (hull i)
  connected (i) : IsConnected (hull i)
  vert : Disjoint (hull south) (hull north)
  horiz : Disjoint (hull east) (hull west)

namespace Template

variable (D : Template) {v x : ℂ} {r : ℝ} {i : Slot}

def rim (v : ℂ) (r : ℝ) (i : Slot) :=
  along v (2*r) '' D.hull i

/-- Slot's region on whole disk. -/
def zone (v : ℂ) (r : ℝ) (i : Slot) : Set ℂ :=
  panel v r i ∩ closedBall v r ∪ D.fan.band v r i ∪ D.rim v r i

lemma through_rim (v r) {z} (hz : z ∈ D.hull i) :
    along v (2*r) z ∈ D.zone v r i :=
  Or.inr (mem_image_of_mem _ hz)

lemma closed (v r i) : IsClosed (D.zone v r i) := by
  have h : Continuous (along v (2*r)) := by unfold along; fun_prop
  exact (((panel_closed v r i).inter isClosed_closedBall).union
    (D.fan.band_topology v r i).1).union ((D.compact i).image h).isClosed

lemma connected_south (v) (hr : 0 < r) : IsConnected (D.zone v r south) := by
  have h : Continuous (along v (2*r)) := by unfold along; fun_prop
  have rimCon : IsConnected (D.rim v r south) :=
    (D.connected south).image _ h.continuousOn
  refine IsConnected.union ?outer
    (IsConnected.union ?inner (panel_connected v hr) (D.fan.band_topology v r south).2) rimCon
  case inner =>
    obtain ⟨z,hz⟩ := Fan.model.rays_nonempty south
    have hz1 := Fan.model.norm_of_ray hz
    exact ⟨along v r z, ⟨panel_along v hr hz,
      mem_closedBall.mpr (dist_along v hr.le hz1).le⟩,
      (D.fan.band_inner v hr hz1).mpr hz⟩
  case outer =>
    obtain ⟨z,hz⟩ := D.fan.rays_nonempty south
    have hz1 := D.fan.norm_of_ray hz
    exact ⟨along v (2*r) z, Or.inr ((D.fan.band_outer v hr hz1).mpr hz),
      mem_image_of_mem _ (D.sector _ hz)⟩

lemma rim_dist (hr : 0 < r) (hx : x ∈ D.rim v r i) : dist x v = 2*r := by
  obtain ⟨_,hz,rfl⟩ := hx
  exact dist_along v (by positivity) (D.unit hz)

lemma inside (hr : 0 < r) (hx : x ∈ D.zone v r i) : dist x v ≤ 2*r := by
  rcases hx with (⟨_,h⟩|h)|h
  · exact (mem_closedBall.mp h).trans (by linarith)
  · exact (D.fan.band_dist hr h).2
  · exact (D.rim_dist hr h).le

lemma cover (hr : 0 < r) (hx : dist x v ≤ 2*r) : ∃ i, x ∈ D.zone v r i := by
  rcases le_total (dist x v) r with hd|hd
  · obtain ⟨i,hi⟩ := panel_cover v x r
    exact ⟨i,Or.inl (Or.inl ⟨hi,hd⟩)⟩
  obtain ⟨s,hs⟩ : dist x v ∈ range (Fan.radius r) :=
    Fan.radius_range hr ▸ And.intro hd hx
  obtain ⟨_,hz,rfl⟩ := exists_along (Fan.radius_pos hr s) hs.symm
  obtain ⟨i,hi⟩ := (D.fan.anim s).cover hz
  exact ⟨i,Or.inl (Or.inr ((D.fan.band_slice v hr s hz).mpr hi))⟩

lemma inner (hr : 0 < r) (hx : dist x v ≤ r) :
    x ∈ D.zone v r i ↔ x ∈ panel v r i := by
  refine ⟨?_, fun h => Or.inl (Or.inl ⟨h,hx⟩)⟩
  rintro ((⟨h,_⟩|h)|h)
  · exact h
  · obtain ⟨_,hz,rfl⟩ := exists_along hr (hx.antisymm (D.fan.band_dist hr h).1)
    exact panel_along _ hr ((D.fan.band_inner v hr hz).mp h)
  · linarith [D.rim_dist hr h]

lemma outer (v) (hr : 0 < r) {z} (hz : ‖z‖ = 1) :
    along v (2*r) z ∈ D.zone v r i ↔ z ∈ D.hull i := by
  refine ⟨?_, D.through_rim v r⟩
  have hd : 0 < 2*r := by positivity
  rintro ((⟨_,h⟩|h)|⟨w,hw,e⟩)
  · linarith [mem_closedBall.mp h, dist_along v hd.le hz]
  · exact D.sector _ ((D.fan.band_outer v hr hz).mp h)
  · exact along_inj v hd e ▸ hw

lemma between (hr : 0 < r) (hl : r < dist x v) (hu : dist x v < 2*r)
    (hx : x ∈ D.zone v r i) : x ∈ D.fan.band v r i := by
  rcases hx with (⟨_,h⟩|h)|h
  · exact (hl.not_ge h).elim
  · exact h
  · exact (hu.ne (D.rim_dist hr h)).elim

lemma overlap (hr : 0 < r) {j}
    (hf : ∀ F : Fan, Disjoint (F.rays i) (F.rays j))
    (hh : Disjoint (D.hull i) (D.hull j))
    (hi : x ∈ D.zone v r i) (hj : x ∈ D.zone v r j) :
    dist x v ≤ r := by
  by_contra! hl
  rcases (D.inside hr hi).eq_or_lt with hu|hu
  · obtain ⟨_,hz,rfl⟩ := exists_along (by positivity) hu
    exact disjoint_left.mp hh ((D.outer v hr hz).mp hi) ((D.outer v hr hz).mp hj)
  · obtain ⟨s,_,hz,rfl⟩ := D.between hr hl hu hi
    exact disjoint_left.mp (hf _) hz
      ((D.fan.band_slice v hr s ((D.fan.anim s).norm_of_ray hz)).mp (D.between hr hl hu hj))

lemma separated (v) (hr : 0 < r) : Disjoint (D.zone v r east) (D.zone v r west) := by
  rw [disjoint_left]
  intro x he hw
  have h := D.overlap hr Fan.horiz D.horiz he hw
  exact disjoint_left.mp (panel_disjoint v hr) ((D.inner hr h).mp he) ((D.inner hr h).mp hw)

lemma junction (hr : 0 < r) (hi : i.Side) :
    (x ∈ D.zone v r south ∧ x ∈ D.zone v r north ∧ x ∈ D.zone v r i) ↔
    x = node v r i := by
  by_cases hx : dist x v ≤ r
  · simp only [D.inner hr hx]
    exact panel_node hr hi
  constructor
  · rintro ⟨hs,hn,_⟩
    exact (hx (D.overlap hr Fan.vert D.vert hs hn)).elim
  · rintro rfl
    exact (hx (node_dist v i hr).le).elim

lemma cross (v) (hr : 0 < r) (hi : i.Side) :
    Cross (fun x j => x ∈ D.zone v r j) (node v r i) south north i := by
  refine (panel_cross v hr hi).map id ?_
  filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr (node_dist v i hr))]
    with y hy j
  simp [D.inner hr (mem_ball.mp hy).le]

end Template
end OAI.Geometry.PlaneColoring.CornerDisk
