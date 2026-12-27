module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSCore
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Hole configurations -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric

/-- A parametrized closed unit disk. -/
@[ext] structure Hole (X : Type) [TopologicalSpace X] [Surface X] where
  map : Chart X
  domain : closedBall 0 1 ⊆ map.source

variable {X : Type} [TopologicalSpace X] [Surface X]

def Hole.disk (u : Hole X) : Set X := u.map '' closedBall 0 1
def Hole.inside (u : Hole X) : Set X := u.map '' ball 0 1
def Hole.edge (u : Hole X) : Set X := u.map '' sphere 0 1
def Hole.center (u : Hole X) : X := u.map 0
def Hole.ring (u : Hole X) (t θ : ℝ) : X := u.map (circleMap 0 (Real.exp t) θ)

/-- Pairwise disjoint closed disks, typically used with finite nonempty `ι`. -/
@[ext] structure Config (X : Type) [TopologicalSpace X] [Surface X] (ι : Type) where
  hole : ι → Hole X
  disjoint : Pairwise fun i j ↦ Disjoint (hole i).disk (hole j).disk

variable {ι : Type}

/-- Closed exterior -/
def Config.outside (H : Config X ι) : Set X := (⋃ i, (H.hole i).inside)ᶜ
/-- Open exterior -/
def Config.free (H : Config X ι) : Set X := (⋃ i, (H.hole i).disk)ᶜ

structure Config.Room (H : Config X ι) (r : ℝ) : Prop where
  domain : ∀ i, closedBall 0 r ⊆ (H.hole i).map.source
  disjoint : Pairwise fun i j ↦ Disjoint
    ((H.hole i).map '' closedBall 0 r)
    ((H.hole j).map '' closedBall 0 r)

namespace Hole
variable (u : Hole X) {z : ℂ}

lemma inside_subset : u.inside ⊆ u.disk := image_mono ball_subset_closedBall
lemma edge_subset : u.edge ⊆ u.disk := image_mono sphere_subset_closedBall
lemma disk_target : u.disk ⊆ u.map.target := image_subset_iff.mpr fun _ hz ↦
  u.map.map_source (u.domain hz)
lemma compact_disk : IsCompact u.disk :=
  (isCompact_closedBall ..).image_of_continuousOn (u.map.continuousOn.mono u.domain)
lemma compact_edge : IsCompact u.edge :=
  (isCompact_sphere ..).image_of_continuousOn (u.map.continuousOn.mono
    (sphere_subset_closedBall.trans u.domain))
lemma open_inside : IsOpen u.inside :=
  u.map.isOpen_image isOpen_ball (ball_subset_closedBall.trans u.domain)

@[simp] lemma center_inside : u.center ∈ u.inside := ⟨0, by simp, rfl⟩
@[simp] lemma center_disk : u.center ∈ u.disk := u.inside_subset u.center_inside

@[simp] lemma mem_disk (hz : z ∈ u.map.source) : u.map z ∈ u.disk ↔ z ∈ closedBall 0 1 :=
  u.map.injOn.mem_image_iff u.domain hz

@[simp] lemma mem_inside (hz : z ∈ u.map.source) : u.map z ∈ u.inside ↔ z ∈ ball 0 1 :=
  u.map.injOn.mem_image_iff (ball_subset_closedBall.trans u.domain) hz
@[simp] lemma mem_edge (hz : z ∈ u.map.source) : u.map z ∈ u.edge ↔ z ∈ sphere 0 1 :=
  u.map.injOn.mem_image_iff (sphere_subset_closedBall.trans u.domain) hz

lemma mem_edge_iff {x : X} : x ∈ u.edge ↔ x ∈ u.disk ∧ x ∉ u.inside := by
  by_cases hx : x ∈ u.map.target
  · rw [← u.map.right_inv hx]
    rw [u.mem_edge (u.map.map_target hx), u.mem_disk (u.map.map_target hx),
      u.mem_inside (u.map.map_target hx)]
    simp [le_antisymm_iff]
  · exact iff_of_false (fun h ↦ hx (u.disk_target (u.edge_subset h)))
      fun h ↦ hx (u.disk_target h.1)

lemma ring_zero (θ : ℝ) : u.ring 0 θ ∈ u.edge :=
  ⟨_, by simp, rfl⟩

lemma disk_closure [T2Space X] : closure u.inside = u.disk := by
  refine subset_antisymm (closure_minimal u.inside_subset u.compact_disk.isClosed) ?_
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closure_iff_frequently]
  have hz' : ∃ᶠ w in 𝓝 z, w ∈ ball 0 1 := by rwa [← mem_closure_iff_frequently, closure_ball _ one_ne_zero]
  rw [← u.map.map_nhds_eq (u.domain hz), frequently_map]
  exact hz'.mono fun _ ↦ mem_image_of_mem _


lemma eventually_grow {s : Set X} (hs : IsOpen s) (h : u.disk ⊆ s) :
    ∀ᶠ r in 𝓝 (1 : ℝ), closedBall 0 r ⊆ u.map.source ∧ u.map '' closedBall 0 r ⊆ s := by
  have hopen : IsOpen (u.map.source ∩ u.map ⁻¹' s) :=
    (u.map.continuousOn.isOpen_inter_preimage u.map.open_source hs)
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hopen
    (subset_inter u.domain (image_subset_iff.mp h))
  rw [cthickening_closedBall hδ.le (by norm_num)] at hs
  filter_upwards [ge_mem_nhds (show 1 < δ+1 by linarith)] with r hr
  exact ⟨fun _ hz ↦ (hs (closedBall_subset_closedBall hr hz)).1,
    image_subset_iff.mpr fun _ hz ↦ (hs (closedBall_subset_closedBall hr hz)).2⟩

end Hole

namespace Config
variable (H : Config X ι) {x : X}

lemma mem_outside : x ∈ H.outside ↔ ∀ i, x ∉ (H.hole i).inside := by simp [outside]
lemma mem_free : x ∈ H.free ↔ ∀ i, x ∉ (H.hole i).disk := by simp [free]

lemma closed_outside : IsClosed H.outside := (isOpen_iUnion fun i ↦ (H.hole i).open_inside).isClosed_compl
lemma compact_outside [CompactSpace X] : IsCompact H.outside := H.closed_outside.isCompact

lemma open_free [T2Space X] [Finite ι] : IsOpen H.free :=
  (isClosed_iUnion_of_finite fun i ↦ (H.hole i).compact_disk.isClosed).isOpen_compl

lemma free_subset : H.free ⊆ H.outside :=
  compl_subset_compl.mpr <| iUnion_mono fun i ↦ (H.hole i).inside_subset

lemma interior_outside [T2Space X] [Finite ι] : interior H.outside = H.free := by
  rw [outside, interior_compl, closure_iUnion_of_finite]
  simp_rw [Hole.disk_closure]; rfl

lemma outside_ne_univ [Nonempty ι] : H.outside ≠ univ := by
  intro he
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (H.mem_outside.mp (he ▸ mem_univ _) i) (H.hole i).center_inside

lemma edge_subset (i : ι) : (H.hole i).edge ⊆ H.outside := by
  intro x hx
  obtain ⟨hd,hn⟩ := (H.hole i).mem_edge_iff.mp hx
  rw [H.mem_outside]
  intro j hj
  by_cases h : i=j
  · subst j; exact hn hj
  · exact disjoint_left.mp (H.disjoint h) hd ((H.hole j).inside_subset hj)

lemma outside_cases (hx : x ∈ H.outside) : x ∈ H.free ∨ ∃ i, x ∈ (H.hole i).edge := by
  rw [H.mem_free]
  refine or_iff_not_imp_left.mpr ?_
  push Not
  rintro ⟨i,hi⟩
  exact ⟨i, (H.hole i).mem_edge_iff.mpr ⟨hi,H.mem_outside.mp hx i⟩⟩

lemma frontier_outside [T2Space X] [Finite ι] :
    frontier H.outside = ⋃ i, (H.hole i).edge := by
  rw [frontier, H.closed_outside.closure_eq, H.interior_outside]
  refine subset_antisymm (fun x hx ↦ mem_iUnion.mpr <| (H.outside_cases hx.1).resolve_left hx.2) ?_
  refine iUnion_subset fun i x hx ↦ ⟨H.edge_subset i hx, fun h ↦ ?_⟩
  exact H.mem_free.mp h i ((H.hole i).edge_subset hx)

lemma room_one : H.Room 1 := ⟨fun i ↦ (H.hole i).domain,H.disjoint⟩

lemma Room.mono {H : Config X ι} {r r' : ℝ} (h : H.Room r) (hr : r' ≤ r) : H.Room r' :=
  ⟨fun i ↦ (closedBall_subset_closedBall hr).trans (h.domain i),
    fun _ _ hij ↦ (h.disjoint hij).mono (image_mono <| closedBall_subset_closedBall hr)
      (image_mono <| closedBall_subset_closedBall hr)⟩


lemma eventually_room [Finite ι] [T2Space X] : ∀ᶠ r in 𝓝 (1 : ℝ), H.Room r := by
  have hd : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i j, i ≠ j → Disjoint
      ((H.hole i).map '' closedBall 0 r) ((H.hole j).map '' closedBall 0 r) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦ ?_
    obtain ⟨U,V,hU,hV,hi,hj,h⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
      (H.hole i).compact_disk (H.hole j).compact_disk (H.hole j).compact_disk.isClosed
      (H.disjoint hij)
    filter_upwards [(H.hole i).eventually_grow hU hi, (H.hole j).eventually_grow hV hj]
      with r hi hj using h.mono hi.2 hj.2
  filter_upwards [hd,eventually_all.mpr fun i ↦ (H.hole i).eventually_grow isOpen_univ (subset_univ _)]
    with r h hs using ⟨fun i ↦ (hs i).1, fun _ _ ↦ h _ _⟩

lemma exists_room [Finite ι] [T2Space X] : ∃ r > 1, H.Room r :=
  ((eventually_mem_nhdsWithin.and (H.eventually_room.filter_mono nhdsWithin_le_nhds)) :
    ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioi 1 ∧ H.Room r).exists

lemma exists_room_exp [Finite ι] [T2Space X] : ∃ t > 0, H.Room (Real.exp t) := by
  obtain ⟨r,hr,h⟩ := H.exists_room
  exact ⟨Real.log r, Real.log_pos hr, by rwa [Real.exp_log (by linarith)]⟩

namespace Room
variable {H} {r : ℝ} (h : H.Room r) {z : ℂ}

include h
lemma ne_other (hr : 1 ≤ r) (hz : ‖z‖ ≤ r) {i j : ι} (hij : i ≠ j) :
    (H.hole i).map z ∉ (H.hole j).disk :=
  fun hf ↦ disjoint_left.mp (h.disjoint hij)
    (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz))
    (image_mono (closedBall_subset_closedBall hr) hf)

lemma outside (hz : ‖z‖ ≤ r) (hz' : 1 ≤ ‖z‖) (i : ι) :
    (H.hole i).map z ∈ H.outside := by
  rw [H.mem_outside]
  intro j hj
  by_cases hij : i=j
  · subst j
    rw [(H.hole i).mem_inside (h.domain i (mem_closedBall_zero_iff.mpr hz))] at hj
    exact hz'.not_gt (mem_ball_zero_iff.mp hj)
  · exact h.ne_other (hz'.trans hz) hz hij ((H.hole j).inside_subset hj)

lemma free (hz : ‖z‖ ≤ r) (hz' : 1 < ‖z‖) (i : ι) :
    (H.hole i).map z ∈ H.free := by
  rw [H.mem_free]
  intro j hj
  by_cases hij : i=j
  · subst j
    rw [(H.hole i).mem_disk (h.domain i (mem_closedBall_zero_iff.mpr hz))] at hj
    exact hz'.not_ge (mem_closedBall_zero_iff.mp hj)
  · exact h.ne_other (hz'.le.trans hz) hz hij hj

lemma ring_mem {t : ℝ} (ht : Real.exp t ≤ r) (ht' : 0 ≤ t) (i : ι) (θ : ℝ) :
    (H.hole i).ring t θ ∈ H.outside := by
  exact h.outside (by simpa using ht) (by simpa using ht') i

lemma ring_free {t : ℝ} (ht : Real.exp t ≤ r) (ht' : 0 < t) (i : ι) (θ : ℝ) :
    (H.hole i).ring t θ ∈ H.free := by
  exact h.free (by simpa using ht) (by simpa using ht') i

lemma continuous_ring {t : ℝ} (ht : Real.exp t ≤ r) (i : ι) :
    Continuous ((H.hole i).ring t) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hz : circleMap 0 (Real.exp t) θ ∈ closedBall 0 r := by simpa using ht
  exact ((H.hole i).map.continuousAt (h.domain i hz)).comp (by unfold circleMap; fun_prop)

end Room

def reindex {κ : Type} (f : κ ↪ ι) : Config X κ :=
  ⟨H.hole ∘ f, fun _ _ hij ↦ H.disjoint (f.injective.ne hij)⟩

@[simp] lemma reindex_hole {κ : Type} (f : κ ↪ ι) : (H.reindex f).hole = H.hole ∘ f := rfl

end Config

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
