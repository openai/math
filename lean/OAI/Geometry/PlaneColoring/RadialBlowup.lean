module

public import OAI.Topology.DisjointGluing
public import OAI.Geometry.PlaneColoring.BeamFilter

/-!
# Radial blow-up

Each of a closed discrete set of points is replaced by a disk, in
small disjoint circular patches. Single-valued inverse away from the
points; approaches to the rim correspond to beams.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric NormedSpace
open OAI.Topology
namespace OAI.Geometry.PlaneColoring

local notation "N" => NormedSpace.normalize

/-- Disks of radius twice `r` at each point of `V`. -/
structure Radial (V : Set ℂ) (ε : ℝ) where
  pos : 0 < ε
  r : ℂ → ℝ
  r_pos ⦃v⦄ : v ∈ V → 0 < r v
  small ⦃v⦄ : v ∈ V → 4*r v < ε
  sep ⦃v w⦄ : v ∈ V → w ∈ V → v ≠ w → 8*r v ≤ dist w v
  sparse ⦃K⦄ : IsCompact K → (V ∩ K).Finite

namespace Radial
variable {V : Set ℂ} {ε : ℝ}

lemma closed_sparse (h : ∀ ⦃K⦄, IsCompact K → (V ∩ K).Finite) : IsClosed V := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  obtain ⟨K,hK,hxK⟩ := exists_compact_mem_nhds x
  exact (isClosed_iff_frequently.mp (h hK).isClosed x
    (hx.and_eventually (eventually_mem_set.mpr hxK))).1

lemma exists_radial (hε : 0 < ε) (h : ∀ ⦃K⦄, IsCompact K → (V ∩ K).Finite) :
    Nonempty (Radial V ε) := by
  have sep (v) : ∃ r, 0 < r ∧ 4*r < ε ∧ ∀ w ∈ V, v ≠ w → 8*r ≤ dist w v := by
    have hc : IsClosed (V \ {v}) :=
      closed_sparse (fun _ hK => (h hK).subset (inter_subset_inter_left _ sdiff_subset))
    obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl v
      (show v ∈ (V \ {v})ᶜ from fun hn => hn.2 rfl)
    refine ⟨min ε d / 8, by positivity, by linarith [min_le_left ε d], ?_⟩
    intro w hw hne
    by_contra! hn
    exact hball (mem_ball.mpr (by linarith [min_le_right ε d])) ⟨hw,hne.symm⟩
  choose r hr hs hd using sep
  exact ⟨⟨hε,r,fun v _ => hr v, fun v _ => hs v, fun v w _ => hd v w, h⟩⟩

variable (R : Radial V ε) {v w x y : ℂ}

def disk (v : ℂ) := closedBall v (2*R.r v)
def zone (v : ℂ) := ball v (4*R.r v)

lemma disk_zone (hv : v ∈ V) : R.disk v ⊆ R.zone v :=
  closedBall_subset_ball (by linarith [R.r_pos hv])

lemma disk_center (hv : v ∈ V) : v ∈ R.disk v :=
  mem_closedBall_self (by linarith [R.r_pos hv])

lemma zone_center (hv : v ∈ V) : v ∈ R.zone v :=
  R.disk_zone hv (R.disk_center hv)

lemma zone_unique (hv : v ∈ V) (hw : w ∈ V) (hx : x ∈ R.zone v) (hx' : x ∈ R.zone w) :
    v = w := by
  by_contra h
  linarith [R.sep hv hw h, R.sep hw hv (Ne.symm h), mem_ball.mp hx, mem_ball.mp hx',
    dist_triangle v x w, dist_comm v x, dist_comm v w]

lemma locallyFinite_zone : LocallyFinite (fun v : V => R.zone v) := by
  intro x
  refine ⟨_,ball_mem_nhds x zero_lt_one, ?_⟩
  refine ((R.sparse (isCompact_closedBall x (ε+1))).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro v ⟨y,hy,hy'⟩
  refine ⟨v.prop,(dist_triangle _ y x).trans (add_le_add ?_ (mem_ball.mp hy').le)⟩
  rw [dist_comm]
  exact ((mem_ball.mp hy).trans (R.small v.prop)).le

def length (v x : ℂ) :=
  min (dist x v) (max 0 (2*dist x v - 4*R.r v))

def move (v x : ℂ) :=
  v + R.length v x • N (x - v)

lemma length_nonneg (v x) : 0 ≤ R.length v x :=
  le_min dist_nonneg (le_max_left ..)

lemma length_le (v x) : R.length v x ≤ dist x v :=
  min_le_left ..

lemma length_disk (hx : x ∈ R.disk v) : R.length v x = 0 := by
  rw [length,max_eq_left (by linarith [mem_closedBall.mp hx]),min_eq_right dist_nonneg]

lemma move_disk (hx : x ∈ R.disk v) : R.move v x = v := by
  rw [move,R.length_disk hx,zero_smul,add_zero]

lemma length_annulus (hx : x ∈ R.zone v) (hn : x ∉ R.disk v) :
    R.length v x = 2*dist x v - 4*R.r v ∧ 0 < R.length v x := by
  have hp : 0 < 2*dist x v - 4*R.r v := by
    change ¬dist x v ≤ 2*R.r v at hn
    linarith
  rw [length,max_eq_right hp.le,min_eq_right (by linarith [mem_ball.mp hx])]
  exact ⟨rfl,hp⟩

lemma move_outside (hx : x ∉ R.zone v) : R.move v x = x := by
  have h : R.length v x = dist x v := by
    change ¬dist x v < 4*R.r v at hx
    exact min_eq_left (le_max_of_le_right (by linarith))
  rw [move,h,dist_eq_norm,norm_smul_normalize,add_sub_cancel]

lemma move_dist (hv : v ∈ V) (x) : dist (R.move v x) v = R.length v x := by
  rcases eq_or_ne x v with rfl|hne
  · rw [R.move_disk (R.disk_center hv),R.length_disk (R.disk_center hv),dist_self]
  · rw [move,dist_eq_norm,add_sub_cancel_left,norm_smul,
      norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne),mul_one]
    exact Real.norm_of_nonneg (R.length_nonneg ..)

lemma inside (hv : v ∈ V) (hx : x ∈ R.zone v) : R.move v x ∈ R.zone v :=
  mem_ball.mpr (((R.move_dist hv x).le.trans (R.length_le _ _)).trans_lt (mem_ball.mp hx))

lemma direction (hx : x ∈ R.zone v) (hn : x ∉ R.disk v) :
    N (R.move v x - v) = N (x - v) := by
  rw [move,add_sub_cancel_left,normalize_smul_of_pos (R.length_annulus hx hn).2]
  exact normalize_normalize _

lemma move_inj (hv : v ∈ V) (hx : x ∈ R.zone v) (hy : y ∈ R.zone v)
    (e : R.move v x = R.move v y) (hne : R.move v x ≠ v) : x = y := by
  have hx' : x ∉ R.disk v := fun h => hne (R.move_disk h)
  have hy' : y ∉ R.disk v := fun h => hne (e.trans (R.move_disk h))
  have hlen : R.length v x = R.length v y := by
    rw [← R.move_dist hv x,e,R.move_dist hv]
  rw [(R.length_annulus hx hx').1,(R.length_annulus hy hy').1,dist_eq_norm,dist_eq_norm] at hlen
  have hd : ‖x-v‖ = ‖y-v‖ := by linarith
  apply sub_left_inj.mp (show x-v = y-v from ?_)
  calc
    x-v = ‖x-v‖ • N (x-v) := (norm_smul_normalize _).symm
    _ = y-v := by rw [hd,← R.direction hx hx',e,R.direction hy hy',norm_smul_normalize]

lemma move_onto (hv : v ∈ V) (hy : y ∈ R.zone v) :
    ∃ x ∈ R.zone v, R.move v x = y := by
  rcases eq_or_ne y v with rfl|hne
  · exact ⟨_,R.zone_center hv,R.move_disk (R.disk_center hv)⟩
  let d := dist y v / 2 + 2*R.r v
  have hd : 0 < d := by unfold d; linarith [R.r_pos hv, dist_pos.mpr hne]
  let x := v + d • N (y-v)
  have ex : x-v = d • N (y-v) := add_sub_cancel_left ..
  have he : dist x v = d := by
    rw [dist_eq_norm,ex,norm_smul,
      norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne),mul_one,Real.norm_of_nonneg hd.le]
  have hx : x ∈ R.zone v := mem_ball.mpr (by
    rw [he]; unfold d; linarith [mem_ball.mp hy])
  have hx' : x ∉ R.disk v := by
    intro h
    have := mem_closedBall.mp h
    rw [he] at this
    unfold d at this
    linarith [dist_pos.mpr hne]
  have hl : R.length v x = dist y v := by
    rw [(R.length_annulus hx hx').1,he]
    unfold d; ring
  refine ⟨x,hx,?_⟩
  rw [move,hl,ex,normalize_smul_of_pos hd,normalize_normalize,dist_eq_norm,
    norm_smul_normalize,add_sub_cancel]

lemma dir_continuous (hne : x ≠ v) : ContinuousAt (fun y => N (y-v)) x := by
  have : ‖x-v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  unfold NormedSpace.normalize
  fun_prop

lemma move_continuous (hv : v ∈ V) : Continuous (R.move v) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x v with rfl|hne
  · refine (continuousAt_const (y := x)).congr ?_
    have : ∀ᶠ y in 𝓝 x, y ∈ R.disk x := closedBall_mem_nhds x
      (by linarith [R.r_pos hv])
    exact this.mono fun _ hy => (R.move_disk hy).symm
  · have : Continuous (R.length v) := by unfold length; fun_prop
    exact continuousAt_const.add (this.continuousAt.smul (dir_continuous hne))

lemma move_bound (hv : v ∈ V) (x) : dist x (R.move v x) ≤ dist x v := by
  rcases eq_or_ne x v with rfl|hne
  · rw [R.move_disk (R.disk_center hv)]
  · rw [move,dist_eq_norm,← sub_sub]
    calc
      ‖x-v - R.length v x • N (x-v)‖ = ‖(dist x v - R.length v x) • N (x-v)‖ := by
        rw [sub_smul, dist_eq_norm,norm_smul_normalize]
      _ = dist x v - R.length v x := by
        rw [norm_smul, norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne), mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr (R.length_le _ _))]
      _ ≤ _ := sub_le_self _ (R.length_nonneg _ _)

def maps : ZoneMaps V ℂ where
  zone v := R.zone v
  move v := R.move v
  open_zone _ := isOpen_ball
  unique := fun v w _ hx hx' => Subtype.ext (R.zone_unique v.prop w.prop hx hx')
  locallyFinite := R.locallyFinite_zone
  outside := fun _ _ => R.move_outside
  continuous_move v := R.move_continuous v.prop

def proj : ℂ → ℂ := R.maps.glue

lemma continuous : Continuous R.proj := R.maps.continuous

lemma zone_proj (hv : v ∈ V) : R.proj x ∈ R.zone v ↔ x ∈ R.zone v :=
  R.maps.mem_iff (i := ⟨v,hv⟩) (fun v _ => R.inside v.prop)

lemma proj_in (hv : v ∈ V) (hx : x ∈ R.zone v) : R.proj x = R.move v x :=
  R.maps.onZone (i := ⟨v,hv⟩) hx

lemma proj_off (hx : ¬∃ v ∈ V, x ∈ R.zone v) : R.proj x = x :=
  R.maps.off (fun v hi => hx ⟨_,v.prop,hi⟩)

lemma close (x) : dist x (R.proj x) < ε := by
  by_cases h : ∃ v ∈ V, x ∈ R.zone v
  · obtain ⟨v,hv,hx⟩ := h
    rw [R.proj_in hv hx]
    exact (R.move_bound hv x).trans_lt ((mem_ball.mp hx).trans (R.small hv))
  · rw [R.proj_off h,dist_self]
    exact R.pos

lemma onto : Function.Surjective R.proj := by
  intro y
  by_cases h : ∃ v ∈ V, y ∈ R.zone v
  · obtain ⟨v,hv,hy⟩ := h
    obtain ⟨x,hx,e⟩ := R.move_onto hv hy
    exact ⟨x,(R.proj_in hv hx).trans e⟩
  · exact ⟨_,R.proj_off h⟩

lemma unique (e : R.proj x = R.proj y) (hx : R.proj x ∉ V) : x = y := by
  have z (v) (hv : v ∈ V) : x ∈ R.zone v ↔ y ∈ R.zone v := by
    rw [← R.zone_proj hv,e,R.zone_proj hv]
  by_cases h : ∃ v ∈ V, x ∈ R.zone v
  · obtain ⟨v,hv,hxv⟩ := h
    have hyv := (z _ hv).mp hxv
    apply R.move_inj hv hxv hyv
    · rwa [← R.proj_in hv hxv, ← R.proj_in hv hyv]
    · rw [← R.proj_in hv hxv]
      exact fun eq => hx (eq ▸ hv)
  · rwa [R.proj_off h, R.proj_off (by rintro ⟨_,hv,hy⟩; exact h ⟨_,hv,(z _ hv).mpr hy⟩)] at e

lemma disk_iff (hv : v ∈ V) : x ∈ R.disk v ↔ R.proj x = v := by
  constructor
  · intro hx
    rw [R.proj_in hv (R.disk_zone hv hx),R.move_disk hx]
  · intro e
    have hx := (R.zone_proj hv).mp (show R.proj x ∈ R.zone v by rw [e]; exact R.zone_center hv)
    by_contra hn
    have := (R.length_annulus hx hn).2
    rw [← R.move_dist hv x, ← R.proj_in hv hx,e,dist_self] at this
    exact lt_irrefl _ this

lemma rim {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℂ}
    (hv : v ∈ V) (hx : x ∈ R.disk v) (hf : Tendsto f l (𝓝 x))
    (hn : ∀ᶠ i in l, R.proj (f i) ≠ v) :
    ∃ t, x = v + (2*R.r v) • ray t ∧ Tendsto (fun i => R.proj (f i)) l (beam v t) := by
  have hdisk : ∀ᶠ i in l, f i ∉ R.disk v :=
    hn.mono fun _ hi => mt (R.disk_iff hv).mp hi
  have hr : dist x v = 2*R.r v :=
    (mem_closedBall.mp hx).antisymm
      (ge_of_tendsto (hf.dist tendsto_const_nhds) (hdisk.mono fun _ hi =>
        le_of_not_ge hi))
  have hne : x ≠ v := dist_pos.mp (by rw [hr]; linarith [R.r_pos hv])
  obtain ⟨t,ht⟩ := exists_ray_eq
    (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne))
  refine ⟨t,?_, tendsto_beam_iff.mpr ⟨?_,?_⟩⟩
  · rw [ht,← hr,dist_eq_norm,norm_smul_normalize,add_sub_cancel]
  · have := (R.continuous.tendsto x).comp hf
    rwa [(R.disk_iff hv).mp hx] at this
  · rw [ht]
    refine ((dir_continuous hne).tendsto.comp hf).congr' ?_
    have hz : ∀ᶠ i in l, f i ∈ R.zone v :=
      hf.eventually (isOpen_ball.eventually_mem (R.disk_zone hv hx))
    filter_upwards [hdisk,hz] with i hn hz
    rw [R.proj_in hv hz, R.direction hz hn]
    rfl

end Radial
end OAI.Geometry.PlaneColoring
