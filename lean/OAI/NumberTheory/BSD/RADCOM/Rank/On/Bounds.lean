module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Basic
import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Suprema and infima on complete intervals

Only nonempty sets. Convenience versions for `insert` of boundary
element to avoid this qualification.

Also plain operations (restriction, duality) on complete valuations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OrderDual Filter
open scoped Topology

variable {α : Type*} {ι : Sort*}

namespace HasBoundsOn

theorem ofCC [ConditionallyCompleteLattice α] (a b : α) : HasBoundsOn a b :=
  ⟨fun hn hs => isLUB_csSup hn ⟨_,fun _ hx => (hs hx).2⟩,
    fun hn hs => isGLB_csInf hn ⟨_,fun _ hx => (hs hx).1⟩⟩

variable [Lattice α] [SupSet α] [InfSet α]
  {a b x y : α} {s : Set α} {f : ι → α}
  (h : HasBoundsOn a b)
include h

theorem interval (hx : a ≤ x) (hy : y ≤ b) : HasBoundsOn x y :=
  ⟨fun hn hs => h.lub hn (hs.trans (Icc_subset_Icc hx hy)),
    fun hn hs => h.glb hn (hs.trans (Icc_subset_Icc hx hy))⟩

theorem dual : HasBoundsOn (toDual b) (toDual a) :=
  ⟨fun hn hs => h.glb hn (fun _ hx => dual_mem_Icc (hs hx)),
    fun hn hs => h.lub hn (fun _ hx => dual_mem_Icc (hs hx))⟩

theorem sSup_le (hn : s.Nonempty) (hs : s ⊆ Icc a b) (hle : ∀ z ∈ s, z ≤ x) : sSup s ≤ x :=
  (h.lub hn hs).2 hle

theorem le_sInf (hn : s.Nonempty) (hs : s ⊆ Icc a b) (hle : ∀ z ∈ s, x ≤ z) : x ≤ sInf s :=
  (h.glb hn hs).2 hle

theorem le_sSup (hs : s ⊆ Icc a b) (hx : x ∈ s) : x ≤ sSup s :=
  (h.lub ⟨_,hx⟩ hs).1 hx

theorem sInf_le (hs : s ⊆ Icc a b) (hx : x ∈ s) : sInf s ≤ x :=
  (h.glb ⟨_,hx⟩ hs).1 hx

theorem sSup_mem (hn : s.Nonempty) (hs : s ⊆ Icc a b) : sSup s ∈ Icc a b := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨(hs hx).1.trans (h.le_sSup hs hx), h.sSup_le ⟨_,hx⟩ hs fun _ hz => (hs hz).2⟩

theorem sInf_mem (hn : s.Nonempty) (hs : s ⊆ Icc a b) : sInf s ∈ Icc a b :=
  dual_mem_Icc (h.dual.sSup_mem hn fun _ hx => dual_mem_Icc (hs hx))

theorem le_iSup (hf : ∀ i, f i ∈ Icc a b) (i) : f i ≤ ⨆ j, f j :=
  h.le_sSup (range_subset_iff.mpr hf) (mem_range_self i)

theorem iInf_le (hf : ∀ i, f i ∈ Icc a b) (i) : ⨅ j, f j ≤ f i :=
  h.sInf_le (range_subset_iff.mpr hf) (mem_range_self i)

theorem iSup_le [Nonempty ι] (hf : ∀ i, f i ∈ Icc a b) (hle : ∀ i, f i ≤ x) :
    (⨆ i, f i) ≤ x :=
  h.sSup_le (range_nonempty _) (range_subset_iff.mpr hf) (forall_mem_range.mpr hle)

theorem le_iInf [Nonempty ι] (hf : ∀ i, f i ∈ Icc a b) (hle : ∀ i, x ≤ f i) :
    x ≤ ⨅ i, f i :=
  h.le_sInf (range_nonempty _) (range_subset_iff.mpr hf) (forall_mem_range.mpr hle)

theorem iSup_mem [Nonempty ι] (hf : ∀ i, f i ∈ Icc a b) : (⨆ i, f i) ∈ Icc a b :=
  h.sSup_mem (range_nonempty _) (range_subset_iff.mpr hf)

theorem iInf_mem [Nonempty ι] (hf : ∀ i, f i ∈ Icc a b) : (⨅ i, f i) ∈ Icc a b :=
  h.sInf_mem (range_nonempty _) (range_subset_iff.mpr hf)

variable (hx : x ∈ Icc a b) (hs : s ⊆ Icc a b)
include hx hs

theorem sSup_insert_mem : sSup (insert x s) ∈ Icc a b :=
  h.sSup_mem (insert_nonempty ..) (insert_subset hx hs)

theorem sInf_insert_mem : sInf (insert x s) ∈ Icc a b :=
  h.sInf_mem (insert_nonempty ..) (insert_subset hx hs)

theorem le_sSup_insert (hy : y ∈ s) : y ≤ sSup (insert x s) :=
  h.le_sSup (insert_subset hx hs) (mem_insert_of_mem x hy)

theorem sInf_insert_le (hy : y ∈ s) : sInf (insert x s) ≤ y :=
  h.sInf_le (insert_subset hx hs) (mem_insert_of_mem x hy)

theorem sSup_insert_le (hxy : x ≤ y) (hle : ∀ z ∈ s, z ≤ y) :
    sSup (insert x s) ≤ y :=
  h.sSup_le (insert_nonempty ..) (insert_subset hx hs)
    (forall_mem_insert.mpr ⟨hxy,hle⟩)

theorem le_sInf_insert (hyx : y ≤ x) (hle : ∀ z ∈ s, y ≤ z) :
    y ≤ sInf (insert x s) :=
  h.le_sInf (insert_nonempty ..) (insert_subset hx hs)
    (forall_mem_insert.mpr ⟨hyx,hle⟩)

end HasBoundsOn

namespace IsRankOn

open OAI.NumberTheory.HeckeWeil.AR

theorem of_metric [Lattice α] [SupSet α] [InfSet α] [MetricSpace α]
    {r : α → ℝ} {a b : α} (hr : IsStrictOn a b r) (hb : HasBoundsOn a b)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, rankDist r x y = dist x y)
    (hc : IsComplete (Icc a b)) : IsRankOn a b r where
  toIsStrictOn := hr
  toHasBoundsOn := hb
  complete {f} hf h := by
    have hcs : CauchySeq f := by
      refine Metric.cauchySeq_iff.mpr fun ε he => ?_
      obtain ⟨N,hN⟩ := h ε he
      exact ⟨N, fun m hm n hn => (hd _ (hf m) _ (hf n)) ▸ hN m hm n hn⟩
    obtain ⟨x,hx,hlim⟩ := hc _ hcs (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hf)))
    change Tendsto f atTop (𝓝 x) at hlim
    exact ⟨x,hx,(tendsto_iff_dist_tendsto_zero.mp hlim).congr (fun n => (hd _ (hf n) _ hx).symm)⟩

theorem ofLen [RankLat α] {a b : α} (hab : a ≤ b) : IsRankOn a b len :=
  of_metric (.ofLen hab) (.ofCC ..)
    (fun x _ y _ => ((dist_eq_d1 x y).trans (d1_eq_sub ..)).symm)
    isClosed_Icc.isComplete

theorem whole (α : Type*) [RankLat α] : IsRankOn (⊥ : α) ⊤ len :=
  ofLen bot_le

end IsRankOn

variable [Lattice α] {a b x y : α} {r : α → ℝ}

theorem IsStrictOn.le_of_tendsto (h : IsStrictOn a b r) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → α}
    (hf : Tendsto (fun i => rankDist r (f i) x) l (𝓝 0))
    (hg : Tendsto (fun i => rankDist r (g i) y) l (𝓝 0))
    (hle : ∀ᶠ i in l, f i ∈ Icc a b ∧ g i ∈ Icc a b ∧ f i ≤ g i) :
    x ≤ y := by
  apply h.le_of_gap hx hy
  rw [← add_zero (0:ℝ)]
  refine ge_of_tendsto (hf.add hg) (hle.mono ?_)
  rintro i ⟨hi,hj,he⟩
  exact (h.gap_triangle hx hi hy).trans (add_le_add
    ((h.gap_le_dist hx hi).trans (rankDist_comm ..).le)
    ((h.gap_mono hi hy hj hy he le_rfl).trans (h.gap_le_dist hj hy)))

namespace IsRankOn
variable [SupSet α] [InfSet α] (h : IsRankOn a b r)
include h

theorem interval (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : IsRankOn x y r where
  toIsStrictOn := h.toIsStrictOn.interval hx hxy hy
  toHasBoundsOn := h.toHasBoundsOn.interval hx hy
  complete {f} hf hc := by
    have hm n := Icc_subset_Icc hx hy (hf n)
    obtain ⟨z,hz,hlim⟩ := h.complete hm hc
    have hx' : x ∈ Icc a b := ⟨hx,hxy.trans hy⟩
    have hy' : y ∈ Icc a b := ⟨hx.trans hxy,hy⟩
    have const (t) : Tendsto (fun _ : ℕ => rankDist r t t) atTop (𝓝 0) := by
      rw [rankDist_self]; exact tendsto_const_nhds
    exact ⟨z,⟨h.le_of_tendsto hx' hz (const x) hlim
        (Eventually.of_forall fun n => ⟨hx',hm n,(hf n).1⟩),
      h.le_of_tendsto hz hy' hlim (const y)
        (Eventually.of_forall fun n => ⟨hm n,hy',(hf n).2⟩)⟩,hlim⟩

theorem below (hx : x ∈ Icc a b) : IsRankOn a x r :=
  h.interval le_rfl hx.1 hx.2

theorem above (hx : x ∈ Icc a b) : IsRankOn x b r :=
  h.interval hx.1 hx.2 le_rfl

theorem dual : IsRankOn (toDual b) (toDual a) (fun x => -r (ofDual x)) where
  toIsStrictOn := h.toIsStrictOn.dual
  toHasBoundsOn := h.toHasBoundsOn.dual
  complete {f} hf hc := by
    have hd (x y : αᵒᵈ) :
        rankDist (fun z => -r (ofDual z)) x y = rankDist r (ofDual x) (ofDual y) :=
      rankDist_dual ..
    simp only [hd] at hc ⊢
    obtain ⟨x,hx,hlim⟩ := h.complete (fun i => dual_mem_Icc (hf i)) hc
    exact ⟨toDual x,dual_mem_Icc hx,hlim⟩

end IsRankOn
end OAI.NumberTheory.BSD.RADCOM
