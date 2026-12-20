module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Packaging a complete interval as a rank lattice

The inclusion (`val`) and clipping (`h.clip`) are scale maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR

variable {α : Type*} [Lattice α] [SupSet α] [InfSet α] {a b : α} {r : α → ℝ}

@[ext] structure RankWindow (h : IsRankOn a b r) where
  val : α
  mem : val ∈ Icc a b

variable {h : IsRankOn a b r}

namespace RankWindow

section

local instance valLat : ValLat (RankWindow h) where
  toPartialOrder := PartialOrder.lift val (fun _ _ => RankWindow.ext)
  sup x y := ⟨x.val ⊔ y.val,sup_mem_Icc x.mem y.mem⟩
  inf x y := ⟨x.val ⊓ y.val,inf_mem_Icc x.mem y.mem⟩
  le_sup_left x y := @le_sup_left _ _ x.val y.val
  le_sup_right x y := @le_sup_right _ _ x.val y.val
  sup_le x y z := @sup_le _ _ x.val y.val z.val
  inf_le_left x y := @inf_le_left _ _ x.val y.val
  inf_le_right x y := @inf_le_right _ _ x.val y.val
  le_inf x y z := @le_inf _ _ x.val y.val z.val
  len x := r x.val - r a
  len_mono x y hxy := sub_le_sub (h.mono x.mem y.mem hxy) le_rfl
  len_val x y := by
    change (r (x.val ⊓ y.val) - r a) + (r (x.val ⊔ y.val) - r a) =
      (r x.val - r a) + (r y.val - r a)
    rw [sub_add_sub_comm, h.val x.mem y.mem, ← sub_add_sub_comm]

local instance bounded : BoundedOrder (RankWindow h) where
  bot := ⟨a,h.left⟩
  top := ⟨b,h.right⟩
  bot_le x := x.mem.1
  le_top x := x.mem.2

local instance metric : MetricSpace (RankWindow h) where
  dist x y := rankDist r x.val y.val
  dist_self _ := rankDist_self ..
  dist_comm _ _ := rankDist_comm ..
  dist_triangle x y z := h.dist_triangle x.mem y.mem z.mem
  eq_of_dist_eq_zero {x y} he := RankWindow.ext ((h.dist_eq_zero x.mem y.mem).mp he)

local instance complete : CompleteSpace (RankWindow h) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨x,hx,hlim⟩ := h.complete (fun i => (f i).mem) (Metric.cauchySeq_iff.mp hf)
  exact ⟨⟨x,hx⟩, tendsto_iff_dist_tendsto_zero.mpr hlim⟩

instance : RankLat (RankWindow h) :=
  RankLat.of _ (sub_self (r a)) fun x y => by
    rw [d1_eq_sub]
    exact (sub_sub_sub_cancel_right (r (x.val ⊔ y.val)) (r (x.val ⊓ y.val)) (r a)).symm

end

variable (x y : RankWindow h)

@[simp] theorem val_bot : (⊥ : RankWindow h).val = a := rfl
@[simp] theorem val_top : (⊤ : RankWindow h).val = b := rfl
@[simp] theorem val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_le_val : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
@[simp] theorem val_inj : x.val = y.val ↔ x = y := ⟨RankWindow.ext, congrArg val⟩

theorem len_eq : len x = r x.val - r a := rfl

@[simp] theorem dist_val : rankDist r x.val y.val = dist x y := rfl

@[simp] theorem gap_val : rankGap r x.val y.val = gap x y :=
  (sub_sub_sub_cancel_right _ _ (r a)).symm

theorem scale_val (h : IsRankOn a b r) :
    ScaleOn (⊥ : RankWindow h) ⊤ len a b r val 1 where
  lo := rfl
  hi := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  nonneg := zero_le_one
  scale {x} _ := by rw [one_mul, OAI.NumberTheory.HeckeWeil.AR.len_bot, sub_zero, len_eq]

end RankWindow

namespace IsRankOn
variable (h : IsRankOn a b r) {x y : α}

/-- Into the rank window. -/
def clip (x : α) : RankWindow h :=
  ⟨(x ⊓ b) ⊔ a, le_sup_right, sup_le inf_le_right h.le⟩

theorem val_clip (hx : x ∈ Icc a b) : (h.clip x).val = x := by
  change (x ⊓ b) ⊔ a = x
  rw [inf_eq_left.mpr hx.2, sup_eq_left.mpr hx.1]

@[simp] theorem clip_val (z : RankWindow h) : h.clip z.val = z :=
  RankWindow.ext (h.val_clip z.mem)

theorem clip_mono : Monotone h.clip :=
  fun _ _ hxy => sup_le_sup (inf_le_inf hxy le_rfl) le_rfl

theorem len_clip (hx : x ∈ Icc a b) : len (h.clip x) = r x - r a := by
  rw [RankWindow.len_eq, h.val_clip hx]

theorem dist_clip (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (h.clip x) (h.clip y) = rankDist r x y := by
  rw [← RankWindow.dist_val, h.val_clip hx, h.val_clip hy]

theorem scale_clip :
    ScaleOn a b r ⊥ ⊤ len h.clip 1 where
  lo := RankWindow.ext (h.val_clip h.left)
  hi := RankWindow.ext (h.val_clip h.right)
  inf hx hy := RankWindow.ext (by
    rw [RankWindow.val_inf, h.val_clip hx, h.val_clip hy, h.val_clip (inf_mem_Icc hx hy)])
  sup hx hy := RankWindow.ext (by
    rw [RankWindow.val_sup, h.val_clip hx, h.val_clip hy, h.val_clip (sup_mem_Icc hx hy)])
  nonneg := zero_le_one
  scale hx := by rw [one_mul, OAI.NumberTheory.HeckeWeil.AR.len_bot, sub_zero, h.len_clip hx]

open Filter Topology

variable {ι : Type*}
include h

theorem tendsto_of_lub [Preorder ι] {f : ι → α}
    (hf : ∀ i, f i ∈ Icc a b) (hx : x ∈ Icc a b)
    (hm : Monotone f) (hl : IsLUB (range f) x) :
    Tendsto (fun i => rankDist r (f i) x) atTop (𝓝 0) := by
  have e : (⨆ i, h.clip (f i)) = h.clip x := by
    refine le_antisymm (iSup_le fun i => h.clip_mono (hl.1 (mem_range_self i))) ?_
    rw [← RankWindow.val_le_val, h.val_clip hx]
    apply hl.2
    rintro _ ⟨i,rfl⟩
    exact (h.val_clip (hf i)).ge.trans
      ((RankWindow.val_le_val ..).mpr (le_iSup (fun i => h.clip (f i)) i))
  have ht : Tendsto (fun i => h.clip (f i)) atTop (𝓝 (h.clip x)) :=
    e ▸ tendsto_atTop_iSup (h.clip_mono.comp hm)
  exact (tendsto_iff_dist_tendsto_zero.mp ht).congr (fun i => h.dist_clip (hf i) hx)

theorem tendsto_fjoin {s : Set α} (hn : s.Nonempty) (hs : s ⊆ Icc a b) :
    Tendsto (fun t : Finset s => rankDist r (fjoin a t Subtype.val) (sSup s))
      atTop (𝓝 0) := by
  refine h.tendsto_of_lub
    (fun _ => fjoin_mem_Icc h.left (fun i _ => hs i.property)) (h.sSup_mem hn hs)
    (fun _ _ hle => fjoin_subset hle) ⟨?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact fjoin_le (h.sSup_mem hn hs).1 fun i _ => h.le_sSup hs i.property
  · intro z hz
    refine h.sSup_le hn hs fun x hx => ?_
    let i : s := ⟨x,hx⟩
    exact (le_fjoin a Subtype.val (Finset.mem_singleton_self i)).trans
      (hz (mem_range_self {i}))

end IsRankOn

namespace ScaleOn
open Filter Topology

variable {β : Type*} [Lattice β] {c d : β} {s : β → ℝ} {f : α → β} {k : ℝ}
  (hf : ScaleOn a b r c d s f k)
include hf

omit [SupSet α] [InfSet α] in
theorem tendsto {ι : Type*} {l : Filter ι} {p : ι → α} {x : α}
    (hp : ∀ᶠ i in l, p i ∈ Icc a b) (hx : x ∈ Icc a b)
    (ht : Tendsto (fun i => rankDist r (p i) x) l (𝓝 0)) :
    Tendsto (fun i => rankDist s (f (p i)) (f x)) l (𝓝 0) := by
  have h := ht.const_mul k
  rw [mul_zero] at h
  exact h.congr' (hp.mono (fun i hi => (hf.dist hi hx).symm))

theorem map_lub (hr : IsRankOn a b r) (hs : IsStrictOn c d s)
    {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b) :
    IsLUB (f '' u) (f (sSup u)) := by
  classical
  have hmem := hr.sSup_mem hn hu
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact hf.mono (hu hx) hmem (hr.le_sSup hu hx)
  intro y hy
  have hc : c ≤ y :=
    (hf.mem (hu hn.some_mem)).1.trans (hy (mem_image_of_mem _ hn.some_mem))
  have hy' : y ⊓ d ∈ Icc c d := ⟨le_inf hc hs.le,inf_le_right⟩
  have hm (t : Finset u) : fjoin a t Subtype.val ∈ Icc a b :=
    fjoin_mem_Icc hr.left fun i _ => hu i.property
  have ht := hf.tendsto (Eventually.of_forall hm) hmem (hr.tendsto_fjoin hn hu)
  suffices f (sSup u) ≤ y ⊓ d from this.trans inf_le_left
  refine hs.le_of_tendsto (g := fun _ => y ⊓ d) (hf.mem hmem) hy' ht
    (by rw [rankDist_self]; exact tendsto_const_nhds) ?_
  refine Eventually.of_forall fun t => ⟨hf.mem (hm t),hy',
    le_inf ?_ (hf.mem (hm t)).2⟩
  rw [hf.fjoin hr.left (fun i _ => hu i.property), hf.lo]
  exact fjoin_le hc fun i _ => hy (mem_image_of_mem _ i.property)

theorem map_glb (hr : IsRankOn a b r) (hs : IsStrictOn c d s)
    {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b) :
    IsGLB (f '' u) (f (sInf u)) :=
  hf.dual.map_lub hr.dual hs.dual hn (fun _ hx => dual_mem_Icc (hu hx))

variable [SupSet β] [InfSet β] (hr : IsRankOn a b r) (hs : IsRankOn c d s)
include hr hs

theorem map_sSup {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b) :
    f (sSup u) = sSup (f '' u) :=
  (hf.map_lub hr hs.toIsStrictOn hn hu).unique
    (hs.lub (hn.image _) (image_subset_iff.mpr (fun _ hx => hf.mem (hu hx))))

theorem map_sInf {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b) :
    f (sInf u) = sInf (f '' u) :=
  (hf.map_glb hr hs.toIsStrictOn hn hu).unique
    (hs.glb (hn.image _) (image_subset_iff.mpr (fun _ hx => hf.mem (hu hx))))

theorem map_iSup {ι : Sort*} [Nonempty ι] {p : ι → α} (hp : ∀ i, p i ∈ Icc a b) :
    f (⨆ i, p i) = ⨆ i, f (p i) := by
  rw [iSup, hf.map_sSup hr hs (range_nonempty _) (range_subset_iff.mpr hp), ← range_comp]
  rfl

theorem map_iInf {ι : Sort*} [Nonempty ι] {p : ι → α} (hp : ∀ i, p i ∈ Icc a b) :
    f (⨅ i, p i) = ⨅ i, f (p i) := by
  rw [iInf, hf.map_sInf hr hs (range_nonempty _) (range_subset_iff.mpr hp), ← range_comp]
  rfl

end ScaleOn
end OAI.NumberTheory.BSD.RADCOM
