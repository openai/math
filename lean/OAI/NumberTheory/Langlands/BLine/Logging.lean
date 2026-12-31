module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.BLine.Capacity

/-!
# Trapping weights via classical log poles (P1 calculus:trap)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

open Filter Set Topology Real

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {c : Box K} {x y : BLine K} {w : BLine K → ℝ}

/-- Assumptions on harmonic measure used in the trap. -/
public structure LogWeight (c : Box K) (x : BLine K) (w : BLine K → ℝ) : Prop where
  mem : x ∈ c.set
  nonneg : ∀ y ∈ c.bd, 0 ≤ w y
  outside : ∀ y, y ∉ c.bd → w y = 0
  total : ∑ y ∈ c.bd, w y = 1
  pole : ∀ a : K, pt a ∉ c.set → ∑ y ∈ c.bd, w y * log (y a) = log (x a)

/-- Log radius relative to disk center, truncated at disk vertex. -/
private def L (d : Disk K) (x : BLine K) := log (max d.r (x d.c))

omit [IsUltrametricDist K] in
private theorem max_center {a b : K} {r : ℝ} (h : dist a b ≤ r) (x : BLine K) :
    max r (x a) = max r (x b) := by
  refine le_antisymm (max_le (le_max_left ..) ?_) (max_le (le_max_left ..) ?_)
  · exact (x.le_max a b).trans (max_le (le_max_right ..)
      (((dist_comm b a).le.trans h).trans (le_max_left ..)))
  · exact (x.le_max b a).trans (max_le (le_max_right ..) (h.trans (le_max_left ..)))

private theorem eval_pos {a : K} (ha : pt a ∉ c.set) (hx : x ∈ c.set) : 0 < x a :=
  lt_of_le_of_ne (x.nonneg a) (Ne.symm fun h => ha ((eq_pt_iff.mpr h) ▸ hx))

private theorem gap_bound (hw : LogWeight c x w) {f g : BLine K → ℝ}
    (hav : ∑ z ∈ c.bd, w z * g z = g x) (h : ∀ z ∈ c.set, g z ≤ f z)
    (hx : f x = g x) :
    w y * (f y - g y) ≤ ∑ z ∈ c.bd, w z * f z - f x := by
  rw [hx, ← hav, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hn z (hz : z ∈ c.bd) : 0 ≤ w z * (f z - g z) :=
    mul_nonneg (hw.nonneg z hz) (sub_nonneg.mpr (h z (c.bd_subset hz)))
  by_cases hy : y ∈ c.bd
  · exact Finset.single_le_sum hn hy
  · rw [hw.outside y hy, zero_mul]
    exact Finset.sum_nonneg hn

variable [IsAlgClosed K] {b B : Box K}

/-- Detect weight reaching y on the old boundary by a log gap at the vertex
of b separating y. -/
private theorem separator (hb : b.set ⊆ interior B.set) (hx : x ∈ b.set)
    (hy : y ∈ B.bd) :
    ∃ (d : Disk K), d.g ∈ b.bd ∧ ∃ k : ℝ, 0 < k ∧
      ∀ (c : Box K), c.set ⊆ B.set → ∀ w, LogWeight c x w →
      w y * k ≤ ∑ z ∈ c.bd, w z * L d z - L d x := by
  have hby : y ∉ b.set := by
    rw [B.interior_set] at hb
    exact fun h => (hb h).2 hy
  rcases lt_or_ge b.outer.r (y b.outer.c) with hr | hr
  · refine ⟨_, b.mem_bd.mpr (Or.inl rfl), L b.outer y - log b.outer.r,
      sub_pos.mpr (log_lt_log b.outer.pos (hr.trans_le (le_max_right ..))), ?_⟩
    intro c _ w hw
    refine gap_bound hw (g := fun _ => log b.outer.r) ?_ ?_ ?_
    · rw [← Finset.sum_mul, hw.total, one_mul]
    · exact fun _ _ => log_le_log b.outer.pos (le_max_left ..)
    · rw [L, max_eq_left hx.1]
  have : ¬ ∀ d ∈ b.holes, d.r ≤ y d.c := fun h => hby ⟨hr,h⟩
  push Not at this
  obtain ⟨d, hd, hyd⟩ := this
  -- Pick a pole on the outside.
  have hn : (d.opened ∩ B.setᶜ).Nonempty := by
    have hy' : y ∈ frontier B.set := by rw [B.frontier_set]; exact hy
    rw [← frontier_compl] at hy'
    exact mem_closure_iff.mp hy'.1 _ d.isOpen_opened hyd
  obtain ⟨a, ha, ha'⟩ := denseRange_pt.exists_mem_open
    (d.isOpen_opened.inter B.isCompact.isClosed.isOpen_compl) hn
  change dist a d.c < d.r at ha
  have hy' : y a < d.r :=
    (y.le_max a d.c).trans_lt (max_lt hyd ((dist_comm ..).trans_lt ha))
  refine ⟨d, b.mem_bd.mpr (Or.inr ⟨_,hd,rfl⟩), L d y - log (y a),
    sub_pos.mpr (log_lt_log (eval_pos ha' (B.bd_subset hy))
      (hy'.trans_le (le_max_left ..))), ?_⟩
  intro c hc w hw
  refine gap_bound hw (g := fun z => log (z a)) (hw.pole a (fun h => ha' (hc h))) ?_ ?_
  · intro z hz
    rw [L, ← max_center ha.le]
    exact log_le_log (eval_pos ha' (hc hz)) (le_max_right ..)
  · have hr' := hx.2 d hd
    have h : dist d.c a < x d.c := (dist_comm ..).trans_lt (ha.trans_le hr')
    rw [L, eval_of_dist_lt h, max_eq_right hr']

private theorem cloud [CompleteSpace K] (hb : b.set ⊆ interior B.set) (hx : x ∈ b.set)
    (hy : y ∈ B.bd) {U : Set (BLine K)} (hU : IsOpen U) (hu : (b.bd : Set _) ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Set (BLine K), IsCompact C ∧ C ⊆ range pt ∧ C ⊆ U ∩ b.set ∧ x ∉ C ∧
      ∀ (c : Box K), c.set ⊆ B.set → c.set ⊆ Cᶜ → ∀ w, LogWeight c x w → w y ≤ δ := by
  obtain ⟨d,hd,k,hk,hsep⟩ := separator hb hx hy
  have hfree : ∃ e : Disk K, e.g = d.g ∧ e.opened ⊆ U ∩ b.set ∧ x ∉ e.opened := by
    by_cases hx' : d.g = x
    · obtain ⟨e,he,h⟩ := b.free d (b.bd_subset hd) (hU.mem_nhds (hu hd))
      refine ⟨e,he, fun z hz => ⟨(h hz).2, interior_subset (h hz).1⟩, ?_⟩
      rw [← hx', ← he]
      exact e.g_c.ge.not_gt
    · obtain ⟨e,he,h⟩ := b.free d (b.bd_subset hd) ((hU.sdiff (isClosed_singleton (X := _)))
        |>.mem_nhds (show d.g ∈ U \ {x} from ⟨hu hd,hx'⟩))
      exact ⟨e,he,fun z hz => ⟨(h hz).2.1, interior_subset (h hz).1⟩,
        fun hx => (h hx).2.2 rfl⟩
  obtain ⟨e,he,heU,hex⟩ := hfree
  have hr : d.r = e.r := by rw [← d.rad_g, ← e.rad_g, he]
  have hc : dist d.c e.c ≤ e.r := by
    rw [← e.g_c, he]
    exact le_max_left ..
  have hL : L d = L e := by funext z; rw [L,L,hr,max_center hc]
  have hpos := mul_pos hδ hk
  obtain ⟨t, ht, ht'⟩ := exists_norm_between K (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hpos)))
  obtain ⟨C,hC,hCe,cap⟩ := e.exists_capacity hpos ht ht'
  have h : pt '' C ⊆ e.opened := image_subset_iff.mpr fun a => hCe a
  refine ⟨_, hC.image continuous_pt, image_subset_range .., h.trans heU,
    fun hx => hex (h hx), ?_⟩
  intro c hc hc' w hw
  have hv z (hz : z ∈ c.bd) : ∃ v : Disk K, v.g = z := by
    rcases c.mem_bd.mp hz with rfl | ⟨v,_,rfl⟩ <;> exact ⟨_,rfl⟩
  obtain ⟨a,ha,havg⟩ := cap c.bd hv w hw.nonneg
  have hna : pt a ∉ c.set := fun h => hc' h ⟨a,ha,rfl⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.total,
    one_mul, hw.pole a hna] at havg
  have hs := hsep c hc w hw
  rw [hL] at hs
  refine le_of_mul_le_mul_right (hs.trans ?_) hk
  refine sub_le_comm.mp (havg.trans ?_)
  have haz : dist a e.c < e.r := hCe a ha
  rw [L, ← max_center haz.le]
  exact log_le_log (eval_pos hna hw.mem) (le_max_right ..)

private theorem excise (hx : x ∈ interior B.set) {C : Set (BLine K)}
    (hC : IsCompact C) (hpt : C ⊆ range pt) (hx' : x ∉ C)
    {V : Set (BLine K)} (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ B.set ∧ c.set ⊆ Cᶜ ∧
      (c.bd : Set _) ⊆ (B.bd : Set _) ∪ V := by
  classical
  have h : ∀ y ∈ C, ∃ d : Disk K, y ∈ d.opened ∧ d.g ∈ V ∧ d.r < x d.c := by
    intro y hy
    obtain ⟨a,rfl⟩ := hpt hy
    have hp : 0 < x a :=
      lt_of_le_of_ne (x.nonneg a) (Ne.symm fun h => hx' ((eq_pt_iff.mpr h) ▸ hy))
    have hv : gauss a 0 ∈ V := by rw [gauss, expand_zero]; exact hCV hy
    obtain ⟨r,hr,hrv⟩ := Metric.isOpen_iff.mp (hV.preimage (continuous_gauss a)) 0 hv
    obtain ⟨d,hd,hpos,hlt⟩ := Disk.exists_between a le_rfl (lt_min hp hr)
    subst a
    refine ⟨d, ?_, hrv ?_, (lt_min_iff.mp hlt).1⟩
    · show dist d.c d.c < d.r
      rwa [dist_self]
    · simpa [abs_of_pos hpos] using (lt_min_iff.mp hlt).2
  choose d hy hv hxd using fun y : C => h y y.2
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun y => (d y).opened)
    (fun y => (d y).isOpen_opened) (fun y hy' => mem_iUnion.mpr ⟨_,hy ⟨y,hy'⟩⟩)
  let T := B.outer.closed ∩ ⋂ e ∈ B.holes ∪ s.image d, e.openedᶜ
  have eq (z) : z ∈ T ↔ z ∈ B.set ∧ ∀ y ∈ s, z ∉ (d y).opened := by
    simp only [T, B.set_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_union,
      or_imp, forall_and, and_assoc, Finset.forall_mem_image]
  have hxt : x ∈ T :=
    (eq x).mpr ⟨interior_subset hx, fun y _ => (hxd y).not_gt⟩
  obtain ⟨c,hco,hch,hce⟩ := Box.exists_of_nonempty _ _ (show T.Nonempty from ⟨_,hxt⟩)
  have bd : (c.bd : Set _) ⊆ (B.bd : Set _) ∪ (V \ {x}) := by
    intro z hz
    rcases c.mem_bd.mp hz with rfl | ⟨e, he,rfl⟩
    · exact Or.inl (B.mem_bd.mpr (Or.inl (by rw [hco])))
    rcases Finset.mem_union.mp (hch he) with he' | he'
    · exact Or.inl (B.mem_bd.mpr (Or.inr ⟨e,he',rfl⟩))
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he'
    refine Or.inr ⟨hv y, ?_⟩
    intro (hx'' : (d y).g = x)
    have h := hxd y
    rw [← hx'', Disk.g_c] at h
    exact (lt_irrefl _ h)
  refine ⟨c, ?_, ?_, ?_, bd.trans (union_subset_union (subset_refl _) sdiff_subset)⟩
  · rw [B.interior_set] at hx
    rw [c.interior_set,hce]
    exact ⟨hxt, fun h => ((bd h).resolve_left hx.2).2 rfl⟩
  · rw [hce]
    exact fun z hz => ((eq z).mp hz).1
  · rw [hce]
    intro z hz hC
    obtain ⟨y,hy',hy''⟩ := mem_iUnion₂.mp (hs hC)
    exact ((eq z).mp hz).2 y hy' hy''

public theorem Box.exists_log_trap [CompleteSpace K]
    (hb : b.set ⊆ interior B.set) (hx : x ∈ b.set) {U : Set (BLine K)}
    (hU : IsOpen U) (hu : (b.bd : Set _) ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set (BLine K), IsCompact C ∧ C ⊆ range pt ∧ C ⊆ U ∩ b.set ∧
      ∀ V, IsOpen V → C ⊆ V → ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ B.set ∧
        (c.bd : Set _) ⊆ (B.bd : Set _) ∪ V ∧
        ∀ w, LogWeight c x w → ∑ v ∈ B.bd, w v ≤ ε := by
  let δ : ℝ := ε / B.bd.card
  have hcard : (0:ℝ) < B.bd.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_,B.mem_bd.mpr (Or.inl rfl)⟩
  choose C hc hpt hsub hx' h using
    fun y : B.bd => cloud hb hx y.2 hU hu (show 0 < δ from div_pos hε hcard)
  refine ⟨⋃ y, C y, isCompact_iUnion hc, iUnion_subset hpt, iUnion_subset hsub, ?_⟩
  intro V hV hCV
  obtain ⟨c,hcx,hcB,hcC,hcd⟩ := excise (hb hx) (isCompact_iUnion hc) (iUnion_subset hpt)
    (by rw [mem_iUnion, not_exists]; exact hx') hV hCV
  refine ⟨c,hcx,hcB,hcd,fun w hw => ?_⟩
  calc
    _ ≤ ∑ _ ∈ B.bd, δ := Finset.sum_le_sum fun y hy =>
      h ⟨y,hy⟩ c hcB (hcC.trans (compl_subset_compl.mpr (subset_iUnion _ _))) w hw
    _ = ε := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_div_cancel₀ ε hcard.ne'

end OAI.NumberTheory.Langlands.BLine
