module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Independent
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost

/-!
# Specialization and integral arrows

Basic lemmas on reduction into rank windows.
-/

public section
noncomputable section
open OAI.NumberTheory.BSD.RADCOM.First OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.First.Win

lemma subsingleton (Y : Type*) [WBT Y] {t} (ht : t ≤ 0) : Subsingleton (Win Y t) := by
  apply subsingleton_of_bot_eq_top
  apply Win.ext
  simp [max_eq_right ht]

end OAI.NumberTheory.BSD.RADCOM.First.Win

universe u v
variable {ι : Type v} {ν : ι → ℝ} {s t : ℝ}

namespace OAI.NumberTheory.HeckeWeil.AR.Arith
variable [AngleAPI.{u,v}] (A : Arith.{u} ν) (i : ι)

lemma red_val (t x) : (A.red i t x).val = A.spec i x t := rfl

lemma red_bot (t) : A.red i t ⊥ = ⊥ :=
  Win.ext ((A.isSpec i).bot t)

lemma red_top (t) : A.red i t ⊤ = ⊤ := by
  rcases le_total 0 t with h|h
  · apply Win.ext
    rw [red_val, (A.isSpec i).top h, Win.val_top, max_eq_left h]
  · exact (Win.subsingleton _ h).allEq ..

lemma red_mono (t) : Monotone (A.red i t) :=
  fun _ _ h => (A.isSpec i).mono h t

lemma len_red (x) (ht : 0 ≤ t) : len (A.red i t x) = t * len x :=
  (A.isSpec i).len x ht

lemma len_red' (x t) : len (A.red i t x) = max t 0 * len x := by
  rcases le_total 0 t with h|h
  · rw [A.len_red i x h, max_eq_left h]
  · rw [(Win.subsingleton _ h).allEq (A.red i t x) ⊥, len_bot, max_eq_right h, zero_mul]

lemma total_win (ht : 0 ≤ t) : total (Win (A.Y i) t) = t * total A.L := by
  rw [← len_top, ← A.red_top, A.len_red i _ ht, len_top]

lemma gap_red_le (x y) (ht : 0 ≤ t) :
    gap (A.red i t x) (A.red i t y) ≤ t * gap x y :=
  (A.isSpec i).gap_le x y ht

lemma dist_red_le (x y) (ht : 0 ≤ t) :
    dist (A.red i t x) (A.red i t y) ≤ t * dist x y :=
  (A.isSpec i).d1_le x y ht

lemma widen_red_le (x) (h : s ≤ t) :
    Win.widen h (A.red i s x) ≤ A.red i t x :=
  (A.isSpec i).mono_time x h

lemma red_eq_iSup (t x) :
    A.red i t x = ⨆ s, ⨆ h : 0 < s ∧ s < t, Win.widen h.2.le (A.red i s x) := by
  rcases le_or_gt t 0 with ht|ht
  · exact (Win.subsingleton _ ht).allEq ..
  symm
  apply eq_of_len (iSup₂_le fun _ h => A.widen_red_le i x h.2.le)
  rw [A.len_red i x ht.le]
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio t)
    tendsto_id).mul_const (len x))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [id_eq, ← A.len_red i x hs.1.le, ← Win.len_widen hs.2.le]
  exact len_mono (le_iSup₂_of_le s hs le_rfl)

lemma red_le_endpoint {x y} (h : ∀ s, 0 < s → s < t → A.red i s x ≤ A.red i s y) :
    A.red i t x ≤ A.red i t y := by
  rw [A.red_eq_iSup i t x, A.red_eq_iSup i t y]
  exact iSup₂_mono fun s hs => (Win.widen_le_widen ..).mpr (h s hs.1 hs.2)

lemma red_iSup {κ : Type*} [Finite κ] {x : κ → A.L}
    (h : iSupIndep (fun j => A.red i t (x j))) :
    A.red i t (⨆ j, x j) = ⨆ j, A.red i t (x j) := by
  cases nonempty_fintype κ
  symm
  apply eq_of_len (iSup_le fun j => A.red_mono i t (le_iSup x j))
  rw [h.len_iSup]
  simp only [len_red', ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (len_iSup_le x) (le_max_right ..)

omit [AngleAPI.{u,v}] in
private lemma le_of_mul_le_add {a b c : ℝ} (h : ∀ t : ℝ, 0 < t → t * a ≤ t * b + c) :
    a ≤ b := by
  by_contra! hn
  obtain ⟨t,ht⟩ := exists_gt (max 0 (c/(a-b)))
  have := (div_lt_iff₀ (sub_pos.mpr hn)).mp ((max_lt_iff.mp ht).2)
  linarith [h t ((max_lt_iff.mp ht).1)]

lemma le_of_red_le (hi : 0 < ν i) {x y} (hx : A.ht x ≠ ⊤) (hy : A.ht y ≠ ⊤)
    (h : ∀ t, 0 < t → A.red i t x ≤ A.red i t y) : x ≤ y := by
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← gap_eq_zero]
  refine le_antisymm (le_of_mul_le_add (c := (a+b)/ν i) fun t ht => ?_) (gap_nonneg ..)
  have hbnd := A.gap_bound ha.ge hb.ge i hi ht.le
  change t * gap x y ≤ gap (A.red i t x) (A.red i t y) + _ at hbnd
  simpa [gap_eq_zero.mpr (h t ht)] using hbnd

end OAI.NumberTheory.HeckeWeil.AR.Arith

namespace OAI.NumberTheory.BSD.RADCOM.First

lemma Paid.ext {L L' : Type*} [RankLat L] [RankLat L'] {h : L → ℝ≥0∞} {h' : L' → ℝ≥0∞}
    (r r' : Paid h h') (he : ∀ x, r.map x = r'.map x) : r = r' := by
  obtain ⟨_,_⟩ := r
  obtain ⟨_,_⟩ := r'
  rw [Paid.mk.injEq]
  exact Pull.ext _ _ he

namespace Arrow

variable {A B : Arith.{u} ν} (r : Arrow A B)

lemma ext (r' : Arrow A B) (h : ∀ x, r.map x = r'.map x)
    (hl : ∀ i t x, (r.loc i t).map x = (r'.loc i t).map x) :
    r = r' := by
  obtain ⟨⟩ := r
  obtain ⟨⟩ := r'
  rw [Arrow.mk.injEq]
  exact ⟨Paid.ext _ _ h, funext fun i => funext fun t => Pull.ext _ _ (hl i t)⟩

variable [AngleAPI.{u,v}] (i : ι)

lemma loc_red_le_endpoint {x y}
    (h : ∀ s, 0 < s → s < t → (r.loc i s).map (A.red i s x) ≤ B.red i s y) :
    (r.loc i t).map (A.red i t x) ≤ B.red i t y := by
  rw [A.red_eq_iSup i t x, B.red_eq_iSup i t y]
  simp only [Pull.map_iSup, r.loc_widen]
  exact iSup₂_mono fun s hs => (Win.widen_le_widen ..).mpr (h s hs.1 hs.2)

lemma det_one (x y) (ht : 0 ≤ t) :
    ENNReal.ofReal (ν i *
      (t * gap (r.map x) y - gap ((r.loc i t).map (A.red i t x)) (B.red i t y))) ≤
      A.eht x + B.eht y := by
  have := r.det x y {i} (fun _ => t) (fun _ _ => ht)
  rw [Finset.sum_singleton] at this
  exact le_add_self.trans this

lemma gap_map_test (hi : 0 < ν i) {x y} (hx : A.eht x ≠ ⊤) (hy : B.eht y ≠ ⊤) {c : ℝ}
    (h : ∀ t, 0 < t → gap ((r.loc i t).map (A.red i t x)) (B.red i t y) ≤ t * c) :
    gap (r.map x) y ≤ c := by
  refine OAI.NumberTheory.HeckeWeil.AR.Arith.le_of_mul_le_add (c := (A.eht x + B.eht y).toReal / ν i) fun t ht => ?_
  apply le_trans _ (add_le_add (h t ht) le_rfl)
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀' hi]
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)).mp
    (r.det_one i x y ht.le)

lemma map_le_test (hi : 0 < ν i) {x y} (hx : A.eht x ≠ ⊤) (hy : B.eht y ≠ ⊤)
    (h : ∀ t, 0 < t → (r.loc i t).map (A.red i t x) ≤ B.red i t y) :
    r.map x ≤ y := by
  rw [← gap_eq_zero]
  refine le_antisymm (r.gap_map_test i hi hx hy ?_) (gap_nonneg ..)
  intro t ht
  rw [mul_zero, gap_eq_zero.mpr (h t ht)]

lemma len_map_test (hi : 0 < ν i) {x} (hx : A.eht x ≠ ⊤) {c : ℝ}
    (h : ∀ t, 0 < t → len ((r.loc i t).map (A.red i t x)) ≤ t * c) :
    len (r.map x) ≤ c := by
  have hg : gap (r.map x) ⊥ ≤ c := by
    apply r.gap_map_test i hi hx (by simp [B.eht_bot])
    intro t ht
    rw [B.red_bot, gap_of_ge bot_le, len_bot, sub_zero]
    exact h t ht
  rwa [gap_of_ge bot_le, len_bot, sub_zero] at hg

lemma red_comap_le (t y) :
    A.red i t (r.comap y) ≤ (r.loc i t).comap (B.red i t y) :=
  (Pull.map_le_iff _).mp
    ((r.loc_red ..).trans (B.red_mono i t (r.map_comap_le _)))

lemma loc_top (hi : 0 < ν i) (t) :
    (r.loc i t).map ⊤ = B.red i t (r.map ⊤) := by
  rcases le_total t 0 with ht|ht
  · exact (Win.subsingleton _ ht).allEq ..
  rw [← A.red_top i t]
  apply eq_of_len (r.loc_red ..)
  rw [B.len_red i _ ht]
  have hb := r.det_one i ⊤ ⊥ ht
  rw [B.red_bot, gap_of_ge bot_le, gap_of_ge bot_le, len_bot, len_bot, sub_zero, sub_zero,
    A.eht_top, B.eht_bot, add_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hb
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hb hi)

lemma len_ker_loc (hi : 0 < ν i) (ht : 0 ≤ t) :
    len (r.loc i t).ker = t * len r.ker := by
  have hv := (r.loc i t).len_map_top
  rw [r.loc_top i hi, B.len_red i _ ht, Pull.len_map_top, A.total_win i ht] at hv
  linear_combination hv

lemma red_ker (hi : 0 < ν i) (t) :
    A.red i t r.ker = (r.loc i t).ker := by
  rcases le_total t 0 with ht|ht
  · exact (Win.subsingleton _ ht).allEq ..
  have := r.red_comap_le i t ⊥
  rw [B.red_bot] at this
  apply eq_of_len_eq this
  change len (A.red i t r.ker) = len (r.loc i t).ker
  rw [A.len_red i _ ht, r.len_ker_loc i hi ht]

lemma red_comap_of_le (hi : 0 < ν i) (t) {y} (hy : y ≤ r.map ⊤) :
    A.red i t (r.comap y) = (r.loc i t).comap (B.red i t y) := by
  rcases le_total t 0 with ht|ht
  · exact (Win.subsingleton _ ht).allEq ..
  apply eq_of_len_eq (r.red_comap_le ..)
  rw [Pull.len_comap, r.loc_top i hi, inf_eq_right.mpr (B.red_mono i t hy),
    r.len_ker_loc i hi ht, B.len_red i _ ht, A.len_red i _ ht, Pull.len_comap,
    inf_eq_right.mpr hy, mul_add]

/-- The projected intersection formula would be exact if epic. Estimate error
uniformly by codimension (needed for arrows epic only after limiting). -/
lemma intersection_comap (hi : 0 < ν i) (ht : 0 ≤ t) (y z : B.L) :
    |len (A.red i t (r.comap y) ⊓ A.red i t (r.comap z)) -
      (t * len r.ker + len (B.red i t y ⊓ B.red i t z))| ≤
      2 * (t * gap ⊤ (r.map ⊤)) := by
  let restrict (y : B.L) := B.red i t (r.map ⊤ ⊓ y)
  have hcomap (y : B.L) :
      A.red i t (r.comap y) = (r.loc i t).comap (restrict y) := by
    have he : r.comap (r.map ⊤ ⊓ y) = r.comap y := by
      rw [Pull.comap_inf, Pull.comap_map, sup_top_eq, top_inf_eq]
    simpa only [he] using r.red_comap_of_le i hi t (y := r.map ⊤ ⊓ y) inf_le_left
  have hy : restrict y ≤ B.red i t (r.map ⊤) := B.red_mono i t inf_le_left
  have hle (y : B.L) : restrict y ≤ B.red i t y := B.red_mono i t inf_le_right
  have hgap (y : B.L) : gap (B.red i t y) (restrict y) ≤ t * gap ⊤ (r.map ⊤) := by
    apply (B.gap_red_le i _ _ ht).trans
    rw [gap_inf']
    exact mul_le_mul_of_nonneg_left (gap_mono_left le_top _) ht
  rw [hcomap, hcomap, ← Pull.comap_inf, Pull.len_comap, r.len_ker_loc i hi ht,
    r.loc_top i hi, inf_eq_right.mpr (inf_le_of_left_le hy), add_sub_add_left_eq_sub,
    abs_sub_comm, ← gap_of_ge (inf_le_inf (hle y) (hle z)), abs_of_nonneg (gap_nonneg ..),
    two_mul]
  exact (gap_inf_le ..).trans (add_le_add (hgap y) (hgap z))

end Arrow
end OAI.NumberTheory.BSD.RADCOM.First
