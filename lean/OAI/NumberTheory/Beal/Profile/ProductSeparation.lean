module
public import OAI.NumberTheory.Beal.Profile.ProductLocalize
public import OAI.NumberTheory.Beal.Profile.Energy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

/-- A simultaneous pair of demands, and separating site. -/
structure Pair (I J K : Sector) where
  site : Plane
  left : Demand
  right : Demand
  height : ℝ
  temp_left : ∀ x ∈ I, temp x site ≤ left.height
  temp_right : ∀ x ∈ J, temp x site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ temp x site

def Pair.reaches (p : Pair I J K) (r t : ℝ) : Prop :=
  p.left.score + p.right.score < r * (p.height - t)

private lemma intersection
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hi : r * K.lo ≤ u * I.hi + v * J.hi)
    (lo : u * I.lo + v * J.lo ≤ r * K.hi) :
    ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K, u * x + v * y = r * z := by
  have hes : (((fun x => u * x) '' Icc I.lo I.hi + (fun x => v * x) '' Icc J.lo J.hi) ∩
      ((fun x => r * x) '' Icc K.lo K.hi)).Nonempty := by
    have hI := mul_le_mul_of_nonneg_left I.lt.le hu
    have hJ := mul_le_mul_of_nonneg_left J.lt.le hv
    have hK := mul_le_mul_of_nonneg_left K.lt.le hr
    rw [image_mul_left_Icc hu I.lt.le, image_mul_left_Icc hv J.lt.le, image_mul_left_Icc hr K.lt.le,
      Icc_add_Icc hI hJ, Icc_inter_Icc, nonempty_Icc]
    exact max_le (le_min (add_le_add hI hJ) lo) (le_min hi hK)
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := hes
  exact ⟨_, hx, _, hy, _, hz, e.symm⟩

/-- Separation for a single pair of radii. -/
lemma separate (he : EnergyLe I J K f g h)
    (hr : 0 < r) (ht : t < h r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ p : Pair I J K, p.reaches r t ∧ p.left.eligible f u ∧ p.right.eligible g v := by
  by_contra hn
  let ok (S : Plane) (c a b : ℝ) :=
    (∀ x ∈ I, temp x S ≤ a) ∧ (∀ x ∈ J, temp x S ≤ b) ∧ (∀ x ∈ K, c ≤ temp x S)
  have hfail (S c a b) (h : ok S c a b) :
      r * (c - t) ≤ u * (a - f u) + v * (b - g v) := by
    by_contra! hx
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hx)
    obtain ⟨e, he, he'⟩ := exists_between (lt_sub_comm.mp hd')
    exact hn ⟨⟨S, ⟨a, d⟩, ⟨b, e⟩, c, h.1, h.2.1, h.2.2⟩, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test (S c a b) (h : ok S c a b) :
      r * c ≤ u * a + v * b := by
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (r * t - u * f u - v * g v)

    rw [nsmul_eq_mul] at hn
    have hm {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
    have hscale : ok ((n : ℝ) • S) (n * c) (n * a) (n * b) := by
      simp only [ok, temp_smul]
      exact ⟨fun x hx => hm (h.1 x hx), fun x hx => hm (h.2.1 x hx), fun x hx => hm (h.2.2 x hx)⟩
    linarith only [hn, hfail _ _ _ _ hscale]
  have hup (c) : ok (up c) c c c := by simp [ok]
  have hadd : u + v = r := by
    linarith only [test _ _ _ _ (hup 1), test _ _ _ _ (hup (-1))]
  let S : Plane := PiLp.single 2 0 1
  have hS (x) : temp x S = x := by simp [S, temp]
  have hpos : ok S K.lo I.hi J.hi := by
    simp only [ok, hS]
    exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.1⟩
  have hneg : ok (-S) (-K.hi) (-I.lo) (-J.lo) := by
    simp only [ok, temp_neg, hS, neg_le_neg_iff]
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨x, hx, y, hy, z, hz, e⟩ := intersection hu hv hr.le (test _ _ _ _ hpos)
    (by linarith only [test _ _ _ _ hneg])
  linarith only [mul_lt_mul_of_pos_left ht hr, he x hx y hy z hz _ _ _ hu hv hr hadd e,
    hfail _ _ _ _ (hup 0)]

lemma Demand.eventual (d : Demand) (hf : LowerSemicontinuous f)
    (h : d.eligible f u) :
    ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  have ht : Continuous (fun y : ℝ => u * (d.height - y)) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (f u), y < f u from self_mem_nhdsWithin).and
    (((ht.tendsto _).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  have ht : Continuous (fun x : ℝ => x * (d.height - y)) := by fun_prop
  filter_upwards [hf u y hy, (ht.tendsto _).eventually (gt_mem_nhds hy')] with x hx hx' h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) h0) hx'

/-- Low vertical site for tails. -/
def Pair.vertical (I J K : Sector) (a b c : ℝ) : Pair I J K :=
  ⟨up a, ⟨a, b⟩, ⟨a, c⟩, a, by simp, by simp, by simp⟩

lemma low_eligible {a b w : ℝ} (hf : Radial w f) (ha : a ≤ w)
    (hu : 0 ≤ u) (hb : -u < b) :
    Demand.eligible ⟨a - 1, b⟩ f u := by
  change u * _ < b
  refine lt_of_le_of_lt ?_ hb
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [← mul_neg_one]
  exact mul_le_mul_of_nonneg_left (by dsimp; linarith [hf.le hu]) hu.le

lemma finite_menu (he : EnergyLe I J K f g h)
    (hf : Radial u f) (hg : Radial v g)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hr : 0 < r) (ht : t < h r) :
    ∃ (s : Set ℝ) (D : Set (Pair I J K)), IsBand s ∧ s ∈ 𝓝 r ∧ D.Finite ∧
      (∀ p ∈ D, ∀ x ∈ s, p.reaches x t) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ D, p.left.eligible f x ∧ p.right.eligible g y) := by
  let V (p : Pair I J K) := interior
      {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B := {p : Pair I J K | p.reaches r t}

  let a := min u v
  obtain ⟨M, hM⟩ := exists_gt (1 - r * (a - 1 - t))
  have hcov : Icc 0 M ×ˢ Icc 0 M ⊆ ⋃ p ∈ B, V p := by
    intro x hx
    obtain ⟨p, hp, h₁, h₂⟩ := separate he hr ht hx.1.1 hx.2.1
    refine mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually (Demand.eventual _ hf' h₁),
      (continuous_snd.tendsto x).eventually (Demand.eventual _ hg' h₂)]
    exact fun _ h k hx hy => ⟨h hx, k hy⟩
  obtain ⟨D, hDB, hD, hcov⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover_image
    (fun _ _ => isOpen_interior) hcov
  let p := Pair.vertical I J K (a - 1) (-M) 1
  let q := Pair.vertical I J K (a - 1) 1 (-M)
  let E := insert p (insert q D)
  have hE : E.Finite := (hD.insert _).insert _
  have hEB : E ⊆ B :=
    insert_subset (show -M + 1 < r * (a - 1 - t) by linarith only [hM])
      (insert_subset (show 1 + -M < r * (a - 1 - t) by linarith only [hM]) hDB)
  have hreach : ∀ᶠ x in 𝓝 r, ∀ p ∈ E, p.reaches x t := by
    rw [hE.eventually_all]
    exact fun p hp => (tendsto_id.mul_const (p.height - t)).eventually (lt_mem_nhds (hEB hp))
  obtain ⟨l, d, hld, hs, hreach⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioi_mem_nhds hr) hreach)
  have hl : 0 < l := (hreach (left_mem_Icc.mpr (hld.1.trans hld.2))).1
  refine ⟨_, _, isBand_Icc hl d, hs, hE, fun _ hp _ hx => (hreach hx).2 _ hp, ?_⟩
  intro x y hx hy
  rcases lt_or_ge M x with h | hx'
  · exact ⟨p, Or.inl rfl,
      low_eligible hf (min_le_left ..) hx (neg_lt_neg h),
      low_eligible hg (min_le_right ..) hy (neg_nonpos.mpr hy |>.trans_lt one_pos)⟩
  rcases lt_or_ge M y with h | hy'
  · exact ⟨q, Or.inr (Or.inl rfl),
      low_eligible hf (min_le_left ..) hx (neg_nonpos.mpr hx |>.trans_lt one_pos),
      low_eligible hg (min_le_right ..) hy (neg_lt_neg h)⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hcov (a := (x, y)) ⟨⟨hx, hx'⟩, hy, hy'⟩)
  exact ⟨z, Or.inr (Or.inr hz), interior_subset h hx hy⟩

end OAI.NumberTheory.Beal.LocalModel.H
