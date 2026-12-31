module

public import OAI.NumberTheory.Langlands.RankedDegree
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz regularization of degrees

Cf. Paper 1 amb:regularization with the upper-semicontinuous (degree)
rather than lower-semicontinuous (cost) sign. No completeness needed here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal
open Filter

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (D : Degree L)

/-- Least b-Lipschitz majorant. -/
def smooth (b : ℝ≥0) (x : L) : ℝ :=
  (⨆ y, D y - ↑((b : ℝ) * rdist x y)).toReal


lemma coe_smooth (b : ℝ≥0) (x : L) :
    ↑(D.smooth b x) = ⨆ y, D y - (↑((b : ℝ) * rdist x y) : EReal) := by
  apply EReal.coe_toReal
  · obtain ⟨c, hc⟩ := D.bounded
    apply ne_top_of_le_ne_top (EReal.coe_ne_top c)
    apply iSup_le
    intro y
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add]
    exact (hc y).trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
      (mul_nonneg b.2 (rdist_nonneg ..))))
  · apply ne_of_gt
    refine lt_iSup_iff.mpr ⟨⊥, ?_⟩
    rw [D.bot, ← EReal.coe_zero, ← EReal.coe_sub]
    exact EReal.bot_lt_coe _

lemma smooth_le_iff {b : ℝ≥0} {x : L} {z : ℝ} :
    D.smooth b x ≤ z ↔ ∀ y, D y ≤ ↑(z + (b : ℝ) * rdist x y) := by
  rw [← EReal.coe_le_coe_iff, coe_smooth, iSup_le_iff]
  apply forall_congr'
  intro y
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add]

lemma le_smooth_add (b : ℝ≥0) (x y : L) :
    D y ≤ ↑(D.smooth b x + (b : ℝ) * rdist x y) :=
  D.smooth_le_iff.mp le_rfl y

lemma lt_smooth_iff {b : ℝ≥0} {x : L} {z : ℝ} :
    z < D.smooth b x ↔ ∃ y, ↑(z + (b : ℝ) * rdist x y) < D y := by
  rw [← not_le, smooth_le_iff]
  simp only [not_forall, not_le]

lemma le_smooth (b : ℝ≥0) (x : L) : D x ≤ D.smooth b x := by
  simpa using D.le_smooth_add b x x

lemma smooth_le_of_forall_le {c : ℝ} (h : ∀ y, D y ≤ c) (b : ℝ≥0) (x : L) :
    D.smooth b x ≤ c :=
  D.smooth_le_iff.mpr fun y ↦ (h y).trans (EReal.coe_le_coe_iff.mpr
    (le_add_of_nonneg_right (mul_nonneg b.2 (rdist_nonneg ..))))

lemma smooth_nonpos (h : ∀ y, D y ≤ 0) (b : ℝ≥0) (x : L) : D.smooth b x ≤ 0 :=
  D.smooth_le_of_forall_le (by simpa) b x

lemma smooth_anti (x : L) : Antitone (fun b ↦ D.smooth b x) := by
  intro b b' h
  exact D.smooth_le_iff.mpr fun y ↦ (D.le_smooth_add b x y).trans (EReal.coe_le_coe_iff.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (rdist_nonneg ..))))

lemma smooth_le (b : ℝ≥0) (x y : L) :
    D.smooth b x ≤ D.smooth b y + b * rdist x y := by
  apply D.smooth_le_iff.mpr
  intro z
  rw [add_assoc, ← mul_add, rdist_comm x y]
  exact (D.le_smooth_add b y z).trans (EReal.coe_le_coe_iff.mpr <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (rdist_triangle ..) b.2))

lemma lipschitzWith_smooth [MetricSpace L] [RankMetric L] (b : ℝ≥0) :
    LipschitzWith b (D.smooth b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff, dist_eq_rdist]
  have h := D.smooth_le b y x
  rw [rdist_comm] at h
  constructor <;> linarith [D.smooth_le b x y]

lemma tendsto_smooth (x : L) :
    Tendsto (fun b ↦ (D.smooth b x : EReal)) atTop (nhds (D x)) := by
  let := Ranked.metricSpace L
  rw [tendsto_order]
  constructor
  · intro a ha
    exact .of_forall fun b ↦ ha.trans_le (D.le_smooth b x)
  intro a ha
  obtain ⟨r, hxr, hra⟩ := EReal.exists_between_coe_real ha
  obtain ⟨c, hc⟩ := D.bounded
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (D.usc x _ hxr)
  filter_upwards [eventually_ge_atTop (((c - r) / δ).toNNReal)] with b hb
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (D.smooth_le_iff.mpr fun y ↦ ?_)) hra
  rcases lt_or_ge (rdist x y) δ with h' | h'
  · rw [rdist_comm] at h'
    exact le_trans (@h y h').le (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right
      (mul_nonneg b.2 (rdist_nonneg ..))))
  · have h₁ : c - r ≤ b * δ := (div_le_iff₀ hδ).mp (le_trans (Real.le_coe_toNNReal _) hb)
    exact (hc y).trans (EReal.coe_le_coe_iff.mpr (by
      linarith [mul_le_mul_of_nonneg_left h' (NNReal.coe_nonneg b)]))

lemma le_iff_smooth (x : L) (r : EReal) :
    r ≤ D x ↔ ∀ b, r ≤ D.smooth b x :=
  ⟨fun h b ↦ h.trans (D.le_smooth b x),
    fun h ↦ ge_of_tendsto (D.tendsto_smooth x) (.of_forall h)⟩

lemma supermodular_smooth (b : ℝ≥0) : Supermodular (D.smooth b) := by
  intro x y
  suffices h : ∀ r s : ℝ, r < D.smooth b x → s < D.smooth b y →
      r + s ≤ D.smooth b (x ⊔ y) + D.smooth b (x ⊓ y) by
    by_contra! H
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (sub_lt_iff_lt_add.mpr H)
    rw [sub_lt_iff_lt_add, add_comm r, ← sub_lt_iff_lt_add] at hr₁
    obtain ⟨s, hs₁, hs₂⟩ := exists_between hr₁
    linarith [h r s hr₂ hs₂]
  intro r s hr hs
  obtain ⟨u, hu⟩ := D.lt_smooth_iff.mp hr
  obtain ⟨v, hv⟩ := D.lt_smooth_iff.mp hs
  have h := calc
    _ ≤ D u + D v := add_le_add hu.le hv.le
    _ ≤ _ := D.supermod u v
    _ ≤ _ := add_le_add (D.le_smooth_add b (x ⊔ y) _) (D.le_smooth_add b (x ⊓ y) _)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith [mul_le_mul_of_nonneg_left (rdist_sup_add_rdist_inf x y u v) (NNReal.coe_nonneg b)]


/-- Regularized degree rebased at bottom. -/
def smoothed (b : ℝ≥0) : Degree L where
  toFun x := ↑(D.smooth b x - D.smooth b ⊥)
  bot := by rw [sub_self, EReal.coe_zero]
  top_ne_bot := EReal.coe_ne_bot _
  bounded := by
    obtain ⟨c, hc⟩ := D.bounded
    exact ⟨c - D.smooth b ⊥, fun x ↦ EReal.coe_le_coe_iff.mpr (sub_le_sub
      (D.smooth_le_of_forall_le hc b x) le_rfl)⟩
  supermod x y := by
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [D.supermodular_smooth b x y]
  usc := by
    let := Ranked.metricSpace L
    exact (continuous_coe_real_ereal.comp
      ((D.lipschitzWith_smooth b).continuous.sub continuous_const)).upperSemicontinuous

lemma smooth_eq_zero_of_eq_zero (h : ∀ y, D y ≤ 0) (b : ℝ≥0)
    {x : L} (hx : D x = 0) : D.smooth b x = 0 := by
  have h₀ := D.le_smooth b x
  rw [hx, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₀
  exact le_antisymm (D.smooth_nonpos h b x) h₀

lemma smoothed_eq_of_nonpos (h : ∀ y, D y ≤ 0) (b : ℝ≥0) (x : L) :
    D.smoothed b x = D.smooth b x := by
  simp [smoothed, D.smooth_eq_zero_of_eq_zero h b D.bot]

end OAI.NumberTheory.Langlands.Degree
