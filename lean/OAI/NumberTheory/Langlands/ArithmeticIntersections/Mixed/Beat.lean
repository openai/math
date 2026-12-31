module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Prism recognition by interleaving
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Set Filter Topology
variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]

private lemma relax {x y : Y} {t : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ shift y (ε*t)) :
    x ≤ y := by
  have ha : Tendsto (fun ε => ε*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const t :
      Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (0*t)))
  have hb : Tendsto (fun ε => gap x (shift y (ε*t))) (𝓝[>] 0) (𝓝 (gap x y)) := by
    simpa [Function.comp_def] using ((continuous_gap_shift x y).tendsto 0).comp ha
  have hc : Tendsto (fun ε => gap x (shift y (ε*t))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using
      (gap_eq_zero.mpr (h ε hε.1 hε.2)).symm
  exact gap_eq_zero.mp (tendsto_nhds_unique hb hc)

/-- Let x be a specialized scaled score. Suppose point y has two kinds
of approximants: it contains strips of shorter duration; and it is covered
by strips of slightly longer duration (for any fixed positive overhead).
If scaling t is positive then the points agree. -/
theorem beat {o : Y} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (P : Prism L o)
    {f : Score L} {x y} {S t : ℝ}
    (ht : 0 < t) (hs : 0 < S) (hf : f.InRange 0 S)
    (hx : P.Sends (f.scale t) x)
    (lo : ∀ s ∈ Ioc (0:ℝ) S, ∀ d ∈ Ico 0 (s*t), P.strip 0 d (f.gt s) ≤ y)
    (hi : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z,
      (∀ s ∈ Icc (0:ℝ) S, P.strip 0 ((s+ε)*t) (f.gt s) ≤ z) → y ≤ z) :
    y = x := by
  have hf' : (f.scale t).InRange 0 (S*t) := by
    simpa [mul_comm] using hf.scale ht.le
  have h := hx 0
  rw [sup_eq_left.mpr (hx.bounds hf').1] at h
  have h0 : shift o 0 ≤ y :=
    (P.le_strip ..).trans (lo S ⟨hs,le_rfl⟩ 0 ⟨le_rfl, mul_pos hs ht⟩)
  apply le_antisymm
  · refine relax (t := t) fun ε he he' => hi ε he he' _ ?_
    intro s _
    have hx' : P.strip 0 (s*t) (f.gt s) ≤ x := by
      apply (P.strip_mono _ _ (f.gt_le_ge s)).trans
      apply h.1
      refine ⟨s*t,?_⟩
      beta_reduce
      rw [Score.ge_scale _ ht, mul_div_cancel_right₀ _ ht.ne']
    apply le_trans _ (shift_mono_left (ε*t) hx')
    beta_reduce
    rw [P.shift_strip, add_mul]
    apply P.strip_mono_left
    simpa using (mul_nonneg he.le ht.le)
  refine relax (t := t) fun ε he _ => h.2 ?_
  have he' := mul_pos he ht
  rintro _ ⟨b,rfl⟩
  beta_reduce
  have botshift := h0.trans (le_shift y he'.le)
  rcases le_or_gt b 0 with hb|hb
  · rwa [P.strip_le_case hb]
  rcases le_or_gt b (ε*t) with h'|h'
  · apply le_trans (P.strip_le hb.le _)
    apply (shift_mono_right o h').trans
    exact shift_mono_left _ (by simpa using h0)
  rcases lt_or_ge (S*t) b with hd|hd
  · rwa [hf'.ge_eq_bot hd, P.strip_bot]
  rw [Score.ge_scale _ ht]
  have : b - ε*t < b := sub_lt_self _ he'
  obtain ⟨s,h1,h2⟩ := exists_between ((div_lt_div_iff_of_pos_right ht).mpr this)
  have hh := lo s ⟨(div_pos (by linarith) ht).trans h1,
    h2.le.trans ((div_le_iff₀ ht).mpr hd)⟩
    (b-ε*t) ⟨by linarith, (div_lt_iff₀ ht).mp h1⟩
  apply (P.strip_mono _ _ (f.ge_le_gt h2)).trans
  apply le_trans _ (shift_mono_left (ε*t) hh)
  beta_reduce
  rw [P.shift_strip, sub_add_cancel]
  exact P.strip_mono_left (by linarith) ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
