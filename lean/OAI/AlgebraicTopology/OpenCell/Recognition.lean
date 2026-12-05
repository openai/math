module

public import OAI.AlgebraicTopology.OpenCell.CompactEngulfing
public import OAI.AlgebraicTopology.Engulfing.HomeomorphismLimit
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace OAI

@[expose] public section
noncomputable section
namespace AlgebraicTopology.OpenCell
open Set Function Metric Topology Filter
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]
omit [ProperSpace E] [T2Space X] in
theorem trunc {f : E → X} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) :
    ∃ b : E → X, IsOpenEmbedding b ∧ range b = f '' ball 0 r := by
  let H : E ≃ₜ ball (0 : E) r := Homeomorph.unitBall.trans
    ((OpenPartialHomeomorph.unitBallBall (0 : E) r hr).toHomeomorphSourceTarget)
  let i : ball (0 : E) r → E := Subtype.val
  refine ⟨f ∘ i ∘ H, hf.comp ((isOpen_ball.isOpenEmbedding_subtypeVal).comp H.isOpenEmbedding), ?_⟩
  rw [range_comp, range_comp, H.surjective.range_eq, image_univ, show range i = _ from Subtype.range_coe]

-- No exhaustion needed; use σ-compact covering for arbitrary compact K of stage n
theorem step
    (h : ∀ K : Set X, IsCompact K → ∃ f : E → X, IsOpenEmbedding f ∧ K ⊆ range f)
    {f : E → X} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) (b : ℝ)
    {K : Set X} (hK : IsCompact K) :
    ∃ (f' : E → X) (r' : ℝ), IsOpenEmbedding f' ∧ r < r' ∧ b < r' ∧
      EqOn f f' (closedBall 0 r) ∧ K ⊆ f' '' ball 0 r' := by
  let B : Set X := f '' closedBall 0 r
  have hB : IsCompact B := (isCompact_closedBall ..).image hf.continuous
  obtain ⟨c, hc, c_range⟩ := trunc hf (zero_lt_one.trans_le (by linarith : 1 ≤ r + 1))
  obtain ⟨g, hg, hgK⟩ := h (K ∪ f '' closedBall 0 (r+1))
    (hK.union ((isCompact_closedBall ..).image hf.continuous))
  obtain ⟨F, Fcomp, FF,-⟩ := engulf hc hg (by rw [c_range]; exact
        (image_mono ball_subset_closedBall).trans (subset_union_right.trans hgK)) hB
      (by rw [c_range]; exact image_mono (closedBall_subset_ball (lt_add_one r))) hK
      (subset_union_left.trans hgK)
  let f' := F.symm ∘ f
  have hf' : IsOpenEmbedding f' := F.symm.isOpenEmbedding.comp hf
  have sub : K ⊆ range f' := by
    intro x hx
    obtain ⟨y,-, hy⟩ := (c_range ▸ Fcomp hx : F x ∈ f '' ball 0 (r+1))
    exact ⟨y, F.symm_apply_eq.mpr hy⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 <|
    (hf'.toIsEmbedding.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset sub])).isBounded
  refine ⟨f', max (max r b) R + 1, hf', (le_max_left .. |>.trans (le_max_left ..)
    ).trans_lt (lt_add_one _), (le_max_right .. |>.trans (le_max_left ..)
    ).trans_lt (lt_add_one _), fun x hx => (F.symm_apply_eq.mpr
        (FF (x := f x) (mem_image_of_mem f hx)).symm).symm, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := sub hx
  exact mem_image_of_mem f' (closedBall_subset_ball ((le_max_right ..).trans_lt (lt_add_one _)) (hR hx))

/-- If every compact lies in the range of an open embedding `E → X`, then
`X` is homeomorphic to `E`. -/
theorem homeomorphic_of_compact_engulfing [SigmaCompactSpace X]
    (h : ∀ K : Set X, IsCompact K → ∃ f : E → X, IsOpenEmbedding f ∧ K ⊆ range f) :
    Nonempty (X ≃ₜ E) := by
  obtain ⟨f, hf, _⟩ := h ∅ isCompact_empty
  -- cover n enters at stage n+1
  let S := {p : (E → X) × ℝ // IsOpenEmbedding p.1 ∧ 0 < p.2}
  have rel (n : ℕ) (p : S) : ∃ q : S, p.val.2 < q.val.2 ∧ (n+1 : ℕ) < q.val.2 ∧
      EqOn p.val.1 q.val.1 (ball 0 p.val.2) ∧ compactCovering X n ⊆ q.val.1 '' ball 0 q.val.2 := by
    obtain ⟨g, r, hg, hr, hnr, hstable, hcover⟩ := step h p.2.1 p.2.2 ((n+1 : ℕ) : ℝ)
      (isCompact_compactCovering X n)
    exact ⟨⟨(g, r), hg, p.2.2.trans hr⟩, hr, hnr, hstable.mono ball_subset_closedBall, hcover⟩
  choose Q Qlt Qbound Qstable Qcover using rel
  let U : ℕ → S := Nat.rec ⟨(f, 1), hf, zero_lt_one⟩ Q
  refine Engulfing.homeoOfSeries (fun n => (U n).val.1) (fun n => (U n).2.1) (fun n => (U n).val.2)
    (monotone_nat_of_le_succ (fun n => (Qlt n (U n)).le)) ?_ (fun n => Qstable n (U n)) ?_
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    cases n with
    | zero => simpa using (U 0).2.2.le
    | succ n => exact (Qbound n (U n)).le
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, compactCovering X n from
      (iUnion_compactCovering X).symm ▸ mem_univ _)
    exact ⟨n+1, Qcover n (U n) hn⟩

end AlgebraicTopology.OpenCell

end

end

end OAI
