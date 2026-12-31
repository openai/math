module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Dial
public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Choosing rounded flares and matching rounded heat dials

After fixing the clip R for both sides, the flare δ can be arbitrarily
small; choose finer bins for the dial. Using infimum rather than
supremum in the matching criterion respects strict boundary cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Set _root_.Filter Descent World

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Dial cuts correspond to heat cuts via score rounding φ. -/
def Resolves {ι : Type} (A : CellFrame L ι) (f : ι → ℝ) (φ : ℝ → ℝ)
    (x : Score2 L) : Prop :=
  ∀ u, A {i | u < f i} = ⨅ t : {t // φ t ≤ u}, x.gt t.val

def pitch (q : Dial L) (i : q.ι) := q.f i - q.up.mean

def played (q : Dial L) : Score2 L := q.frame.point (pitch q)

structure Focus (R : ℝ) (φ : ℝ → ℝ) (x y : Score2 L) (q : Dial L) : Prop where
  trims : q.Trims x y
  zero : (played q).mean = 0
  resolves : Resolves q.frame q.f φ x
  mean : q.up.mean ∈ Icc (-R) R
  bounds (i) : q.f i ∈ Icc (-R) R

def sweep (R : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := R - φ (-t)

private def cap (R t : ℝ) := max (-R) (min R t)

variable {R : ℝ}

private lemma mem (h : 0 < R) (t) : cap R t ∈ Icc (-R) R :=
  ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

private lemma mono (R : ℝ) : Monotone (cap R) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private lemma smono {φ : ℝ → ℝ} (h : Monotone φ) : Monotone (sweep R φ) :=
  fun _ _ a => sub_le_sub_left (h (neg_le_neg a)) _

private lemma lip (R : ℝ) {x y : ℝ} (h : x ≤ y) : cap R y - cap R x ≤ y - x := by
  unfold cap
  grind

private lemma flame (h : 0 < R) : FlameLaw (2*R) (sweep R (cap R)) where
  mem t := by
    unfold sweep
    obtain ⟨a,b⟩ := mem h (-t)
    exact ⟨by linarith, by linarith⟩
  mono := smono (mono _)
  lip s t h := by unfold sweep; linarith [lip R (neg_le_neg h)]

private lemma nested {S : ℝ} (h : R ≤ S) (x : ℝ) :
    cap R (cap S x) = cap R x := by
  unfold cap
  grind

open Score

private lemma approximation (r : 0 < R) (n : ℕ) (big : R ≤ n) {δ : ℝ}
    (d : 1 / ((n:ℝ)+1) ≤ δ) :
    Flare (2*R) δ (sweep R (cap R)) (sweep R (cap R ∘ roundDown n)) where
  finite := ((finite_range_roundDown n).image (fun t => R - cap R t)).subset
    (range_subset_iff.mpr fun _ => ⟨_, mem_range_self _, rfl⟩)
  mono := smono ((mono _).comp (monotone_roundDown _))
  le t := by
    change R - cap R (roundDown n (-t)) ≤ 2 * R
    linarith [(mem r (roundDown n (-t))).1]
  ge t := sub_le_sub_left (((mono R) (roundDown_tight n (-t)).2).trans_eq (nested big _)) _
  near t := by
    have gaps : cap n (-t) - 1 / ((n:ℝ)+1) < roundDown n (-t) ∧ roundDown n (-t) ≤ cap n (-t) :=
      roundDown_tight ..
    unfold sweep
    rw [Function.comp_apply, ← nested big (-t)]
    linarith [lip R gaps.2, gaps.1]

private lemma mapped {E : Type} [CompleteLattice E] (x : Score E)
    {φ : ℝ → ℝ} (m : Monotone φ) (u : ℝ) :
    (x.map φ m).gt u = ⨅ t, ⨅ (_ : φ t ≤ u), x.gt t := by
  rw [gt_map]
  apply le_antisymm
  · refine iSup₂_le fun r hr => le_iInf₂ fun t ht => ?_
    have h : t < r := lt_of_not_ge fun l => hr.not_ge ((m l).trans ht)
    exact le_iSup₂_of_le r h le_rfl
  by_cases ge : ∀ t, φ t ≤ u
  · simp [ge]
  by_cases lt : ∀ r, u < φ r
  · simp [lt]
  push Not at ge lt
  let s := {r | u < φ r}
  have ne : s.Nonempty := ge
  have bdd : BddBelow s := by
    obtain ⟨t, ht⟩ := lt
    exact ⟨t, fun r (hr : u < φ r) =>
      (lt_of_not_ge fun h => hr.not_ge ((m h).trans ht)).le⟩
  rcases lt_or_ge u (φ (sInf s)) with h|h
  · refine le_iSup₂_of_le _ h ?_
    rw [ge_eq_iInf_gt]
    refine le_iInf₂ fun t ht => iInf₂_le_of_le t ?_ le_rfl
    exact le_of_not_gt fun gt => ht.not_ge (csInf_le bdd gt)
  · refine iInf₂_le_of_le _ h (iSup₂_le fun r hr => ?_)
    obtain ⟨a, (ha : u < φ a), ha'⟩ := exists_lt_of_csInf_lt ne hr
    exact le_iSup₂_of_le r (ha.trans_le (m ha'.le)) le_rfl

private lemma clipped (x : Score2 L) (n : ℕ) (R u : ℝ) :
    ((x.binApprox n).clip (-R) R).gt u =
      ⨅ t : {t // (cap R ∘ roundDown n) t ≤ u}, x.gt t.val := by
  rw [iInf_subtype, Score2.toScore_clip, gt_clip,
    Score2.toScore_binApprox, binStep, mapped]
  simp_rw [Function.comp_apply, cap, max_le_iff, min_le_iff]
  split
  · rename_i h
    simp [h.not_ge]
  rename_i h
  simp only [not_lt.mp h, true_and]
  split
  · rename_i g
    simp [g.not_ge]
  rename_i g
  simp [not_lt.mp g]

variable {x y : Score2 L}

private lemma squeeze (r : 0 < R) (d : Dial L) (tr : d.Trims x y) :
    ∃ q : Dial L, q.up = d.up.clip (-R) R ∧ q.Trims x y ∧
      ∀ i, q.f i ∈ Icc (-R) R := by
  let g := cap R ∘ d.f
  let := (finite_range g).fintype
  let e := rangeFactorization g
  let q : Dial L := ⟨_, d.frame.push e, Subtype.val, Subtype.val_injective⟩
  have n (t) : e ⁻¹' q.north t =
      if t ≤ -R then univ else if t ≤ R then d.north t else ∅ := by
    ext i
    change t ≤ cap _ _ ↔ _
    rw [cap, le_max_iff, le_min_iff]
    split
    · simp [*]
    split <;> simp [*, Dial.north]
  refine ⟨q, ?_, ?_, ?_⟩
  · apply Score2.ext
    funext t
    rw [Score2.toScore_clip, ge_clip, q.ge_up, d.ge_up]
    change d.frame (e ⁻¹' q.north t) = _
    rw [n]
    split
    · simp
    split <;> simp
  · intro t
    rw [q.ge_up, q.gt_down]
    have pre s : q.frame s = d.frame (e ⁻¹' s) := rfl
    rw [pre, pre, preimage_compl, n]
    split
    · simp
    split
    · rw [← d.ge_up, ← d.gt_down]
      exact tr t
    · simp
  · rintro ⟨_, i, rfl⟩
    exact mem r _

variable (one : rk (⊤ : L) = 1)
include one

private lemma trim_focus (r : 0 < R) (n : ℕ) (opp : ConeOpposite x y) (zero : x.mean = 0) :
    ∃ q : Dial L, Focus R (cap R ∘ roundDown n) x y q ∧
      dist (played q) x ≤ dist ((x.binApprox n).clip (-R) R) x := by
  obtain ⟨d, up, tr⟩ := Dial.cutDial opp n
  obtain ⟨q, eq, tq, bd⟩ := squeeze r d tr
  rw [up] at eq
  have play : played q = q.up.addConst (-q.up.mean) := by
    exact q.frame.point_addConst ..
  refine ⟨q, ⟨tq, ?_, ?_, ?_, bd⟩, ?_⟩
  · rw [play, Score2.mean_addConst, one, one_mul, add_neg_cancel]
  · intro u
    rw [← clipped, ← eq]
    exact (q.frame.gt_point ..).symm
  · have h : q.up.toScore.InRange (-R) R := by
      rw [eq, Score2.toScore_clip]
      exact inRange_clip _ (by linarith)
    have a := mean_monotone (bounded_constant _).l2.l1 q.up.l2.l1 h.1
    have b := mean_monotone q.up.l2.l1 (bounded_constant _).l2.l1 h.2
    rw [mean_constant, one, one_mul] at a b
    exact ⟨a, b⟩
  · rw [← eq, play, ← Score2.shift_eq]
    apply le_of_sq_le_sq _ dist_nonneg
    rw [BTMetric.dist_shift_left_sq, Score2.rk_eq, Score2.rk_eq, Score2.mass_eq, one, zero]
    nlinarith [sq_nonneg q.up.mean]

lemma focus {ε : ℝ} (opp : ConeOpposite x y) (zero : x.mean = 0) (small : 0 < ε) :
    ∃ (R : ℝ) (b : ℝ → ℝ), 0 < R ∧ FlameLaw (2*R) b ∧
      ∀ δ : ℝ, 0 < δ → ∃ (φ : ℝ → ℝ) (q : Dial L), Flare (2*R) δ b (sweep R φ) ∧
        Focus R φ x y q ∧ dist (played q) x ≤ ε := by
  obtain ⟨R, h, near⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendsto_nhds.mp x.tendsto_clip_symm _ (half_pos small))).exists
  refine ⟨R, _, h, flame h, fun δ pos => ?_⟩
  obtain ⟨n, ⟨big, d⟩, nice⟩ :=
    (((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds pos))).and
      (Metric.tendsto_nhds.mp x.tendsto_binApprox _ (half_pos small))).exists
  obtain ⟨q, hq, hdist⟩ := trim_focus one h n opp zero
  refine ⟨_, q, approximation h n big d, hq, hdist.trans ?_⟩
  exact (dist_triangle _ (x.clip (-R) R) _).trans ((add_le_add
    ((Score2.dist_clip_clip_le ..).trans nice.le) near.le).trans_eq (add_halves _))

end Weave

end OAI.NumberTheory.Langlands.BlochKato
