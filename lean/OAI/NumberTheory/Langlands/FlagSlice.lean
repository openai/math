module

public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Slice formulas along a finite chain

Slices recover joint statistics exactly if one score has cuts comparable
with the chain. This gives the metric geometry of points on the chain.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Slice on square-integrable scores. -/
def Score2.slice2 (F : Score2 L) {x y : L} (h : x ≤ y) : Score2 (RankIcc h) :=
  ⟨F.slice h, F.l2.slice h⟩

@[simp] theorem Score2.toScore_slice2 (F : Score2 L) {x y : L} (h : x ≤ y) :
    (F.slice2 h).toScore = F.slice h := rfl

namespace FlagChain

variable {n : ℕ} (C : FlagChain L n)

theorem slice2_point {s} (hs : Antitone s) (i : Fin n) :
    (C.point s).slice2 (C.le i) = .constant (s i) :=
  Score2.toScore_injective (C.slice_point hs i)

/-- Score co-refines with C. -/
def Aligned (F : Score L) : Prop :=
  ∀ k t, C.cut k ≤ F.ge t ∨ F.ge t ≤ C.cut k

theorem aligned_point (s) : C.Aligned (C.point s) := by
  intro k t
  rw [ge_point]
  exact (le_total ..).imp (fun h => C.mono h) (fun h => C.mono h)

omit [CutOK L] in
private theorem inf_cut {a b x y : L} (h : a ≤ b) (hx : a ≤ x ∨ x ≤ a) :
    RankIcc.cut h x ⊓ RankIcc.cut h y = RankIcc.cut h (x ⊓ y) := by
  apply RankIcc.val_injective
  rw [RankIcc.val_inf, RankIcc.val_cut, RankIcc.val_cut, RankIcc.val_cut]
  rcases hx with hx|hx
  · have hh : a ≤ x ⊓ b := le_inf hx h
    rw [sup_eq_left.mpr hh, inf_comm, sup_comm, sup_inf_assoc_of_le _ hh]
    rw [sup_comm, inf_comm (y ⊓ b), inf_assoc, inf_left_comm b y, inf_idem, inf_assoc]
  · rw [sup_eq_right.mpr (inf_le_of_left_le hx), inf_eq_left.mpr le_sup_right,
      sup_eq_right.mpr (inf_le_of_left_le (inf_le_of_left_le hx))]

private theorem measure_sum {A : Type*} [MeasurableSpace A] (μ : Fin n → Measure A)
    [∀ i, IsFiniteMeasure (μ i)] (s : Set A) :
    (∑ i, μ i).real s = ∑ i, (μ i).real s := by
  simp [Measure.real,Measure.finsetSum_apply, ENNReal.toReal_sum,
    measure_ne_top]

theorem law_sum_slice (F : Score L) :
    F.law = ∑ i, (F.slice (C.le i)).law := by
  apply Score.law_unique
  refine ⟨by infer_instance, fun t => ?_⟩
  rw [measure_sum]
  simp only [Score.law_real_Ici,Score.ge_slice]
  exact C.sum_rk_cut _

theorem pairLaw_sum_slice {F G : Score L} (h : C.Aligned F) :
    F.pairLaw G = ∑ i, (F.slice (C.le i)).pairLaw (G.slice (C.le i)) := by
  apply Score.pairLaw_unique
  refine ⟨by infer_instance, fun t u => ?_⟩
  rw [measure_sum, ← C.sum_rk_cut (F.ge t ⊓ G.ge u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Score.pairLaw_real_Ici_prod_Ici,Score.ge_slice,Score.ge_slice,
    inf_cut (C.le i) (h i.castSucc t)]

theorem mean_sum_slice {F : Score L} (hf : F.L1) :
    F.mean = ∑ i, (F.slice (C.le i)).mean := by
  rw [Score.mean, C.law_sum_slice]
  exact integral_finsetSum_measure fun i _ => hf.slice _

variable (F G : Score2 L)

theorem pair_self_sum_slice :
    F.pair F = ∑ i, (F.slice (C.le i)).pair (F.slice (C.le i)) := by
  simp only [Score.pair_self_eq_integral]
  rw [C.law_sum_slice]
  exact integral_finsetSum_measure fun i _ => F.l2.slice _

theorem pair_sum_slice (h : C.Aligned F) :
    F.pair G = ∑ i, (F.slice (C.le i)).pair (G.slice (C.le i)) := by
  rw [Score.pair, C.pairLaw_sum_slice h]
  refine integral_finsetSum_measure fun i _ => ?_
  rw [← Score.law_pairGrid]
  exact (Score.realizes_fst ..).integrable_mul (Score.realizes_snd ..)
    (F.l2.slice _) (G.l2.slice _)

theorem dist_sq_sum_slice (h : C.Aligned F) :
    dist F G ^ 2 = ∑ i, dist (F.slice2 (C.le i)) (G.slice2 (C.le i)) ^ 2 := by
  rw [Score2.dist_eq, Score.d2_sq F.l2 G.l2,C.pair_self_sum_slice F,
    C.pair_self_sum_slice G,C.pair_sum_slice F G h,← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (Score.d2_sq (F.l2.slice (C.le i)) (G.l2.slice (C.le i))).symm

variable {s t : Fin n → ℝ}

theorem mean_point (hs : Antitone s) :
    (C.point s).mean = ∑ i, C.mass i * s i := by
  rw [C.mean_sum_slice (C.point s).l2.l1]
  simp [slice_point _ hs, RankIcc.rk_eq, mass]

theorem pair_point_left (hs : Antitone s) :
    (C.point s).pair G = ∑ i, s i * (G.slice (C.le i)).mean := by
  rw [C.pair_sum_slice _ _ (C.aligned_point _)]
  simp [slice_point _ hs]

theorem dist_sq_point_left (hs : Antitone s) :
    dist (C.point s) G ^ 2 =
      ∑ i, dist (.constant (s i)) (G.slice2 (C.le i)) ^ 2 := by
  rw [C.dist_sq_sum_slice _ _ (C.aligned_point _)]
  simp [slice2_point _ hs]

theorem pair_point (hs : Antitone s) (ht : Antitone t) :
    (C.point s).pair (C.point t) = ∑ i, C.mass i * (s i * t i) := by
  rw [pair_point_left _ _ hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slice_point _ ht, Score.mean_constant, mul_left_comm]
  rfl

theorem dist_sq_point (hs : Antitone s) (ht : Antitone t) :
    dist (C.point s) (C.point t) ^ 2 = ∑ i, C.mass i * (s i - t i) ^ 2 := by
  rw [Score2.dist_eq, Score.d2_sq (Score2.l2 _) (Score2.l2 _),
    pair_point _ hs hs, pair_point _ ht ht, pair_point _ hs ht,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end FlagChain

end OAI.NumberTheory.Langlands
