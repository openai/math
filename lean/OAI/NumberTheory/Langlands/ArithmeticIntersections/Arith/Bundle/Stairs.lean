module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Earn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Visit

/-!
# Profit accounting for a staircase of successive conditions

Cells within a condition are treated separately; on one cell we
subdivide thickness into steps. We control total fees on this staircase
using a witness at each germ of a visit.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} {A : R.Bundle} {v : ℝ} {E S : ℝ → A.Cut} {p q : ℝ → ℝ}

/-- Gain in terms of ordinary payment. -/
lemma gain_iff : A.Gain v E S p ↔
    ∀ ⦃X : ℝ → A.Cut⦄ ⦃r : ℝ → ℝ⦄, X ≤ E → A.Pays X r →
      A.Pays (fun n => X n ⊓ S n) (fun n => r n + v * gap (X n) (S n) - p n) := by
  constructor
  · intro h X r hx hr
    have he : A.Earns v X (fun n => r n + v * rk (X n)) := by
      simpa only [Earns, add_sub_cancel_right]
    have ht := h hx he
    unfold Earns at ht
    convert ht using 1
    ext; unfold gap; ring
  · intro h X r hx hr
    unfold Earns at *
    convert h hx hr using 1
    ext; unfold gap; ring

lemma Gain.mono (h : A.Gain v E S p) (hle : p ≤ q) : A.Gain v E S q := by
  intro X r hx hr
  exact Pays.mono (h hx hr) fun ε hε => .of_forall fun n =>
    (sub_le_self _ hε.le).trans (sub_le_sub_right (sub_le_sub_left (hle n) _) _)

lemma cut_rank_nonneg (A : R.Bundle) (X : A.Cut) : 0 ≤ rk X :=
  (Sb.rk_bot _).symm.trans_le (rk_mono bot_le)

lemma cut_rank_le (A : R.Bundle) (X : A.Cut) : rk X ≤ A.rank :=
  (rk_mono le_top).trans_eq (Sb.rk_top _)

lemma cut_gap_le (A : R.Bundle) (X Y : A.Cut) : gap X Y ≤ A.rank :=
  (sub_le_self _ (A.cut_rank_nonneg _)).trans (A.cut_rank_le X)

lemma Gain.closed (hv : 0 ≤ v)
    (h : ∀ δ > (0 : ℝ), ∃ w T q, A.Gain w E T q ∧ v - δ ≤ w ∧
      ∀ n, dist (S n) (T n) ≤ δ ∧ q n ≤ p n + δ) :
    A.Gain v E S p := by
  rw [gain_iff]
  intro X r hx hr
  apply Pays.closed
  intro ε hε
  have hn := R.rank_nonneg A.gen
  change 0 ≤ A.rank at hn
  let δ := ε / (1 + v + A.rank)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * (1 + v + A.rank) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨w,T,q,g,hw,k⟩ := h δ hδ
  refine ⟨_, _, gain_iff.mp g hx hr, .of_forall fun n => ⟨?_, ?_⟩⟩
  · have h' := dist_sup_add_dist_inf (X n) (S n) (X n) (T n)
    rw [dist_self, zero_add] at h'
    refine (le_add_of_nonneg_left dist_nonneg).trans (h'.trans ((k n).1.trans ?_))
    nlinarith
  · have h' : gap (X n) (S n) ≤ gap (X n) (T n) + δ :=
      (gap_triangle ..).trans (add_le_add le_rfl
        ((gap_le_rdist ..).trans ((dist_comm ..).trans_le (k n).1)))
    linarith only [(k n).2, hd, mul_le_mul_of_nonneg_left h' hv,
      mul_le_mul_of_nonneg_right hw (gap_nonneg (X n) (T n)),
      mul_le_mul_of_nonneg_left (A.cut_gap_le (X n) (T n)) hδ.le]

lemma Cheap.gain (hs : A.Cheap S) (ha : A.Neutral) : A.Gain 0 E S (fun _ => 0) := by
  rw [gain_iff]
  intro X r _ hr
  simpa using (hr.sup_inf hs ha).2

private lemma spend {L : Type*} [Lattice L] [Ranked L]
    {X Y W Z : L} (h : X ⊓ W ≤ Y) (hz : Z ≤ X ⊓ Y) :
    gap X Y ≤ gap X W - gap Z W := by
  refine (sub_le_sub_left (gap_mono_left hz W) (gap X W)).trans' ?_
  unfold gap
  rw [inf_right_comm, inf_eq_left.mpr h]
  linarith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

/-- Staircase gain criterion. At each germ, at sampled depth `d`, we require
a witness on some longer window. The intersection of the current step
with that witness projects into the next step. The initial gap into the
witness controls total fees at depth d by telescoping. -/
lemma gain_stairs [Arith.Excess R] [Arith.EvalRank] [GermSpecAPI]
    (ha : A.Neutral) (hs : s.Valid m) (hv : 0 ≤ v)
    (N : ℕ) (S : ℕ → ℝ → A.Cut) (h0 : S 0 = fun _ => ⊤)
    (hle : ∀ j < N, S (j+1) ≤ S j) (hc : ∀ j < N, A.Cheap (S (j+1)))
    (hp : ∀ n, 0 ≤ p n)
    {r : ℝ → s.Route} (hr : Sample.Visit r) (hd : ∀ᶠ n in atTop, v ≤ (r n).duration)
    (h : ∀ γ : ReturnGerm P, γ.Selected s → ∃ d c : ℝ,
      (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧
      Tendsto (fun i : PIndex P => p i.1) γ.filter (𝓝 c) ∧
      (0 < d → ∃ b ≥ d, ∃ W : γ.Cut A b, gap (γ.bar A b E) W ≤ d * c ∧
        ∀ j < N, γ.project A b d (γ.bar A b (S j) ⊓ W) ≤ γ.bar A d (S (j+1)))) :
    A.Gain v E (S N) (fun n => v * p n) := by
  rw [gain_iff]
  intro X q hx hq
  let Z j n := X n ⊓ S j n
  have hz0 : Z 0 = X := by funext n; simp [Z, h0]
  have hz j (hj : j < N) n : Z j n ⊓ S (j+1) n = Z (j+1) n := by
    rw [show Z j n = X n ⊓ S j n from rfl, inf_assoc, inf_eq_right.mpr (hle j hj n)]
  -- pay with savings
  let f j n := (r n).saving A (Z j n) (S (j+1) n)
  have hpay j (hj : j ≤ N) : A.Pays (Z j) (fun n => q n + ∑ i ∈ Finset.range j, f i n) := by
    induction j with
    | zero => simpa [hz0]
    | succ j ih =>
      simpa only [hz j hj, add_zero, Finset.sum_range_succ, ← add_assoc] using
        (ih (le_of_lt hj)).inf_route (hc j hj) ha hs.sound r (hr.bdd hs)
  apply (hpay N le_rfl).mono
  intro ε hε
  refine ((hr.sum_fee hs A (Finset.range N) Z (fun j => S (j+1)) hp ?_ hε).and hd).mono ?_
  · intro γ hγ
    obtain ⟨d,c,he,hp',hw⟩ := h γ hγ
    refine ⟨d,c,he,hp', fun hd' => ?_⟩
    obtain ⟨b,hb,W,hW,hw⟩ := hw hd'
    have hg := hγ.good hs.places
    let g j := gap (γ.bar A b (Z j)) W
    have hstep j (hj : j < N) :
        gap (γ.bar A d (Z j)) (γ.bar A d (S (j+1))) ≤ g j - g (j+1) := by
      rw [← hg.project_bar A hb, γ.project_gc A b d]
      refine spend ?_ (le_inf ?_ ?_)
      · exact (inf_le_inf (hg.bar_mono _ _ (fun n => inf_le_right)) le_rfl).trans
          ((γ.project_gc A b d).galois _ _ |>.mp (hw j hj))
      · exact hg.bar_mono _ _ (fun n => (hz j hj n).ge.trans inf_le_left)
      · rw [← (γ.project_gc A b d).galois, hg.project_bar A hb]
        exact hg.bar_mono _ _ (fun n => inf_le_right)
    apply (Finset.sum_le_sum (fun j hj => hstep j (Finset.mem_range.mp hj))).trans
    rw [Finset.sum_range_sub' g]
    apply (sub_le_self _ (gap_nonneg ..)).trans
    unfold g
    rw [hz0]
    exact (gap_mono_left (hg.bar_mono _ _ hx) _).trans hW
  · rintro n ⟨hfee, hd'⟩
    by_cases hnp : 0 ≤ gap (X n) (S N n) - p n
    · have hj j (hj : j ∈ Finset.range N) :
          (r n).fee A (Z j n) (S (j+1) n) + f j n =
            (r n).duration * (rk (Z j n) - rk (Z (j+1) n)) := by
        unfold f
        rw [(r n).fee_add_saving A hs.sound, gap, hz j (Finset.mem_range.mp hj)]
      have he := Finset.sum_congr rfl hj
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' (fun j => rk (Z j n)),
        hz0] at he
      change _ = (r n).duration * gap (X n) (S N n) at he
      linarith only [hfee, he, mul_le_mul_of_nonneg_right hd' hnp]
    · apply le_add_of_le_of_nonneg _
        (Finset.sum_nonneg (fun _ _ => (r n).saving_nonneg A hs.sound ..))
      linarith only [mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hnp), hε]

end Arith.Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections
